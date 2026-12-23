import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass
import Canon.Lemmas.ComplementaryLemmas.EllipticCurve.GeneralizedWeierstrass
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-!
# Commutative group laws of elliptic curves

If an elliptic curve has a commutative group law, so does every pullback of it. So an elliptic curve
in Weierstrass form has a commutative group law, over every ring.

## Main results

* `ComplementaryLemmas.SpectralScheme.exists_commGrpObj`
* `ComplementaryLemmas.SpectralScheme.exists_commGrpObj_curve`
-/

open CategoryTheory hiding Projective
open Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

section

variable {X Y : EllipticCurve.Total.{u}} (f : X ⟶ Y)

/-- The points of a pulled back elliptic curve. -/
def pullbackPoints (T : Over (Spec X.R)) :
    (T ⟶ X.E.obj.right) ≃ ((Over.map (Spec.map f.ring)).obj T ⟶ Y.E.obj.right) where
  toFun t := Over.homMk (t.left ≫ f.map) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f.isPullback.w).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w t)))
  invFun s := Over.homMk (f.isPullback.lift s.left T.hom (Over.w s)) (f.isPullback.lift_snd _ _ _)
  left_inv t := Over.OverMorphism.ext (f.isPullback.hom_ext (f.isPullback.lift_fst _ _ _)
    ((f.isPullback.lift_snd _ _ _).trans (Over.w t).symm))
  right_inv s := Over.OverMorphism.ext (f.isPullback.lift_fst _ _ _)

variable [GrpObj Y.E.obj.right] [IsCommMonObj Y.E.obj.right]

include f in
/-- A commutative group law of an elliptic curve gives one of every curve that is pulled back from
it. -/
theorem exists_commGrpObj (h : η[Y.E.obj.right] = Y.E.obj.hom) :
    ∃ g : GrpObj X.E.obj.right, g.one = X.E.obj.hom ∧ IsCommMonObj X.E.obj.right := by
  let F : (Over (Spec X.R))ᵒᵖ ⥤ CommGrpCat.{u} :=
    { obj T := .of ((Over.map (Spec.map f.ring)).obj T.unop ⟶ Y.E.obj.right)
      map t := CommGrpCat.ofHom
        { toFun x := (Over.map (Spec.map f.ring)).map t.unop ≫ x
          map_one' := comp_one _
          map_mul' := comp_mul _ }
      map_id T := CommGrpCat.ext fun x =>
        (congrArg (· ≫ x) ((Over.map _).map_id T.unop)).trans (Category.id_comp x)
      map_comp s t := CommGrpCat.ext fun x =>
        (congrArg (· ≫ x) ((Over.map _).map_comp t.unop s.unop)).trans (Category.assoc _ _ x) }
  let α : (F ⋙ forget _).RepresentableBy X.E.obj.right :=
    { homEquiv {T} := pullbackPoints f T
      homEquiv_comp t x := Over.OverMorphism.ext (Category.assoc _ _ _) }
  let g := CommGrpObj.ofRepresentableBy X.E.obj.right F α
  refine ⟨g.toGrpObj, ?_, g.toIsCommMonObj⟩
  refine α.homEquiv.symm_apply_eq.2 (Over.OverMorphism.ext (Eq.trans ?_ f.zero_comp.symm))
  exact (congrArg (fun e => (toUnit ((Over.map (Spec.map f.ring)).obj (𝟙_ _))).left ≫
    Over.Hom.left e) h).trans (congrArg (· ≫ _) (Category.id_comp _))

end

/-- An elliptic curve in Weierstrass form has a commutative group law, over every ring. -/
theorem exists_commGrpObj_curve {R : Type u} [CommRing R] (W : Projective R) [W.IsElliptic] :
    ∃ g : GrpObj (curve W), g.one = zeroSection W ∧ IsCommMonObj (curve W) := by
  obtain ⟨U, _, _, _, _, W₀, _, rfl⟩ := exists_baseChange_eq W
  let _ : GrpObj (total W₀).E.obj.right := grpObj W₀
  have : IsCommMonObj (total W₀).E.obj.right := isCommMonObj_curve W₀
  exact exists_commGrpObj (totalBaseChange W₀ R) rfl

end ComplementaryLemmas.SpectralScheme
