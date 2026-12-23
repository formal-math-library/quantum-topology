import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiSite
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Group
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The group law of the degree zero Picard scheme

For a pointed curve the classes of degree zero form a subgroup of the rigidified classes, natural
in the base, so a scheme representing `Pic⁰` is a group object; multiplication of points is the
tensor product of the bundles.

## Main definitions

* `AlgebraicGeometry.degreeZeroSubgroup`, `AlgebraicGeometry.jacobianGrpObj`.

## Main results

* `AlgebraicGeometry.homEquiv_mul`, `homEquiv_one`: the group law on classes.
* `AlgebraicGeometry.nonempty_pullback_mul_iso`: the group law on bundles.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ClassicalLanglands.Picard
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

namespace RigidifiedLineBundle

variable {B : Scheme.{u}} {X : Over B} {x : 𝟙_ (Over B) ⟶ X} {S : Over B}

/-- The tensor product of two rigidified line bundles. -/
def tensor (M M' : RigidifiedLineBundle x S) : RigidifiedLineBundle x S where
  bundle := Scheme.LineBundle.tensorBundle M.bundle M'.bundle
  rigidification :=
    (Scheme.Modules.nonempty_pullback_tensorObj_iso (sectionAlong x S).left M.bundle.2
      M'.bundle.2).some ≪≫
      Scheme.Modules.tensorMapIso M.rigidification M'.rigidification ≪≫
      Scheme.Modules.tensorUnitIso _

/-- The structure sheaf, rigidified. -/
def trivial (x : 𝟙_ (Over B) ⟶ X) (S : Over B) : RigidifiedLineBundle x S where
  bundle := Scheme.LineBundle.trivial _
  rigidification := Scheme.Modules.pullbackUnitIso _

end RigidifiedLineBundle

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

include C in
/-- Classes of degree zero on the fibres are closed under products. -/
theorem exists_degree_zero_mul {S : Over (Spec (CommRingCat.of k))}
    (M M' : RigidifiedLineBundle x S) (hM : HasFibreDegree M.bundle.1 0)
    (hM' : HasFibreDegree M'.bundle.1 0) :
    ∃ L : RigidifiedLineBundle x S,
      (letI := picardGroup x (surjective_app_snd_left x) S;
        classOf x (surjective_app_snd_left x) M.bundle *
          classOf x (surjective_app_snd_left x) M'.bundle) =
        classOf x (surjective_app_snd_left x) L.bundle ∧ HasFibreDegree L.bundle.1 0 :=
  ⟨M.tensor M', (classOf_tensorObj x (surjective_app_snd_left x) M.bundle M'.bundle).symm,
    hM.tensorObj C hM' M.bundle.2 M'.bundle.2⟩

include C in
/-- Classes of degree zero on the fibres are closed under inverses. -/
theorem exists_degree_zero_inv {S : Over (Spec (CommRingCat.of k))}
    (M : RigidifiedLineBundle x S) (hM : HasFibreDegree M.bundle.1 0) :
    ∃ L : RigidifiedLineBundle x S,
      (letI := picardGroup x (surjective_app_snd_left x) S;
        (classOf x (surjective_app_snd_left x) M.bundle)⁻¹) =
        classOf x (surjective_app_snd_left x) L.bundle ∧ HasFibreDegree L.bundle.1 0 := by
  let hS := surjective_app_snd_left x
  let := picardGroup x hS S
  let c : (rigidifiedPicard x).obj (op S) := (classOf x hS M.bundle)⁻¹
  obtain ⟨M', hM'⟩ := Quotient.exists_rep c
  have h1 : c = classOf x hS M'.bundle :=
    hM'.symm.trans (classOf_bundle x hS M').symm
  have h : classOf x hS (M.tensor M').bundle =
      classOf x hS (RigidifiedLineBundle.trivial x S).bundle :=
    (classOf_tensorObj x hS M.bundle M'.bundle).trans
      ((congrArg (classOf x hS M.bundle * ·) h1.symm).trans (mul_inv_cancel _))
  rw [classOf_bundle, classOf_bundle] at h
  obtain ⟨a, -⟩ := Quotient.exact (s := RigidifiedLineBundle.setoid x S) h
  exact ⟨M', h1, neg_zero (G := ℤ) ▸ hM.of_tensorObj_iso_unit C M.bundle.2 M'.bundle.2 a⟩

/-- The classes of degree zero on the fibres, as a subgroup. -/
def degreeZeroSubgroup (S : Over (Spec (CommRingCat.of k))) :
    @Subgroup ((rigidifiedPicard x).obj (op S))
      (picardGroup x (surjective_app_snd_left x) S).toGroup :=
  letI := picardGroup x (surjective_app_snd_left x) S
  { carrier := {q | ∃ L : RigidifiedLineBundle x S,
      q = Quotient.mk'' L ∧ HasFibreDegree L.bundle.1 0}
    mul_mem' := by
      rintro _ _ ⟨M, rfl, hM⟩ ⟨M', rfl, hM'⟩
      obtain ⟨L, hL, hdeg⟩ := exists_degree_zero_mul C x M M' hM hM'
      rw [classOf_bundle, classOf_bundle, classOf_bundle] at hL
      exact ⟨L, hL, hdeg⟩
    one_mem' := ⟨RigidifiedLineBundle.trivial x S,
      classOf_bundle x (surjective_app_snd_left x) (RigidifiedLineBundle.trivial x S),
      hasFibreDegree_unit C⟩
    inv_mem' := by
      rintro _ ⟨M, rfl, hM⟩
      obtain ⟨L, hL, hdeg⟩ := exists_degree_zero_inv C x M hM
      rw [classOf_bundle, classOf_bundle] at hL
      exact ⟨L, hL, hdeg⟩ }

/-- `Pic⁰` as a presheaf of groups. -/
def degreeZeroPicard : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u + 1} where
  obj S :=
    letI := picardGroup x (surjective_app_snd_left x) S.unop
    GrpCat.of (degreeZeroSubgroup C x S.unop)
  map {S T} f :=
    letI := picardGroup x (surjective_app_snd_left x) S.unop
    letI := picardGroup x (surjective_app_snd_left x) T.unop
    GrpCat.ofHom
      { toFun := (picardDegreeFunctor x 0).map f
        map_one' := Subtype.ext (picardGroup_map_one x (surjective_app_snd_left x) f.unop)
        map_mul' a b := Subtype.ext
          (picardGroup_map_mul x (surjective_app_snd_left x) f.unop a.1 b.1) }
  map_id S := GrpCat.ext fun a ↦
    ConcreteCategory.congr_hom ((picardDegreeFunctor x 0).map_id S) a
  map_comp f g := GrpCat.ext fun a ↦
    ConcreteCategory.congr_hom ((picardDegreeFunctor x 0).map_comp f g) a

variable {P : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor x 0).RepresentableBy P)

/-- A scheme representing `Pic⁰` represents it as a presheaf of groups. -/
def degreeZeroRepresentableBy :
    (degreeZeroPicard C x ⋙ forget GrpCat.{u + 1}).RepresentableBy P where
  homEquiv := r.homEquiv
  homEquiv_comp := r.homEquiv_comp

/-- A scheme representing `Pic⁰` is a group object. -/
@[reducible]
def jacobianGrpObj : GrpObj P :=
  GrpObj.ofRepresentableBy P (degreeZeroPicard C x) (degreeZeroRepresentableBy C x r)

/-- The class of a product of points is the product of their classes. -/
theorem homEquiv_mul (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ P) :
    (letI := jacobianGrpObj C x r; (r.homEquiv (a * b)).1) =
      letI := picardGroup x (surjective_app_snd_left x) S
      (r.homEquiv a).1 * (r.homEquiv b).1 := by
  let := picardGroup x (surjective_app_snd_left x) S
  let := picardGroup x (surjective_app_snd_left x) (P ⊗ P)
  change (r.homEquiv (lift a b ≫ r.homEquiv.symm
    (⟨(r.homEquiv (fst P P)).1 * (r.homEquiv (snd P P)).1, _⟩))).1 = _
  rw [r.homEquiv_comp]
  refine (congrArg (fun q ↦ ((picardDegreeFunctor x 0).map (lift a b).op q).1)
    (r.homEquiv.apply_symm_apply _)).trans ?_
  refine (picardGroup_map_mul x (surjective_app_snd_left x) (lift a b) _ _).trans ?_
  congr 1
  · exact congrArg Subtype.val
      ((r.homEquiv_comp (lift a b) (fst P P)).symm.trans (congrArg _ (lift_fst a b)))
  · exact congrArg Subtype.val
      ((r.homEquiv_comp (lift a b) (snd P P)).symm.trans (congrArg _ (lift_snd a b)))

/-- The class of the neutral point is one. -/
theorem homEquiv_one (S : Over (Spec (CommRingCat.of k))) :
    (letI := jacobianGrpObj C x r; (r.homEquiv (1 : S ⟶ P)).1) =
      letI := picardGroup x (surjective_app_snd_left x) S
      1 := by
  let := picardGroup x (surjective_app_snd_left x) (𝟙_ (Over (Spec (CommRingCat.of k))))
  change (r.homEquiv (toUnit S ≫ r.homEquiv.symm ⟨1, _⟩)).1 = _
  rw [r.homEquiv_comp]
  refine (congrArg (fun q ↦ ((picardDegreeFunctor x 0).map (toUnit S).op q).1)
    (r.homEquiv.apply_symm_apply _)).trans ?_
  exact picardGroup_map_one x (surjective_app_snd_left x) (toUnit S)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The point of a morphism is the pullback of the universal bundle. -/
theorem homEquiv_eq_mk_pullback {d : ℤ} {Q : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x d).RepresentableBy Q) {U : RigidifiedLineBundle x Q}
    (hU : (r.homEquiv (𝟙 Q)).1 = Quotient.mk'' U) {S : Over (Spec (CommRingCat.of k))}
    (a : S ⟶ Q) : (r.homEquiv a).1 = Quotient.mk'' (U.pullback a) := by
  rw [← Category.comp_id a, r.homEquiv_comp, Category.comp_id]
  exact congrArg ((rigidifiedPicard x).map a.op) hU

/-- The pullback of the universal bundle along a product of points is the tensor product of the
pullbacks. -/
theorem nonempty_pullback_mul_iso {U : RigidifiedLineBundle x P}
    (hU : (r.homEquiv (𝟙 P)).1 = Quotient.mk'' U) (S : Over (Spec (CommRingCat.of k)))
    (a b : S ⟶ P) :
    letI := jacobianGrpObj C x r
    Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj U.bundle.1 ≅
      Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1)
        ((Scheme.Modules.pullback (X ◁ b).left).obj U.bundle.1)) := by
  let := jacobianGrpObj C x r
  let := picardGroup x (surjective_app_snd_left x) S
  have h : (Quotient.mk'' (U.pullback (a * b)) : (rigidifiedPicard x).obj (op S)) =
      Quotient.mk'' ((U.pullback a).tensor (U.pullback b)) := by
    rw [← classOf_bundle x (surjective_app_snd_left x) ((U.pullback a).tensor (U.pullback b))]
    refine Eq.trans ?_ (classOf_tensorObj x (surjective_app_snd_left x) (U.pullback a).bundle
      (U.pullback b).bundle).symm
    rw [classOf_bundle, classOf_bundle, ← homEquiv_eq_mk_pullback x r hU]
    exact (homEquiv_mul C x r S a b).trans
      (congrArg₂ _ (homEquiv_eq_mk_pullback x r hU a) (homEquiv_eq_mk_pullback x r hU b))
  obtain ⟨e, -⟩ := Quotient.exact (s := RigidifiedLineBundle.setoid x S) h
  exact ⟨e⟩

end AlgebraicGeometry
