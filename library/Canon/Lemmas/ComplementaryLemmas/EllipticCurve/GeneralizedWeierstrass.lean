import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass

/-!
# Elliptic curves are generalized elliptic curves

## Main definitions

* `ComplementaryLemmas.weierstrassGeneralized`: the generalized elliptic curve of a Weierstrass equation with
  invertible discriminant, over a reduced noetherian ring.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] (W : Projective R)
  [W.IsElliptic]

/-- The group law of an elliptic curve over a reduced noetherian ring is commutative. -/
theorem isCommMonObj_curve : letI := grpObj W; IsCommMonObj (curve W) :=
  letI := grpObj W
  { mul_comm := by
      refine hom_ext_of_toPoint W fun K _ _ t => ?_
      change toPoint (t ≫ (β_ _ _).hom ≫ add W) = toPoint (t ≫ add W)
      rw [← Category.assoc, toPoint_add, toPoint_add, Category.assoc, Category.assoc,
        braiding_hom_fst, braiding_hom_snd, add_comm] }

/-- An elliptic curve over a reduced noetherian ring, in Weierstrass form, as a generalized elliptic
curve: it is its own smooth locus, on which it acts by translation. -/
def weierstrassGeneralized : GeneralizedEllipticCurve (.of R) :=
  letI := grpObj W
  letI := isCommMonObj_curve W
  { curve := curve W
    smoothLocus := curve W
    incl := 𝟙 _
    isProper := isProper_structureMap W
    flat := inferInstanceAs (Flat (structureMap W))
    locallyOfFinitePresentation := inferInstanceAs (LocallyOfFinitePresentation (structureMap W))
    geometricallyConnected := geometricallyConnected_structureMap W
    isOpenImmersion := inferInstanceAs (IsOpenImmersion (𝟙 (scheme W)))
    smooth := smoothOfRelativeDimension_structureMap W
    le_opensRange := fun _ _ _ x _ => ⟨x, rfl⟩
    grpObj := grpObj W
    modObj := ModObj.regular (curve W)
    smul_incl := by
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    fibre := fun _ _ _ _ => Or.inl fun x => ⟨x, Category.comp_id x⟩ }

end ComplementaryLemmas
