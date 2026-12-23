import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# The affine line is smooth of relative dimension one

For a commutative ring `R` the projection `Spec R[t] ⟶ Spec R` is smooth of relative dimension
one: `R[t]` has a presentation by one generator and no relation.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineLine

variable (R : Type u) [CommRing R]

/-- The projection `Spec R[t] ⟶ Spec R`. -/
abbrev toBase : Spec (CommRingCat.of (MvPolynomial Unit R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial Unit R)))

/-- `R[t]` presented over `R` by one generator and no relation. -/
def presentation :
    Algebra.SubmersivePresentation R (MvPolynomial Unit R) Unit PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial R Unit
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

instance smoothOfRelativeDimension_toBase : SmoothOfRelativeDimension 1 (toBase R) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (presentation R).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])

end AlgebraicGeometry.AffineLine

end
