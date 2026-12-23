/-
The multiplicative group over a ring is smooth of relative dimension one.
-/
import Canon.Lemmas.ClassicalLanglands.Curve.AffineLine
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# The multiplicative group is smooth of relative dimension one

The projection `Spec R[T, T⁻¹] ⟶ Spec R` of the multiplicative group is affine, flat, locally of
finite presentation and smooth of relative dimension one: the Laurent polynomials are a
localization of the polynomials.

## Main results

* `ClassicalLanglands.ClassifyingStack.smoothOfRelativeDimension_multiplicativeGroup`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands.ClassifyingStack

variable (R : Type u) [CommRing R]

/-- The multiplicative group over `R`. -/
abbrev multiplicativeGroup : Over (Spec (CommRingCat.of R)) :=
  (Spec (CommRingCat.of (LaurentPolynomial R))).asOver (Spec (CommRingCat.of R))

/-- The projection of the multiplicative group is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_multiplicativeGroup :
    SmoothOfRelativeDimension 1 (multiplicativeGroup R).hom := by
  change SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    have := (AffineLine.presentation R).isStandardSmoothOfRelativeDimension
      (n := 1) (by simp [Algebra.Presentation.dimension])
    .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R Unit)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial R) (LaurentPolynomial R) :=
    .localization_away (Polynomial.X : Polynomial R)
  have : IsScalarTower R (Polynomial R) (LaurentPolynomial R) := .of_algebraMap_eq fun r => by
    simp
  have h : Algebra.IsStandardSmoothOfRelativeDimension 1 R (LaurentPolynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 R (Polynomial R) _
  exact h

/-- The projection of the multiplicative group is smooth. -/
instance smooth_multiplicativeGroup : Smooth (multiplicativeGroup R).hom :=
  SmoothOfRelativeDimension.smooth 1 _

/-- The projection of the multiplicative group is affine. -/
instance isAffineHom_multiplicativeGroup : IsAffineHom (multiplicativeGroup R).hom :=
  inferInstanceAs (IsAffineHom (Spec.map _))

end ClassicalLanglands.ClassifyingStack
