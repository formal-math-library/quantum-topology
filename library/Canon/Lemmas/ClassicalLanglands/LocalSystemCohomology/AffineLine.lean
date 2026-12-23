import Canon.Lemmas.ClassicalLanglands.Curve.AffineLine
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The affine line over a field

The affine line, as a scheme over a field, is a smooth curve.

## Main definitions

* `LocalSystemCohomology.affineLine`.

## Main results

* `LocalSystemCohomology.smoothOfRelativeDimension_affineLine`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LocalSystemCohomology

variable (k : Type u) [Field k]

/-- The affine line over a field. -/
abbrev affineLine : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (Polynomial k))).asOver (Spec (CommRingCat.of k))

/-- The affine line is a smooth curve. -/
instance smoothOfRelativeDimension_affineLine : SmoothOfRelativeDimension 1 (affineLine k).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have := (AffineLine.presentation k).isStandardSmoothOfRelativeDimension
    (n := 1) (by simp [Algebra.Presentation.dimension])
  exact .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k Unit)

end LocalSystemCohomology
