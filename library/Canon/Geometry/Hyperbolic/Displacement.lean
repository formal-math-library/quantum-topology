import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Canon.Geometry.Hyperbolic.Isometry
import Canon.Geometry.Hyperbolic.DehnSurgery

noncomputable section

open scoped MatrixGroups UpperHalfPlane

namespace Matrix.SpecialLinearGroup

/-- The *displacement length* (translation length) of `A ∈ SL(2, ℝ)` acting isometrically by
Möbius transformations on the hyperbolic plane `ℍ`:
`l(A) = inf {d(z, A z) : z ∈ ℍ}`, the infimum of the hyperbolic distance (curvature `-1`) that `A`
moves a point. It is `0` for elliptic and parabolic elements (for parabolic ones the infimum is
not attained), and `2 log λ` for `A` conjugate to `diag(λ, λ⁻¹)` with `λ > 1`.
See more: goldman-invariant-functions, §1.12 (p. 272), unnumbered.
Catalogue: qt-def-displacement-translation-length. -/
def displacementLength (A : SL(2, ℝ)) : ℝ :=
  ⨅ z : ℍ, dist z (A • z)

/-- The *hyperbolic locus* `Ω ⊆ SL(2, ℝ)`: the elements of positive displacement length
`l(A) > 0`. These are the hyperbolic elements, and it is the invariant open subset of `G` on
which the source goes on to study the variation of `l`.
See more: goldman-invariant-functions, §1.12 (p. 272), unnumbered.
Catalogue: qt-def-displacement-translation-length. -/
def hyperbolicLocus : Set SL(2, ℝ) :=
  {A | 0 < displacementLength A}

/-- Membership in the hyperbolic locus is positivity of the displacement length.
See more: goldman-invariant-functions, §1.12 (p. 272), unnumbered.
Catalogue: qt-def-displacement-translation-length. -/
@[simp]
theorem mem_hyperbolicLocus {A : SL(2, ℝ)} : A ∈ hyperbolicLocus ↔ 0 < displacementLength A :=
  Iff.rfl

end Matrix.SpecialLinearGroup
