/-
Integration of densities over a manifold.
-/
import Canon.Geometry.Manifold.ChernSimons.WKB.SmoothDensity
import Canon.Manifold.ChartFrame
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The integral of a density over a manifold

A density on a manifold `P` of dimension `n` is a function `δ` on the frames of `P` with
`δ (f · g) = |det g| δ f` for every invertible matrix `g`. It can be integrated over `P` without an
orientation: in a chart, its coefficient at a point is its value at the frame of coordinate vector
fields, and the coefficients in two charts differ by the absolute value of the Jacobian
determinant of the change of coordinates.

## Main definitions

* `ComplementaryLemmas.densityIntegral I h δ`: the integral of the density `δ` over `P`.
-/

open Bundle MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [SigmaCompactSpace P]
  {n : ℕ} (h : finrank ℝ E = n)

/-- The integral `∫_P δ` over the manifold `P` of a complex density `δ`, given as a function of the
frames of `P`. Take a smooth partition of unity `ρ` on `P`, indexed by the points of `P`, with the
support of `ρ c` inside the domain of the preferred chart at `c`. The integral is the sum over `c`
of the integrals, over the image of that chart in the model space, of the function `ρ c` times the
value of `δ` at the frame of coordinate vector fields. The measure on the model space is the
Lebesgue measure giving volume one to the parallelepiped of the basis used for the frames.

For a continuous density which vanishes outside a compact set this is the integral of the
textbooks; for other densities it is given by the same formula, with Mathlib's value zero for the
integral of a function that is not integrable and for an infinite sum. -/
def densityIntegral (δ : (frameBundle E (TangentSpace I : P → Type _) h).E → ℂ) : ℂ :=
  ∑ᶠ c : P, ∫ y in (extChartAt I c).target,
    ((Manifold.chartPartition I P).1 c ((extChartAt I c).symm y) : ℂ) *
      δ ⟨(extChartAt I c).symm y, Manifold.coordFrame I h c ((extChartAt I c).symm y)⟩
        ∂(finBasisOfFinrankEq ℝ E h).addHaar

end ComplementaryLemmas
