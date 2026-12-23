import Canon.Export.Invariant.NullSkein
import Canon.Skein.CurveClass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Regular.Basic

/-!
# The skein of a curve coloured by `r - 1` is null
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

/-- Let `R` be a commutative ring and `A` a unit with `A² - A⁻²` not a zero divisor, and let `r ≥ 1`
with `A ^ (4 r) = 1` and `r` not a zero divisor in `R`. For a simple closed curve of an oriented
surface, framed flat, the value of the Chebyshev polynomial `S_{r-1}` at the curve in the Kauffman
bracket skein algebra is a null skein.

Catalogue: qt-thm-w-export-aeval-flatlift-mem-nullskeinideal
Convention: a surface is a Hausdorff second countable smooth manifold of dimension two, with or without boundary, and a simple closed curve is a smoothly embedded circle in its interior; a curve on the boundary is meant as pushed inside. -/
theorem aeval_curveClass_mem_nullSkeins {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] [SecondCountableTopology F] (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R] (A : Rˣ)
    (hreg : IsRegular ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2))
    (r : ℕ) (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : IsRegular (r : R))
    (c : C(Circle, F)) (hc : Function.Injective c)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => c (Circle.exp t))
    (hne : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
    (hint : ∀ z : Circle, I.IsInteriorPoint (c z)) :
    Polynomial.aeval (Skein.curveClass o R A (Set.range c))
        (Polynomial.Chebyshev.S R ((r : ℤ) - 1)) ∈ nullSkeins o R A := by
  sorry

end Export
