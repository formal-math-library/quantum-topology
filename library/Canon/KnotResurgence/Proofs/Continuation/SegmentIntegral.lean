/-
The integral along a segment of the complex plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals along segments

`segmentIntegral k a b` is the integral of `k` along the segment from `a` to `b`.
-/

noncomputable section

namespace ConjectureProofs.Resurgence

/-- The integral of `k` along the segment from `a` to `b`. -/
def segmentIntegral (k : ℂ → ℂ) (a b : ℂ) : ℂ :=
  (b - a) * ∫ t in (0 : ℝ)..1, k (a + t * (b - a))

end ConjectureProofs.Resurgence

end
