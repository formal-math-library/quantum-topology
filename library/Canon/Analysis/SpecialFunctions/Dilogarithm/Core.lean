import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


noncomputable section

open Real in
def Complex.expPrimitiveRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / N)

def Complex.expPrimitiveRootOfPos (N : ℕ) (_hN : 0 < N) : ℂ :=
  expPrimitiveRoot N

namespace Complex







def dilog (z : ℂ) : ℂ :=
  -∫ t in (0 : ℝ)..1, log (1 - t * z) / t

def dilogOffCut (z : ℂ) (_hz : z ∉ ofReal '' Set.Ici 1) : ℂ :=
  dilog z

def dilogL2 (x : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, log (1 + t * x) / t

end Complex

namespace Real

def lobachevsky (θ : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..θ, log |2 * sin x|

end Real
