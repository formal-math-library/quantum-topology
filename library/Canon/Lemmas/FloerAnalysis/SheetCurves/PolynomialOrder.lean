/-
The orders of the zeros of polynomials.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Orders of the zeros of polynomials

## Main result

* `FloerAnalysis.analyticOrderAt_eval`: the order of a zero is its multiplicity.
-/

open Filter Polynomial Set

namespace FloerAnalysis

/-- The order of the zeros of a polynomial. -/
theorem analyticOrderAt_eval {P : ℂ[X]} (hP : P ≠ 0) (w : ℂ) :
    analyticOrderAt (fun z => P.eval z) w = P.rootMultiplicity w := by
  obtain ⟨Q, hQ, hQ0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP w
  rw [AnalyticAt.analyticOrderAt_eq_natCast (AnalyticOnNhd.eval_polynomial P w (mem_univ w))]
  refine ⟨fun z => Q.eval z, AnalyticOnNhd.eval_polynomial Q w (mem_univ w), fun h =>
    hQ0 (dvd_iff_isRoot.2 h), Eventually.of_forall fun z => ?_⟩
  conv_lhs => rw [hQ]
  simp

end FloerAnalysis
