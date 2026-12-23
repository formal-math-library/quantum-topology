import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LaurentSeries

/-!
# Values of a power series that is a rational function

If a power series over a field `K`, embedded in `ℂ`, is the expansion of a rational function, then
at every complex number where the series converges absolutely its sum is the value of the rational
function.
-/

open Finset Polynomial

namespace ComplementaryLemmas.ZetaFunction

variable {K : Type} [Field K] (φ : K →+* ℂ)

/-- The value of a polynomial as a series. -/
theorem hasSum_eval₂ (P : K[X]) (z : ℂ) :
    HasSum (fun n => φ (P.coeff n) * z ^ n) (P.eval₂ φ z) := by
  rw [eval₂_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn), map_zero, zero_mul]

/-- The series of a polynomial converges absolutely. -/
theorem summable_norm_coeff (P : K[X]) (z : ℂ) : Summable fun n => ‖φ (P.coeff n) * z ^ n‖ :=
  summable_of_ne_finset_zero (s := range (P.natDegree + 1)) fun n hn => by
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn), map_zero, zero_mul, norm_zero]

variable {φ} {F : PowerSeries K} {z : ℂ}

/-- If `F = P/Q` as power series, then `F(z) Q(z) = P(z)` wherever `F` converges absolutely. -/
theorem tsum_mul_eval₂ {P Q : K[X]} (h : F * (Q : PowerSeries K) = P)
    (hz : Summable fun n => ‖φ (PowerSeries.coeff n F) * z ^ n‖) :
    (∑' n, φ (PowerSeries.coeff n F) * z ^ n) * Q.eval₂ φ z = P.eval₂ φ z := by
  rw [← (hasSum_eval₂ φ Q z).tsum_eq, ← (hasSum_eval₂ φ P z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hz (summable_norm_coeff φ Q z)]
  refine tsum_congr fun n => ?_
  rw [← coeff_coe, ← h, PowerSeries.coeff_mul, map_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [map_mul, coeff_coe, ← mem_antidiagonal.1 hp, pow_add]
  ring

/-- If a power series is the expansion of a rational function, then the rational function has the
value `F(z)` wherever the series converges absolutely. -/
theorem eval_eq_tsum {f : RatFunc K} (h : (f : LaurentSeries K) = F)
    (hz : Summable fun n => ‖φ (PowerSeries.coeff n F) * z ^ n‖) :
    f.eval φ z = ∑' n, φ (PowerSeries.coeff n F) * z ^ n := by
  have hQ : F * (f.denom : PowerSeries K) = f.num := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, RatFunc.coe_coe, RatFunc.coe_coe, ← h, ← map_mul]
    congr 1
    nth_rw 1 [← f.num_div_denom]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  have h1 := tsum_mul_eval₂ hQ hz
  have h0 : f.denom.eval₂ φ z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    obtain ⟨a, b, hab⟩ := f.isCoprime_num_denom
    have := congrArg (eval₂ φ z) hab
    rw [eval₂_add, eval₂_mul, eval₂_mul, h0, ← h1, mul_zero, mul_zero, add_zero, eval₂_one] at this
    exact zero_ne_one this
  rw [RatFunc.eval, div_eq_iff h0, h1]

end ComplementaryLemmas.ZetaFunction
