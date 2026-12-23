/-
The growth of a sum of tangents.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.GaussSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The growth of a sum of tangents

The sum of `tan (π c / 2 r)` over the `c < r` of the parity of `r + 1` is of the size `r log r`.
-/

namespace Disproofs

open Finset Filter Asymptotics
open scoped Real

/-- The sum of `tan (π c / 2 r)` over the numbers `c < r` of the parity of `r + 1`. -/
noncomputable def tanSum (r : ℕ) : ℝ :=
  ∑ c ∈ range r, if (2 : ℤ) ∣ r + ((c : ℤ) + 1) then Real.tan (π * c / (2 * r)) else 0

theorem tangent_exp (r : ℕ) (c : ℤ) : tangent (Complex.exp (π * Complex.I / r)) r c =
    -Complex.I * ((if (2 : ℤ) ∣ r + (c + 1) then Real.tan (π * c / (2 * r)) else 0 : ℝ) : ℂ) := by
  unfold tangent
  split_ifs with h
  · have h1 : Complex.exp (π * Complex.I / r) ^ c =
        Complex.exp ((π * c / (2 * r) : ℝ) * Complex.I) *
          Complex.exp ((π * c / (2 * r) : ℝ) * Complex.I) := by
      rw [← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, Complex.ofReal_tan, Complex.tan, Complex.sin, Complex.cos, neg_mul _ Complex.I,
      Complex.exp_neg]
    have h2 := Complex.exp_ne_zero ((π * c / (2 * r) : ℝ) * Complex.I)
    set x := Complex.exp ((π * c / (2 * r) : ℝ) * Complex.I)
    have h3 : x⁻¹ / 2 ≠ 0 := div_ne_zero (inv_ne_zero h2) two_ne_zero
    rw [show (x⁻¹ - x) * Complex.I / 2 = x⁻¹ / 2 * ((1 - x * x) * Complex.I) by field_simp,
      show (x + x⁻¹) / 2 = x⁻¹ / 2 * (1 + x * x) by field_simp; ring, mul_div_mul_left _ _ h3,
      mul_div_right_comm, mul_left_comm, neg_mul, Complex.I_mul_I]
    ring
  · simp

theorem norm_sum_tangent (r : ℕ) :
    ‖∑ c ∈ range r, tangent (Complex.exp (π * Complex.I / r)) r c‖ = |tanSum r| := by
  simp only [tangent_exp, ← mul_sum]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, tanSum]
  simp

theorem tan_nonneg_of_lt {r c : ℕ} (hc : c < r) : 0 ≤ Real.tan (π * c / (2 * r)) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have hc' : (c : ℝ) < r := by exact_mod_cast hc
  refine Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos]

/-- The sum is at most `r (1 + log r)`. -/
theorem tanSum_le (r : ℕ) : tanSum r ≤ r * (1 + Real.log r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [tanSum]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ∀ c ∈ range r, (if (2 : ℤ) ∣ r + ((c : ℤ) + 1) then Real.tan (π * c / (2 * r)) else 0) ≤
      r * ((r - 1 - c : ℕ) + 1 : ℝ)⁻¹ := by
    intro c hc
    have hcr := mem_range.1 hc
    have hj : ((r - 1 - c : ℕ) : ℝ) + 1 = r - c := by
      rw [← Nat.cast_sub hcr.le, ← Nat.cast_succ]
      congr 1
      omega
    have hj0 : (0 : ℝ) < r - c := sub_pos.2 (by exact_mod_cast hcr)
    rw [hj]
    split_ifs
    · have h2 : Real.tan (π * c / (2 * r)) = (Real.tan (π * (r - c) / (2 * r)))⁻¹ := by
        rw [← Real.tan_pi_div_two_sub]
        congr 1
        field_simp
        ring
      have h3 : π * (r - c) / (2 * r) ≤ π / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
      rcases h3.eq_or_lt with h3 | h3
      · rw [h2, h3, Real.tan_pi_div_two, inv_zero]
        positivity
      · have h4 := Real.lt_tan (div_pos (mul_pos Real.pi_pos hj0) (by positivity)) h3
        rw [h2, ← div_eq_mul_inv, inv_le_comm₀ (lt_trans (by positivity) h4) (by positivity)]
        refine le_trans ?_ h4.le
        rw [inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hj0.le hr0.le) (sub_nonneg.2 Real.two_le_pi)]
    · positivity
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_range_reflect (fun i => ((i : ℝ) + 1)⁻¹) r]
  refine mul_le_mul_of_nonneg_left ?_ hr0.le
  have h5 := harmonic_le_one_add_log r
  simp only [harmonic] at h5
  push_cast at h5
  exact h5

theorem tan_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.tan x ≤ 2 * x := by
  have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h3 := Real.sin_le h0
  have h4 : (1 : ℝ) / 2 ≤ Real.cos x := by nlinarith
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  nlinarith

/-- The sum is at least `r / 2 π` times the logarithm of `r / 4`. -/
theorem le_tanSum (r : ℕ) : r / (2 * π) * Real.log ((r / 4 : ℕ) + 1) ≤ tanSum r := by
  have hinj : Set.InjOn (fun i => r - (2 * i + 1)) (range (r / 4) : Set ℕ) := by
    intro i hi j hj hij
    have h1 := mem_range.1 (mem_coe.1 hi)
    have h2 := mem_range.1 (mem_coe.1 hj)
    simp only at hij
    omega
  have hsub : (range (r / 4)).image (fun i => r - (2 * i + 1)) ⊆ range r := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    have := mem_range.1 hi
    exact mem_range.2 (by omega)
  have h1 : ∑ i ∈ range (r / 4), (r / (2 * π) * ((i : ℝ) + 1)⁻¹) ≤ tanSum r := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun c hc _ => ?_)
    · rw [sum_image hinj]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.1 hi
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hcast : ((r - (2 * i + 1) : ℕ) : ℝ) = r - (2 * i + 1) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [if_pos (by omega), hcast]
      have h2 : π * (r - (2 * i + 1)) / (2 * r) = π / 2 - π * (2 * i + 1) / (2 * r) := by
        field_simp
      have h3 : π * (2 * i + 1) / (2 * r) < 1 := by
        rw [div_lt_one (by positivity)]
        have h4 : (4 * i + 4 : ℝ) ≤ r := by exact_mod_cast (by omega : 4 * i + 4 ≤ r)
        nlinarith [Real.pi_le_four]
      have h4 := tan_le_two_mul (by positivity) h3.le
      have h5 : 0 < Real.tan (π * (2 * i + 1) / (2 * r)) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
          (h3.trans_le (by linarith [Real.two_le_pi]))
      rw [h2, Real.tan_pi_div_two_sub, le_inv_comm₀ (by positivity) h5]
      refine h4.trans ?_
      rw [mul_inv, inv_inv, inv_div, ← mul_div_assoc, ← mul_div_right_comm,
        div_le_div_iff₀ (by positivity) hr0]
      have h6 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h7 : 0 ≤ π * r := by positivity
      nlinarith
    · split_ifs
      · exact tan_nonneg_of_lt (mem_range.1 hc)
      · exact le_rfl
  refine le_trans ?_ h1
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 := log_add_one_le_harmonic (r / 4)
  simp only [harmonic] at h5
  push_cast at h5
  exact h5

/-- The quotient of the sum by `r` tends to infinity. -/
theorem tendsto_tanSum_div : Tendsto (fun r : ℕ => tanSum r / r) atTop atTop := by
  have h0 : Tendsto (fun r : ℕ => (((r / 4 : ℕ) : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by norm_num)))
  have h1 : Tendsto (fun r : ℕ => (2 * π)⁻¹ * Real.log ((r / 4 : ℕ) + 1)) atTop atTop :=
    (Real.tendsto_log_atTop.comp h0).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_div_iff₀ hr0]
  refine le_trans (le_of_eq ?_) (le_tanSum r)
  rw [div_eq_mul_inv]
  ring

/-- The quotient of the sum by `r` is smaller than every power of `r`. -/
theorem tanSum_div_isLittleO {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℕ => tanSum r / r) =o[atTop] fun r : ℕ => (r : ℝ) ^ ε := by
  have h0 : (fun x : ℝ => 1 + Real.log x) =o[atTop] fun x : ℝ => x ^ ε :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_rpow_atTop hε)))).add (isLittleO_log_rpow_atTop hε)
  have h1 : (fun r : ℕ => 1 + Real.log r) =o[atTop] fun r : ℕ => (r : ℝ) ^ ε :=
    h0.comp_tendsto tendsto_natCast_atTop_atTop
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h1
  filter_upwards [eventually_gt_atTop 0, tendsto_tanSum_div.eventually_ge_atTop 0] with r hr h0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [one_mul, Real.norm_of_nonneg h0, div_le_iff₀ hr0, mul_comm]
  exact (tanSum_le r).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hr0.le)

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
