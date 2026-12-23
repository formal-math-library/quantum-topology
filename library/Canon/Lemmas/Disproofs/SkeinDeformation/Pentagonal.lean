/-
The pentagonal number theorem in the open unit disc, and the absence of zeros.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.Pentagonal.Ring
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Pentagonal numbers in the unit disc

Euler's pentagonal number theorem holds for complex numbers of absolute value less than one, and
the sum that it evaluates has no zero there.

## Main results

* `Disproofs.tprod_one_sub_pow_eq_tsum`: the theorem.
* `Disproofs.tsum_pentagonal_ne_zero`: the sum does not vanish.
-/

open Filter Topology

namespace Disproofs

variable {x : ℂ}

/-- The finite products of Euler's function are bounded. -/
theorem norm_prod_one_sub_pow_le (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤ Real.exp (1 - ‖x‖)⁻¹ := by
  have hs := summable_geometric_of_lt_one (norm_nonneg x) hx
  calc ‖∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖
      ≤ ∏ i ∈ Finset.range (n + 1), Real.exp (‖x‖ ^ i) := by
        rw [norm_prod]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow, add_comm]
        refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
        exact pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)
    _ = Real.exp (∑ i ∈ Finset.range (n + 1), ‖x‖ ^ i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 - ‖x‖)⁻¹ := Real.exp_le_exp.2 <| by
        rw [← tsum_geometric_of_lt_one (norm_nonneg x) hx]
        exact hs.sum_le_tsum _ fun _ _ => by positivity

/-- The powers at the pentagonal numbers are summable in pairs. -/
theorem summable_pentagonal (hx : ‖x‖ < 1) :
    Summable fun k : ℕ => (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) := by
  have h0 := norm_nonneg x
  refine .of_norm_bounded ((summable_geometric_of_lt_one h0 hx).mul_left 2) fun k => ?_
  have h1 := two_mul_natCast_pentagonal_neg (k : ℤ)
  have h2 := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_pow] <;>
    refine pow_le_pow_of_le_one h0 hx.le ?_ <;> zify <;> nlinarith

/-- **The pentagonal number theorem** in the open unit disc. -/
theorem tprod_one_sub_pow_eq_tsum (hx : ‖x‖ < 1) :
    ∏' n : ℕ, (1 - x ^ (n + 1)) =
      ∑' k : ℕ, (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) := by
  have h0 := norm_nonneg x
  set B := Real.exp (1 - ‖x‖)⁻¹
  have hterm : ∀ k n : ℕ, ‖x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      B * ‖x‖ ^ n := fun k n => by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (norm_prod_one_sub_pow_le hx k n)
      (pow_le_pow_of_le_one h0 hx.le (Nat.le_mul_of_pos_left n k.succ_pos)) (by positivity)
      (by positivity)
  have hgeo := (hasSum_geometric_of_lt_one h0 hx).mul_left B
  refine Pentagonal.tprod_one_sub_pow (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
    (fun k => .of_norm_bounded hgeo.summable (hterm k)) (fun k => ?_) (summable_pentagonal hx) ?_
  · refine multipliable_one_add_of_summable (f := fun n => -x ^ (n + k + 1)) ?_
    simpa [add_assoc] using (summable_nat_add_iff (k + 1)).2 (summable_geometric_of_lt_one h0 hx)
  · refine squeeze_zero_norm (fun k => ?_)
      (show Tendsto (fun k => ‖x‖ ^ k * (B * (1 - ‖x‖)⁻¹)) atTop (𝓝 0) by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hx).mul_const (B * (1 - ‖x‖)⁻¹))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    refine mul_le_mul (pow_le_pow_of_le_one h0 hx.le ?_) (tsum_of_norm_bounded hgeo (hterm k))
      (norm_nonneg _) (by positivity)
    rw [Nat.le_div_iff_mul_le two_pos]
    nlinarith

/-- The sum over the pentagonal numbers has no zero in the open unit disc. -/
theorem tsum_pentagonal_ne_zero (hx : ‖x‖ < 1) :
    ∑' k : ℕ, (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) ≠ 0 := by
  rw [← tprod_one_sub_pow_eq_tsum hx]
  refine tprod_one_add_ne_zero_of_summable (f := fun n => -x ^ (n + 1)) (fun n h => ?_) ?_
  · have h1 : x ^ (n + 1) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_pow, norm_one] at h2
    exact (pow_lt_one₀ (norm_nonneg _) hx n.succ_ne_zero).ne h2
  · simpa using (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg x) hx)

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
