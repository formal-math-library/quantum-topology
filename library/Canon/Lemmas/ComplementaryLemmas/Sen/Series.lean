import Canon.Lemmas.ComplementaryLemmas.Sen.Logarithm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The series of the logarithm

For `x` small `((1 + x)^{m!} - 1)/m!` tends to `x - x²/2 + x³/3 - …`.
-/

open Filter Topology

namespace ComplementaryLemmas.Sen

variable {p : ℕ} [hp : Fact p.Prime]

/-- A positive integer `n` has `p`-adic absolute value at least `1/n`. -/
theorem inv_norm_natCast_le {n : ℕ} (hn : n ≠ 0) : ‖(n : ℚ_[p])‖⁻¹ ≤ n := by
  have h0 : 0 < ‖(n : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hn)
  have hp1 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn), Padic.valuation_natCast, zpow_neg,
    inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

/-- The binomial coefficients `(m! - 1 choose i)` tend to `(-1)^i` in `ℚ_p`. -/
theorem tendsto_choose (i : ℕ) :
    Tendsto (fun m : ℕ => (((m.factorial - 1).choose i : ℕ) : ℚ_[p])) atTop (𝓝 ((-1) ^ i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : ((i + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 i.succ_ne_zero
    have h := (ih.mul (((tendsto_factorial (p := p)).sub_const 1).sub_const (i : ℚ_[p]))).mul_const
      ((i + 1 : ℕ) : ℚ_[p])⁻¹
    rw [show (-1 : ℚ_[p]) ^ i * (0 - 1 - i) * ((i + 1 : ℕ) : ℚ_[p])⁻¹ = (-1) ^ (i + 1) by
      push_cast at hi ⊢
      field_simp
      ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with m hm
    have hm' : i + 1 ≤ m.factorial := hm.trans m.self_le_factorial
    have := Nat.choose_succ_right_eq (m.factorial - 1) i
    rw [mul_inv_eq_iff_eq_mul₀ hi, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_one]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

/-- The quotients `(a^{m!} - 1)/m!` tend to the series of the logarithm, for `a` close to `1`. -/
theorem tendsto_series {a : A} (ha : ‖a - 1‖ < 1) :
    Tendsto (fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (a ^ m.factorial - 1)) atTop
      (𝓝 (∑' i : ℕ, ((-1) ^ i / (i + 1 : ℕ) : ℚ_[p]) • (a - 1) ^ (i + 1))) := by
  have hsum : Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) * ‖a - 1‖ ^ (i + 1) := by
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := ‖a - 1‖) (by rwa [norm_norm]))
    exact h.congr fun i => by rw [pow_one]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun (m i : ℕ) =>
    (((m.factorial - 1).choose i : ℕ) / (i + 1 : ℕ) : ℚ_[p]) • (a - 1) ^ (i + 1)) hsum
      (fun i => ((tendsto_choose i).div_const _).smul_const _) (Eventually.of_forall fun m i => ?_)
  · refine h.congr fun m => ?_
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero m.factorial_ne_zero
    have hN0 : ((N + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 N.succ_ne_zero
    rw [hN, Nat.succ_eq_add_one, Nat.add_sub_cancel, eq_inv_smul_iff₀ hN0,
      tsum_eq_sum (s := Finset.range (N + 1)) fun i hi => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using hi), Nat.cast_zero, zero_div, zero_smul]]
    conv_rhs => rw [← sub_add_cancel a 1, (Commute.one_right (a - 1)).add_pow,
      Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((i + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 i.succ_ne_zero
    rw [smul_smul, ← mul_div_assoc, ← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul,
      mul_div_cancel_right₀ _ hi, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  · rw [norm_smul, norm_div]
    have h1 : ‖(((m.factorial - 1).choose i : ℕ) : ℚ_[p])‖ ≤ 1 := by
      exact_mod_cast Padic.norm_int_le_one ((m.factorial - 1).choose i)
    refine mul_le_mul ?_ (norm_pow_le' _ i.succ_pos) (norm_nonneg _) (by positivity)
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) h1).trans (inv_norm_natCast_le i.succ_ne_zero)

end ComplementaryLemmas.Sen
