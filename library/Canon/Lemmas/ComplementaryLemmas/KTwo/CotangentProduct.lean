/-
A function whose logarithmic derivative is `π z cot (π z)`.
-/
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# A function with the logarithmic derivative `π z cot (π z)`

The residue of `π z cot (π z)` at each integer `n` is `n`, so it is the logarithmic derivative of a
one-valued function, the infinite product of `((n - z) / (n + z)) ^ n exp (2 z)` times `exp z`.

## Main result

* `ComplementaryLemmas.exists_hasDerivAt_mul_cot`: such a function exists outside the integers.
-/

noncomputable section

open Filter Complex
open scoped Topology Real

namespace ComplementaryLemmas

/-- The factors of the product. -/
def cotFactor (n : ℕ) (z : ℂ) : ℂ :=
  exp (2 * z) * ((n + 1 - z) / (n + 1 + z)) ^ (n + 1)

/-- The factors tend to `1` like the inverse squares. -/
theorem norm_cotFactor_sub_one_le {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (hn : 2 * R ^ 3 ≤ n + 1) {z : ℂ}
    (hz : ‖z‖ ≤ R) : ‖cotFactor n z - 1‖ ≤ 4 * R ^ 3 * ((n + 1 : ℝ) ^ 2)⁻¹ := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn0.ne'
  have hR3 : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  set w : ℂ := z / (n + 1) with hw
  have hwn : ‖w‖ = ‖z‖ / (n + 1) := by
    rw [hw, norm_div, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg hn0.le]
  have hw1 : ‖w‖ ≤ 1 / 2 := by
    rw [hwn, div_le_iff₀ hn0]
    linarith
  have hw2 : ‖w‖ < 1 := hw1.trans_lt (by norm_num)
  have h1 := norm_log_sub_logTaylor_le 2 hw2
  have h2 := norm_log_sub_logTaylor_le 2 (z := -w) (by rwa [norm_neg])
  have h3 : ‖2 * w + (log (1 + -w) - log (1 + w))‖ ≤ 2 * ‖w‖ ^ 3 := by
    have h4 : 2 * w + (log (1 + -w) - log (1 + w)) =
        (log (1 + -w) - logTaylor (2 + 1) (-w)) - (log (1 + w) - logTaylor (2 + 1) w) := by
      simp only [logTaylor, Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      ring
    rw [h4]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans ?_)
    rw [norm_neg]
    have h5 : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have h6 : 0 ≤ ‖w‖ ^ 3 := by positivity
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have h7 : 1 + w ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hw2
    exact lt_irrefl _ hw2
  have h8 : 1 + -w ≠ 0 := fun h => by
    rw [show w = 1 by linear_combination -h, norm_one] at hw2
    exact lt_irrefl _ hw2
  have h9 : cotFactor n z = exp ((n + 1) * (2 * w + (log (1 + -w) - log (1 + w)))) := by
    rw [mul_add, exp_add, cotFactor, hw, show ((n : ℂ) + 1) * (2 * (z / (n + 1))) = 2 * z by
      field_simp, ← hw]
    congr 1
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, exp_nat_mul, exp_sub,
      exp_log h7, exp_log h8]
    congr 1
    rw [hw]
    push_cast
    field_simp
    ring
  have h10 : ‖((n : ℂ) + 1) * (2 * w + (log (1 + -w) - log (1 + w)))‖ ≤
      2 * R ^ 3 * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg hn0.le]
    refine (mul_le_mul_of_nonneg_left h3 hn0.le).trans ?_
    rw [hwn, div_pow]
    have h11 : ‖z‖ ^ 3 ≤ R ^ 3 := by gcongr
    rw [show ((n : ℝ) + 1) * (2 * (‖z‖ ^ 3 / (n + 1) ^ 3)) = 2 * ‖z‖ ^ 3 * ((n + 1 : ℝ) ^ 2)⁻¹ by
      field_simp]
    gcongr
  have h12 : 2 * R ^ 3 * ((n + 1 : ℝ) ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    refine hn.trans ?_
    nlinarith
  rw [h9]
  refine (norm_exp_sub_one_le (h10.trans h12)).trans ?_
  linarith

/-- The derivative of a factor. -/
theorem hasDerivAt_cotFactor {z : ℂ} (hz : z ∈ integerComplement) (n : ℕ) :
    cotFactor n z ≠ 0 ∧ HasDerivAt (cotFactor n) (cotFactor n z * (z * cotTerm z n)) z := by
  have h1 : (n : ℂ) + 1 + z ≠ 0 := fun h => hz ⟨-(n + 1), by push_cast; linear_combination -h⟩
  have h2 : (n : ℂ) + 1 - z ≠ 0 := fun h => hz ⟨n + 1, by push_cast; linear_combination h⟩
  have h3 : z - (n + 1) ≠ 0 := fun h => h2 (by linear_combination -h)
  have h4 : z + (n + 1) ≠ 0 := fun h => h1 (by linear_combination h)
  refine ⟨mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (div_ne_zero h2 h1)), ?_⟩
  have h5 : HasDerivAt (fun z : ℂ => exp (2 * z)) (exp (2 * z) * 2) z := by
    simpa using ((hasDerivAt_id z).const_mul 2).cexp
  have h6 : HasDerivAt (fun z : ℂ => ((n : ℂ) + 1 - z) / (n + 1 + z))
      ((-1 * (n + 1 + z) - (n + 1 - z) * 1) / (n + 1 + z) ^ 2) z :=
    ((hasDerivAt_id z).const_sub _).div ((hasDerivAt_id z).const_add _) h1
  convert! h5.mul (h6.fun_pow (n + 1)) using 1
  rw [cotFactor, cotTerm, Nat.add_sub_cancel, pow_succ]
  generalize (((n : ℂ) + 1 - z) / (n + 1 + z)) ^ n = P
  push_cast
  field_simp
  ring

/-- There is a function without zeros outside the integers whose logarithmic derivative is
`π z cot (π z)`. -/
theorem exists_hasDerivAt_mul_cot : ∃ Q : ℂ → ℂ, ∀ z ∈ integerComplement,
    Q z ≠ 0 ∧ HasDerivAt Q (Q z * (π * z * cot (π * z))) z := by
  refine ⟨fun z => exp z * ∏' n, cotFactor n z, fun z hz => ?_⟩
  set R : ℝ := ‖z‖ + 1
  have hR : 1 ≤ R := by
    have := norm_nonneg z
    linarith
  set K : Set ℂ := integerComplement ∩ Metric.ball 0 R
  have hK : IsOpen K := isOpen_compl_range_intCast.inter Metric.isOpen_ball
  have hzK : z ∈ K := ⟨hz, mem_ball_zero_iff.2 (lt_add_one _)⟩
  have hu : Summable fun n : ℕ => 4 * R ^ 3 * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    refine Summable.mul_left _ ?_
    exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hle : ∀ᶠ n : ℕ in atTop, ∀ w ∈ K, ‖cotFactor n w - 1‖ ≤ 4 * R ^ 3 * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * R ^ 3)] with n hn w hw
    exact norm_cotFactor_sub_one_le hR (hn.trans (by linarith)) (mem_ball_zero_iff.1 hw.2).le
  have hd : ∀ n, DifferentiableOn ℂ (cotFactor n) K := fun n w hw =>
    (hasDerivAt_cotFactor hw.1 n).2.differentiableAt.differentiableWithinAt
  have hprod : MultipliableLocallyUniformlyOn cotFactor K := by
    simpa using Summable.multipliableLocallyUniformlyOn_nat_one_add hK hu hle fun n =>
      ((hd n).sub_const 1).continuousOn
  have hne : ∏' n, cotFactor n z ≠ 0 := by
    have h1 := tprod_one_add_ne_zero_of_summable (f := fun n => cotFactor n z - 1)
      (fun n => by simpa using (hasDerivAt_cotFactor hz n).1)
      (hu.of_norm_bounded_eventually_nat (by simpa using hle.mono fun n hn => hn z hzK))
    simpa using h1
  have hlog : ∀ n, logDeriv (cotFactor n) z = z * cotTerm z n := fun n => by
    rw [logDeriv_apply, (hasDerivAt_cotFactor hz n).2.deriv,
      mul_div_cancel_left₀ _ (hasDerivAt_cotFactor hz n).1]
  have hsum := logDeriv_tprod_eq_tsum hK hzK (fun n => (hasDerivAt_cotFactor hz n).1) hd
    (by simpa only [hlog] using (summable_cotTerm hz).mul_left z) hprod hne
  simp only [hlog, tsum_mul_left, ← cot_series_rep' hz] at hsum
  have hdiff : DifferentiableAt ℂ (fun w => ∏' n, cotFactor n w) z :=
    (hprod.hasProdLocallyUniformlyOn.differentiableOn (.of_forall fun s => by fun_prop) hK z
      hzK).differentiableAt (hK.mem_nhds hzK)
  refine ⟨mul_ne_zero (exp_ne_zero _) hne, ?_⟩
  convert! (hasDerivAt_exp z).mul hdiff.hasDerivAt using 1
  rw [logDeriv_apply, div_eq_iff hne] at hsum
  rw [hsum]
  have hz0 := integerComplement.ne_zero hz
  field_simp
  ring

end ComplementaryLemmas

end
