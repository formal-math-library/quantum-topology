/-
Powers of a curve through one tend to the exponential of its derivative.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Powers of a curve through one

In a complete normed algebra with `‖1‖ = 1`, a curve `f` with `f 0 = 1` and derivative `Z` at `0`
satisfies `f (t / n) ^ n → exp (t Z)`.  For `f s = exp (s X) * exp (s Y)` this is the product
formula of Lie and Trotter, `(exp (X / n) * exp (Y / n)) ^ n → exp (X + Y)`.
-/

open Filter Topology Asymptotics

namespace ComplementaryLemmas

/-- For two elements of norm at most `M`, where `1 ≤ M`, the difference of the `n`-th powers has
norm at most `n * M ^ n` times the norm of the difference. -/
theorem norm_pow_sub_pow_le_mul {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] {a b : 𝔸} {M : ℝ}
    (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have h2 : ‖a ^ n * (a - b)‖ ≤ M ^ (n + 1) * ‖a - b‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact ((norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)).trans
        (pow_le_pow_right₀ hM n.le_succ)
    have h3 : ‖(a ^ n - b ^ n) * b‖ ≤ n * M ^ (n + 1) * ‖a - b‖ := by
      refine (norm_mul_le _ _).trans ((mul_le_mul ih hb (norm_nonneg _) (by positivity)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans (le_of_eq ?_))
    push_cast
    ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

/-- A curve `f` with `f 0 = 1` and derivative `Z` at `0` satisfies `f (t / n) ^ n → exp (t Z)`. -/
theorem tendsto_pow_exp_of_hasDerivAt {f : ℝ → 𝔸} {Z : 𝔸} (h1 : f 0 = 1)
    (hf : HasDerivAt f Z 0) (t : ℝ) :
    Tendsto (fun n : ℕ => f (t / n) ^ n) atTop (𝓝 (NormedSpace.exp (t • Z))) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  -- the one-parameter group with the same derivative
  have hg : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Z)) Z 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (0 : ℝ)
  have hs : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  -- both curves have norm at most `exp (C |s|)` near `0`
  have hbound : ∀ {h : ℝ → 𝔸}, h 0 = 1 → HasDerivAt h Z 0 →
      ∀ᶠ s in 𝓝 (0 : ℝ), ‖h s‖ ≤ Real.exp ((‖Z‖ + 1) * |s|) := by
    intro h h0 hh
    have h2 := (hasDerivAt_iff_isLittleO.1 hh).bound zero_lt_one
    filter_upwards [h2] with s hs
    rw [h0, sub_zero, one_mul, Real.norm_eq_abs] at hs
    have h3 : ‖h s‖ ≤ 1 + (‖Z‖ + 1) * |s| := by
      have h4 : h s = 1 + (s • Z + (h s - 1 - s • Z)) := by abel
      calc ‖h s‖ = ‖1 + (s • Z + (h s - 1 - s • Z))‖ := by rw [← h4]
        _ ≤ ‖(1 : 𝔸)‖ + (‖s • Z‖ + ‖h s - 1 - s • Z‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ 1 + (|s| * ‖Z‖ + |s|) := by
          rw [norm_one, norm_smul, Real.norm_eq_abs]
          gcongr
        _ = 1 + (‖Z‖ + 1) * |s| := by ring
    refine h3.trans ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hbf := hs.eventually (hbound h1 hf)
  have hbg := hs.eventually (hbound (by simp [NormedSpace.exp_zero]) hg)
  -- the difference of the two curves is small compared with `1 / n`
  have hd : (fun n : ℕ => f (t / n) - NormedSpace.exp ((t / n) • Z)) =o[atTop]
      fun n : ℕ => ((n : ℝ))⁻¹ := by
    have h2 := hasDerivAt_iff_isLittleO.1 (hf.fun_sub hg)
    simp only [zero_smul, NormedSpace.exp_zero, h1, sub_self, smul_zero, sub_zero] at h2
    refine (h2.comp_tendsto hs).trans_isBigO ?_
    refine IsBigO.of_bound |t| (Eventually.of_forall fun n => ?_)
    simp [div_eq_mul_inv]
  have hlim : Tendsto (fun n : ℕ => Real.exp ((‖Z‖ + 1) * |t|) *
      (n * ‖f (t / n) - NormedSpace.exp ((t / n) • Z)‖)) atTop (𝓝 0) := by
    have h2 := hd.norm_left.tendsto_div_nhds_zero
    have h3 : Tendsto (fun n : ℕ => n * ‖f (t / n) - NormedSpace.exp ((t / n) • Z)‖) atTop
        (𝓝 0) := by
      refine h2.congr fun n => ?_
      rw [div_inv_eq_mul, mul_comm]
    simpa using h3.const_mul (Real.exp ((‖Z‖ + 1) * |t|))
  have hdiff : Tendsto (fun n : ℕ => f (t / n) ^ n - NormedSpace.exp ((t / n) • Z) ^ n) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hbf, hbg, eventually_ge_atTop 1] with n hfn hgn hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    refine (norm_pow_sub_pow_le_mul (Real.one_le_exp (by positivity)) hfn hgn n).trans
      (le_of_eq ?_)
    rw [← Real.exp_nat_mul, abs_div, Nat.abs_cast]
    have h2 : (n : ℝ) * ((‖Z‖ + 1) * (|t| / n)) = (‖Z‖ + 1) * |t| := by
      field_simp
    rw [h2]
    ring
  have hexp : ∀ᶠ n : ℕ in atTop,
      NormedSpace.exp (t • Z) = NormedSpace.exp ((t / n) • Z) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn0]
  have h2 := hdiff.add (tendsto_const_nhds.congr' hexp)
  simpa using h2

end ComplementaryLemmas
