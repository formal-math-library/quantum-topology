/-
Integrals of logarithmic derivatives of curves in the punctured plane that cross the negative
real axis at most once, and the two winding integrals of a strand pushed off another one.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The logarithmic derivative along a curve that crosses the cut once

For a curve `h` in the complex plane without the origin, the integral of `h' / h` over an
interval is the difference of the values of the principal logarithm at the ends as long as the
curve stays in the slit plane. If the curve crosses the negative real axis once, upwards or
downwards, the integral differs from that difference by `-2πi` or `2πi`.

This is applied to the quotient `(u + ξ e) / (u - ξ e)` of the two push-offs of the difference
`u` of the positions of two strands, one of which is pushed by the bump `ξ` in the direction
`e` and in the opposite direction.

## Main results

* `Complex.integral_div_eq_log_sub_log`: a curve in the slit plane.
* `Complex.integral_div_eq_log_sub_log_sub`, `Complex.integral_div_eq_log_sub_log_add`: a curve
  crossing the negative real axis once, with increasing or decreasing imaginary part.
* `Complex.integral_pushoff_sub_eq_zero`, `Complex.integral_pushoff_sub_eq`: the difference of
  the logarithmic derivatives of the two push-offs has the integral `0` if the strands do not
  cross, and `2πi` or `-2πi` if they cross once.
* `Analysis.integral_logDeriv_add_sub_eq_zero`, `Analysis.integral_logDeriv_add_sub_eq_two_pi_I`,
  `Analysis.integral_logDeriv_add_sub_eq_neg_two_pi_I`: the same for the direction `e = 1` and
  continuously differentiable functions on an open set.
-/

open scoped ContDiff

open Set Filter Topology MeasureTheory

namespace Complex

variable {a b : ℝ} {h h' : ℝ → ℂ}

/-- The quotient `h' / h` of a curve with continuous derivative that avoids the origin is
continuous. -/
theorem continuousOn_div_of_hasDerivAt (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t)
    (hc : ContinuousOn h' (Icc a b)) (h0 : ∀ t ∈ Icc a b, h t ≠ 0) :
    ContinuousOn (fun t => h' t / h t) (Icc a b) :=
  hc.div (fun t ht => (hd t ht).continuousAt.continuousWithinAt) h0

/-- The integral of `h' / h` along a curve in the slit plane is the difference of the principal
logarithms of the ends. -/
theorem integral_div_eq_log_sub_log (hab : a ≤ b) (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t)
    (hc : ContinuousOn h' (Icc a b)) (hs : ∀ t ∈ Icc a b, h t ∈ slitPlane) :
    ∫ t in a..b, h' t / h t = log (h b) - log (h a) := by
  have hcont := continuousOn_div_of_hasDerivAt hd hc fun t ht => slitPlane_ne_zero (hs t ht)
  rw [← uIcc_of_le hab] at hcont hd hs
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hd t ht).clog_real (hs t ht)) hcont.intervalIntegrable

/-- The integral of `h' / h` along a curve that stays in the slit plane before its end, where
the principal logarithm has the limit `c` along the curve. -/
theorem integral_div_eq_sub_log_of_tendsto (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc a b))
    (h0 : ∀ t ∈ Icc a b, h t ≠ 0) (hs : ∀ t ∈ Ico a b, h t ∈ slitPlane) {S : Set ℂ} {c : ℂ}
    (hlog : Tendsto log (𝓝[S] (h b)) (𝓝 c)) (hev : ∀ᶠ t in 𝓝[<] b, h t ∈ S) :
    ∫ t in a..b, h' t / h t = c - log (h a) := by
  have hcont := continuousOn_div_of_hasDerivAt hd hc h0
  have hint : IntegrableOn (fun t => h' t / h t) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hcont.integrableOn_compact isCompact_Icc
  have hF : Tendsto (fun x => ∫ t in a..x, h' t / h t) (𝓝[<] b)
      (𝓝 (∫ t in a..b, h' t / h t)) := by
    have h1 : ContinuousWithinAt (fun x => ∫ t in a..x, h' t / h t) (Ioo a b) b :=
      ((intervalIntegral.continuousOn_primitive_interval hint) b right_mem_uIcc).mono
        fun x hx => by
          rw [uIcc_of_le hab.le]
          exact ⟨hx.1.le, hx.2.le⟩
    have h2 := h1.tendsto
    rwa [nhdsWithin_Ioo_eq_nhdsLT hab] at h2
  have hG : Tendsto (fun x => log (h x) - log (h a)) (𝓝[<] b) (𝓝 (c - log (h a))) := by
    refine Tendsto.sub (hlog.comp ?_) tendsto_const_nhds
    exact tendsto_nhdsWithin_iff.2
      ⟨((hd b (right_mem_Icc.2 hab.le)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, hev⟩
  have heq : (fun x => ∫ t in a..x, h' t / h t) =ᶠ[𝓝[<] b] fun x => log (h x) - log (h a) := by
    have hmem : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
    filter_upwards [hmem] with x hx
    exact integral_div_eq_log_sub_log hx.1.le
      (fun t ht => hd t ⟨ht.1, ht.2.trans hx.2.le⟩)
      (hc.mono fun t ht => ⟨ht.1, ht.2.trans hx.2.le⟩)
      fun t ht => hs t ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩
  exact tendsto_nhds_unique hF (hG.congr' heq.symm)

/-- The integral of `h' / h` along a curve that stays in the slit plane after its start, where
the principal logarithm has the limit `c` along the curve. -/
theorem integral_div_eq_log_sub_of_tendsto (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc a b))
    (h0 : ∀ t ∈ Icc a b, h t ≠ 0) (hs : ∀ t ∈ Ioc a b, h t ∈ slitPlane) {S : Set ℂ} {c : ℂ}
    (hlog : Tendsto log (𝓝[S] (h a)) (𝓝 c)) (hev : ∀ᶠ t in 𝓝[>] a, h t ∈ S) :
    ∫ t in a..b, h' t / h t = log (h b) - c := by
  have hcont := continuousOn_div_of_hasDerivAt hd hc h0
  have hint : IntegrableOn (fun t => h' t / h t) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hcont.integrableOn_compact isCompact_Icc
  have hF : Tendsto (fun x => ∫ t in x..b, h' t / h t) (𝓝[>] a)
      (𝓝 (∫ t in a..b, h' t / h t)) := by
    have h1 : ContinuousWithinAt (fun x => ∫ t in x..b, h' t / h t) (Ioo a b) a :=
      ((intervalIntegral.continuousOn_primitive_interval_left hint) a left_mem_uIcc).mono
        fun x hx => by
          rw [uIcc_of_le hab.le]
          exact ⟨hx.1.le, hx.2.le⟩
    have h2 := h1.tendsto
    rwa [nhdsWithin_Ioo_eq_nhdsGT hab] at h2
  have hG : Tendsto (fun x => log (h b) - log (h x)) (𝓝[>] a) (𝓝 (log (h b) - c)) := by
    refine Tendsto.sub tendsto_const_nhds (hlog.comp ?_)
    exact tendsto_nhdsWithin_iff.2
      ⟨((hd a (left_mem_Icc.2 hab.le)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, hev⟩
  have heq : (fun x => ∫ t in x..b, h' t / h t) =ᶠ[𝓝[>] a] fun x => log (h b) - log (h x) := by
    have hmem : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    filter_upwards [hmem] with x hx
    exact integral_div_eq_log_sub_log hx.2.le
      (fun t ht => hd t ⟨hx.1.le.trans ht.1, ht.2⟩)
      (hc.mono fun t ht => ⟨hx.1.le.trans ht.1, ht.2⟩)
      fun t ht => hs t ⟨lt_of_lt_of_le hx.1 ht.1, ht.2⟩
  exact tendsto_nhds_unique hF (hG.congr' heq.symm)

/-- The imaginary part of a curve through a real point with increasing imaginary part is
negative just before the point and positive just after it. -/
theorem eventually_im_neg_and_pos {t₀ : ℝ} {d : ℂ} (hd : HasDerivAt h d t₀)
    (him : (h t₀).im = 0) (hpos : 0 < d.im) :
    (∀ᶠ t in 𝓝[<] t₀, (h t).im < 0) ∧ ∀ᶠ t in 𝓝[>] t₀, 0 < (h t).im := by
  have h1 : HasDerivAt (fun t => (h t).im) d.im t₀ :=
    imCLM.hasFDerivAt.comp_hasDerivAt t₀ hd
  have h2 := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun t => (h t).im) (x₀ := t₀)
    (by rw [h1.deriv]; exact hpos) him
  constructor
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hlt
    have h3 : SignType.sign (t - t₀) = -1 := sign_neg (sub_neg.2 hlt)
    rw [h3] at ht
    exact sign_eq_neg_one_iff.1 ht
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hlt
    have h3 : SignType.sign (t - t₀) = 1 := sign_pos (sub_pos.2 hlt)
    rw [h3] at ht
    exact sign_eq_one_iff.1 ht

/-- **A curve that crosses the cut upwards.**  Let `h` be a curve in the complex plane without
the origin that meets the negative real axis at the time `t₀` alone, with increasing imaginary
part there. Then the integral of `h' / h` is the difference of the principal logarithms of the
ends minus `2πi`. -/
theorem integral_div_eq_log_sub_log_sub {t₀ : ℝ} (hat : a < t₀) (htb : t₀ < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc a b))
    (h0 : ∀ t ∈ Icc a b, h t ≠ 0) (hs : ∀ t ∈ Icc a b, t ≠ t₀ → h t ∈ slitPlane)
    (hre : (h t₀).re < 0) (him : (h t₀).im = 0) (hpos : 0 < (h' t₀).im) :
    ∫ t in a..b, h' t / h t = log (h b) - log (h a) - 2 * Real.pi * I := by
  have ht₀ : t₀ ∈ Icc a b := ⟨hat.le, htb.le⟩
  obtain ⟨hl, hr⟩ := eventually_im_neg_and_pos (hd t₀ ht₀) him hpos
  have hcont := continuousOn_div_of_hasDerivAt hd hc h0
  have h1 := integral_div_eq_sub_log_of_tendsto hat
    (fun t ht => hd t ⟨ht.1, ht.2.trans htb.le⟩) (hc.mono fun t ht => ⟨ht.1, ht.2.trans htb.le⟩)
    (fun t ht => h0 t ⟨ht.1, ht.2.trans htb.le⟩)
    (fun t ht => hs t ⟨ht.1, ht.2.le.trans htb.le⟩ ht.2.ne)
    (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him) hl
  have h2 := integral_div_eq_log_sub_of_tendsto htb
    (fun t ht => hd t ⟨hat.le.trans ht.1, ht.2⟩) (hc.mono fun t ht => ⟨hat.le.trans ht.1, ht.2⟩)
    (fun t ht => h0 t ⟨hat.le.trans ht.1, ht.2⟩)
    (fun t ht => hs t ⟨hat.le.trans ht.1.le, ht.2⟩ ht.1.ne')
    (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him)
    (hr.mono fun t ht => le_of_lt ht)
  have hi1 : IntervalIntegrable (fun t => h' t / h t) volume a t₀ :=
    (hcont.mono (Icc_subset_Icc_right htb.le)).intervalIntegrable_of_Icc hat.le
  have hi2 : IntervalIntegrable (fun t => h' t / h t) volume t₀ b :=
    (hcont.mono (Icc_subset_Icc_left hat.le)).intervalIntegrable_of_Icc htb.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
  ring

/-- **A curve that crosses the cut downwards.**  Let `h` be a curve in the complex plane without
the origin that meets the negative real axis at the time `t₀` alone, with decreasing imaginary
part there. Then the integral of `h' / h` is the difference of the principal logarithms of the
ends plus `2πi`. -/
theorem integral_div_eq_log_sub_log_add {t₀ : ℝ} (hat : a < t₀) (htb : t₀ < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc a b))
    (h0 : ∀ t ∈ Icc a b, h t ≠ 0) (hs : ∀ t ∈ Icc a b, t ≠ t₀ → h t ∈ slitPlane)
    (hre : (h t₀).re < 0) (him : (h t₀).im = 0) (hneg : (h' t₀).im < 0) :
    ∫ t in a..b, h' t / h t = log (h b) - log (h a) + 2 * Real.pi * I := by
  have ht₀ : t₀ ∈ Icc a b := ⟨hat.le, htb.le⟩
  obtain ⟨hl, hr⟩ := eventually_im_neg_and_pos (h := fun t => -h t) (hd t₀ ht₀).neg
    (by rw [neg_im, him, neg_zero]) (by rw [neg_im]; exact neg_pos.2 hneg)
  have hcont := continuousOn_div_of_hasDerivAt hd hc h0
  have h1 := integral_div_eq_sub_log_of_tendsto hat
    (fun t ht => hd t ⟨ht.1, ht.2.trans htb.le⟩) (hc.mono fun t ht => ⟨ht.1, ht.2.trans htb.le⟩)
    (fun t ht => h0 t ⟨ht.1, ht.2.trans htb.le⟩)
    (fun t ht => hs t ⟨ht.1, ht.2.le.trans htb.le⟩ ht.2.ne)
    (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him)
    (hl.mono fun t ht => by
      rw [neg_im] at ht
      exact le_of_lt (neg_neg_iff_pos.1 ht))
  have h2 := integral_div_eq_log_sub_of_tendsto htb
    (fun t ht => hd t ⟨hat.le.trans ht.1, ht.2⟩) (hc.mono fun t ht => ⟨hat.le.trans ht.1, ht.2⟩)
    (fun t ht => h0 t ⟨hat.le.trans ht.1, ht.2⟩)
    (fun t ht => hs t ⟨hat.le.trans ht.1.le, ht.2⟩ ht.1.ne')
    (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him)
    (hr.mono fun t ht => by
      rw [neg_im] at ht
      exact neg_pos.1 ht)
  have hi1 : IntervalIntegrable (fun t => h' t / h t) volume a t₀ :=
    (hcont.mono (Icc_subset_Icc_right htb.le)).intervalIntegrable_of_Icc hat.le
  have hi2 : IntervalIntegrable (fun t => h' t / h t) volume t₀ b :=
    (hcont.mono (Icc_subset_Icc_left hat.le)).intervalIntegrable_of_Icc htb.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
  ring

/-! ### Pushing a strand off another one -/

section Pushoff

variable {u u' : ℝ → ℂ} {ξ ξ' : ℝ → ℝ} {e : ℂ}

/-- The quotient of the two push-offs `u + ξ e` and `u - ξ e` of the difference `u` of two
strands, and its derivative. -/
theorem hasDerivAt_pushoff_div {t : ℝ} (hu : HasDerivAt u (u' t) t) (hξ : HasDerivAt ξ (ξ' t) t)
    (hm : u t - ξ t * e ≠ 0) :
    HasDerivAt (fun t => (u t + ξ t * e) / (u t - ξ t * e))
      (((u' t + ξ' t * e) * (u t - ξ t * e) - (u t + ξ t * e) * (u' t - ξ' t * e)) /
        (u t - ξ t * e) ^ 2) t :=
  (hu.add (hξ.ofReal_comp.mul_const e)).div (hu.sub (hξ.ofReal_comp.mul_const e)) hm

/-- The quotient of the two push-offs of `u` is a negative real number or zero only if `u` is a
multiple `s ξ e` of the push-off vector with `-1 ≤ s < 1`. -/
theorem pushoff_div_mem_slitPlane {t : ℝ} (hm : u t - ξ t * e ≠ 0)
    (hs : ∀ s : ℝ, -1 ≤ s → s < 1 → u t ≠ s * ξ t * e) :
    (u t + ξ t * e) / (u t - ξ t * e) ∈ slitPlane := by
  by_contra hcon
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  set q : ℂ := (u t + ξ t * e) / (u t - ξ t * e) with hq
  have hq' : q = ((q.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  have h1 : u t + ξ t * e = q.re * (u t - ξ t * e) := by
    rw [← hq', hq, div_mul_cancel₀ _ hm]
  have h2 : (1 - q.re) ≠ 0 := by linarith
  refine hs ((q.re + 1) / (q.re - 1)) ?_ ?_ ?_
  · rw [le_div_iff_of_neg (by linarith)]
    linarith
  · rw [div_lt_one_of_neg (by linarith)]
    linarith
  · have h3 : ((1 - q.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
    have h4 : ((q.re - 1 : ℝ) : ℂ) ≠ 0 := by
      have : q.re - 1 ≠ 0 := by linarith
      exact_mod_cast this
    push_cast at h3 h4 ⊢
    field_simp
    linear_combination (-1 : ℂ) * h1

variable (hu : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t) (hξ : ∀ t ∈ Icc a b, HasDerivAt ξ (ξ' t) t)
  (hcu : ContinuousOn u' (Icc a b)) (hcξ : ContinuousOn ξ' (Icc a b))
  (hp : ∀ t ∈ Icc a b, u t + ξ t * e ≠ 0) (hm : ∀ t ∈ Icc a b, u t - ξ t * e ≠ 0)

include hu hξ hcu hcξ hm in
/-- The derivative of the quotient of the two push-offs is continuous. -/
theorem continuousOn_pushoff_div_deriv :
    ContinuousOn (fun t => ((u' t + ξ' t * e) * (u t - ξ t * e) -
      (u t + ξ t * e) * (u' t - ξ' t * e)) / (u t - ξ t * e) ^ 2) (Icc a b) := by
  have h1 : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun t => (ξ t : ℂ)) (Icc a b) :=
    continuous_ofReal.comp_continuousOn fun t ht => (hξ t ht).continuousAt.continuousWithinAt
  have h3 : ContinuousOn (fun t => (ξ' t : ℂ)) (Icc a b) :=
    continuous_ofReal.comp_continuousOn hcξ
  have h4 : ContinuousOn (fun t => u t - ξ t * e) (Icc a b) :=
    h1.sub (h2.mul continuousOn_const)
  exact (((hcu.add (h3.mul continuousOn_const)).mul h4).sub
    ((h1.add (h2.mul continuousOn_const)).mul (hcu.sub (h3.mul continuousOn_const)))).div
      (h4.pow 2) fun t ht => pow_ne_zero 2 (hm t ht)

include hp hm in
/-- The logarithmic derivative of the quotient of the two push-offs is the difference of the
logarithmic derivatives of the push-offs. -/
theorem pushoff_div_deriv_div {t : ℝ} (ht : t ∈ Icc a b) :
    ((u' t + ξ' t * e) * (u t - ξ t * e) - (u t + ξ t * e) * (u' t - ξ' t * e)) /
        (u t - ξ t * e) ^ 2 / ((u t + ξ t * e) / (u t - ξ t * e)) =
      (u' t + ξ' t * e) / (u t + ξ t * e) - (u' t - ξ' t * e) / (u t - ξ t * e) := by
  have key : ∀ A B A' B' : ℂ, A ≠ 0 → B ≠ 0 →
      (A' * B - A * B') / B ^ 2 / (A / B) = A' / A - B' / B := by
    intro A B A' B' hA hB
    field_simp
  exact key _ _ _ _ (hp t ht) (hm t ht)

include hu hξ hcu hcξ hp hm in
/-- **Pushing a strand to the two sides of a distant strand.**  Let `u` be the difference of the
positions of two strands and let one of them be pushed by `ξ e` and by `-ξ e`, where the bump `ξ`
vanishes at the two ends. If the strand pushed by `s ξ e` does not meet the other one for any
`s` between `-1` and `1`, the two push-offs have the same integral of the logarithmic
derivative of the difference of the positions. -/
theorem integral_pushoff_sub_eq_zero (hab : a ≤ b) (ha : ξ a = 0) (hb : ξ b = 0)
    (hs : ∀ t ∈ Icc a b, ∀ s : ℝ, -1 < s → s < 1 → u t ≠ s * ξ t * e) :
    ∫ t in a..b, ((u' t + ξ' t * e) / (u t + ξ t * e) - (u' t - ξ' t * e) / (u t - ξ t * e)) =
      0 := by
  have hs' : ∀ t ∈ Icc a b, (u t + ξ t * e) / (u t - ξ t * e) ∈ slitPlane := by
    intro t ht
    refine pushoff_div_mem_slitPlane (hm t ht) fun s h1 h2 => ?_
    rcases h1.eq_or_lt with rfl | h1
    · intro h
      apply hp t ht
      rw [h]
      push_cast
      ring
    · exact hs t ht s h1 h2
  have key := integral_div_eq_log_sub_log hab
    (fun t ht => hasDerivAt_pushoff_div (hu t ht) (hξ t ht) (hm t ht))
    (continuousOn_pushoff_div_deriv hu hξ hcu hcξ hm) hs'
  have e1 : ∀ t ∈ uIcc a b, ((u' t + ξ' t * e) * (u t - ξ t * e) -
      (u t + ξ t * e) * (u' t - ξ' t * e)) / (u t - ξ t * e) ^ 2 /
        ((u t + ξ t * e) / (u t - ξ t * e)) =
      (u' t + ξ' t * e) / (u t + ξ t * e) - (u' t - ξ' t * e) / (u t - ξ t * e) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact pushoff_div_deriv_div hp hm ht
  rw [intervalIntegral.integral_congr e1] at key
  rw [key, ha, hb]
  simp

include hu hξ hcu hcξ hp hm in
/-- **Pushing a strand to the two sides of a strand that it crosses.**  Let `u` be the
difference of the positions of two strands that cross at the time `t₀` and let one of them be
pushed by `ξ e` and by `-ξ e`, where the bump `ξ` vanishes at the two ends and is positive at
`t₀`. If the strand pushed by `s ξ e` meets the other one only for `s = 0` at `t₀`, the
integrals of the logarithmic derivatives of the differences of the positions of the two
push-offs differ by `2πi` times the sign of the imaginary part of `u' t₀ / e`. -/
theorem integral_pushoff_sub_eq {t₀ : ℝ} (hat : a < t₀) (htb : t₀ < b) (ha : ξ a = 0)
    (hb : ξ b = 0) (h0 : u t₀ = 0) (hξ0 : 0 < ξ t₀)
    (hs : ∀ t ∈ Icc a b, t ≠ t₀ → ∀ s : ℝ, -1 < s → s < 1 → u t ≠ s * ξ t * e) :
    (0 < (u' t₀ / e).im →
      ∫ t in a..b, ((u' t + ξ' t * e) / (u t + ξ t * e) - (u' t - ξ' t * e) / (u t - ξ t * e)) =
        2 * Real.pi * I) ∧
    ((u' t₀ / e).im < 0 →
      ∫ t in a..b, ((u' t + ξ' t * e) / (u t + ξ t * e) - (u' t - ξ' t * e) / (u t - ξ t * e)) =
        -(2 * Real.pi * I)) := by
  have hab : a ≤ b := hat.le.trans htb.le
  have ht₀ : t₀ ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hs' : ∀ t ∈ Icc a b, t ≠ t₀ → (u t + ξ t * e) / (u t - ξ t * e) ∈ slitPlane := by
    intro t ht hne
    refine pushoff_div_mem_slitPlane (hm t ht) fun s h1 h2 => ?_
    rcases h1.eq_or_lt with rfl | h1
    · intro h
      apply hp t ht
      rw [h]
      push_cast
      ring
    · exact hs t ht hne s h1 h2
  have hne0 : ∀ t ∈ Icc a b, (u t + ξ t * e) / (u t - ξ t * e) ≠ 0 :=
    fun t ht => div_ne_zero (hp t ht) (hm t ht)
  have hξe : (ξ t₀ : ℂ) * e ≠ 0 := by
    have := hm t₀ ht₀
    rw [h0, zero_sub] at this
    exact neg_ne_zero.1 this
  have hξ0' : (ξ t₀ : ℂ) ≠ 0 := left_ne_zero_of_mul hξe
  have he : e ≠ 0 := right_ne_zero_of_mul hξe
  have hval : (u t₀ + ξ t₀ * e) / (u t₀ - ξ t₀ * e) = -1 := by
    rw [h0, zero_add, zero_sub, div_neg, div_self hξe]
  have hder : ((u' t₀ + ξ' t₀ * e) * (u t₀ - ξ t₀ * e) -
      (u t₀ + ξ t₀ * e) * (u' t₀ - ξ' t₀ * e)) / (u t₀ - ξ t₀ * e) ^ 2 =
      ((-2 / ξ t₀ : ℝ) : ℂ) * (u' t₀ / e) := by
    rw [h0]
    push_cast
    field_simp
    ring
  have hends : log ((u b + ξ b * e) / (u b - ξ b * e)) -
      log ((u a + ξ a * e) / (u a - ξ a * e)) = 0 := by
    have hua : u a ≠ 0 := by
      have := hp a (left_mem_Icc.2 hab)
      rwa [ha, ofReal_zero, zero_mul, add_zero] at this
    have hub : u b ≠ 0 := by
      have := hp b (right_mem_Icc.2 hab)
      rwa [hb, ofReal_zero, zero_mul, add_zero] at this
    rw [ha, hb]
    simp [hua, hub]
  have e1 : ∀ t ∈ uIcc a b, ((u' t + ξ' t * e) * (u t - ξ t * e) -
      (u t + ξ t * e) * (u' t - ξ' t * e)) / (u t - ξ t * e) ^ 2 /
        ((u t + ξ t * e) / (u t - ξ t * e)) =
      (u' t + ξ' t * e) / (u t + ξ t * e) - (u' t - ξ' t * e) / (u t - ξ t * e) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact pushoff_div_deriv_div hp hm ht
  have hre : ((u t₀ + ξ t₀ * e) / (u t₀ - ξ t₀ * e)).re < 0 := by
    rw [hval]
    norm_num
  have him : ((u t₀ + ξ t₀ * e) / (u t₀ - ξ t₀ * e)).im = 0 := by
    rw [hval]
    norm_num
  have hfac : -2 / ξ t₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hξ0
  constructor
  · intro hpos
    have key := integral_div_eq_log_sub_log_add hat htb
      (fun t ht => hasDerivAt_pushoff_div (hu t ht) (hξ t ht) (hm t ht))
      (continuousOn_pushoff_div_deriv hu hξ hcu hcξ hm) hne0 hs' hre him (by
        rw [hder, im_ofReal_mul]
        exact mul_neg_of_neg_of_pos hfac hpos)
    rw [intervalIntegral.integral_congr e1] at key
    rw [key, hends, zero_add]
  · intro hneg
    have key := integral_div_eq_log_sub_log_sub hat htb
      (fun t ht => hasDerivAt_pushoff_div (hu t ht) (hξ t ht) (hm t ht))
      (continuousOn_pushoff_div_deriv hu hξ hcu hcξ hm) hne0 hs' hre him (by
        rw [hder, im_ofReal_mul]
        exact mul_pos_of_neg_of_neg hfac hneg)
    rw [intervalIntegral.integral_congr e1] at key
    rw [key, hends, zero_sub]

end Pushoff

end Complex

noncomputable section

namespace Analysis

open Complex

/-- The difference of the logarithmic derivatives of `u + ζ` and `u - ζ` has integral zero over
an interval at whose ends the real function `ζ` vanishes, if `u` does not vanish and is not real
where `ζ` does not vanish. -/
theorem integral_logDeriv_add_sub_eq_zero {u : ℝ → ℂ} {ζ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U) (hu : ContDiffOn ℝ 1 u U)
    (hζ : ContDiffOn ℝ 1 ζ U) (ha : ζ a = 0) (hb : ζ b = 0)
    (hne : ∀ t ∈ Icc a b, u t ≠ 0) (him : ∀ t ∈ Icc a b, ζ t ≠ 0 → (u t).im ≠ 0) :
    ∫ t in a..b, ((deriv u t + deriv ζ t) / (u t + ζ t) -
      (deriv u t - deriv ζ t) / (u t - ζ t)) = 0 := by
  have hs : ∀ t ∈ Icc a b, ∀ s : ℝ, u t ≠ s * ζ t * 1 := by
    intro t ht s h
    by_cases hz : ζ t = 0
    · exact hne t ht (by rw [h, hz]; simp)
    · exact him t ht hz (by rw [h]; simp)
  have key := integral_pushoff_sub_eq_zero (u := u) (u' := deriv u) (ξ := ζ) (ξ' := deriv ζ)
    (e := 1)
    (fun t ht => ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hUab ht))).hasDerivAt)
    (fun t ht => ((hζ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hUab ht))).hasDerivAt)
    ((hu.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
    ((hζ.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
    (fun t ht h => hs t ht (-1) (by rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring))
    (fun t ht h => hs t ht 1 (by rw [sub_eq_zero.1 h]; push_cast; ring))
    hab ha hb fun t ht s _ _ => hs t ht s
  simpa only [mul_one] using key

/-- The difference of the logarithmic derivatives of `u + ζ` and `u - ζ` has integral `2πi`
over an interval at whose ends the nonnegative real function `ζ` vanishes, if `u` has one zero
`t₀` inside the interval, where `ζ` is positive and the imaginary part of `u` increases, and
elsewhere `u` does not vanish and is not real where `ζ` does not vanish. -/
theorem integral_logDeriv_add_sub_eq_two_pi_I {u : ℝ → ℂ} {ζ : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hζ : ContDiffOn ℝ 1 ζ U) (hζ0 : ∀ t ∈ Icc a b, 0 ≤ ζ t)
    (ha : ζ a = 0) (hb : ζ b = 0) (h0 : u t₀ = 0) (hpos : 0 < ζ t₀)
    (hd : 0 < (deriv u t₀).im) (hne : ∀ t ∈ Icc a b, t ≠ t₀ → u t ≠ 0)
    (him : ∀ t ∈ Icc a b, t ≠ t₀ → ζ t ≠ 0 → (u t).im ≠ 0) :
    ∫ t in a..b, ((deriv u t + deriv ζ t) / (u t + ζ t) -
      (deriv u t - deriv ζ t) / (u t - ζ t)) = 2 * Real.pi * Complex.I := by
  have _ := hζ0
  have hs : ∀ t ∈ Icc a b, t ≠ t₀ → ∀ s : ℝ, u t ≠ s * ζ t * 1 := by
    intro t ht hne' s h
    by_cases hz : ζ t = 0
    · exact hne t ht hne' (by rw [h, hz]; simp)
    · exact him t ht hne' hz (by rw [h]; simp)
  have hs0 : ∀ s : ℝ, s ≠ 0 → u t₀ ≠ s * ζ t₀ * 1 := by
    intro s hs0 h
    rw [h0, mul_one] at h
    have h' : s * ζ t₀ = 0 := by exact_mod_cast h.symm
    exact (mul_ne_zero hs0 hpos.ne') h'
  have key := (integral_pushoff_sub_eq (u := u) (u' := deriv u) (ξ := ζ) (ξ' := deriv ζ)
    (e := 1)
    (fun t ht => ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hUab ht))).hasDerivAt)
    (fun t ht => ((hζ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hUab ht))).hasDerivAt)
    ((hu.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
    ((hζ.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
    (fun t ht h => by
      have h' : u t = ((-1 : ℝ) : ℂ) * ζ t * 1 := by
        rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring
      by_cases htt : t = t₀
      · exact hs0 (-1) (by norm_num) (htt ▸ h')
      · exact hs t ht htt (-1) h')
    (fun t ht h => by
      have h' : u t = ((1 : ℝ) : ℂ) * ζ t * 1 := by
        rw [sub_eq_zero.1 h]; push_cast; ring
      by_cases htt : t = t₀
      · exact hs0 1 one_ne_zero (htt ▸ h')
      · exact hs t ht htt 1 h')
    ht₀.1 ht₀.2 ha hb h0 hpos fun t ht hne' s _ _ => hs t ht hne' s).1
      (by rwa [div_one])
  simpa only [mul_one] using key

/-- The same integral is `-2πi` if the imaginary part of `u` decreases at its zero. -/
theorem integral_logDeriv_add_sub_eq_neg_two_pi_I {u : ℝ → ℂ} {ζ : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hζ : ContDiffOn ℝ 1 ζ U) (hζ0 : ∀ t ∈ Icc a b, 0 ≤ ζ t)
    (ha : ζ a = 0) (hb : ζ b = 0) (h0 : u t₀ = 0) (hpos : 0 < ζ t₀)
    (hd : (deriv u t₀).im < 0) (hne : ∀ t ∈ Icc a b, t ≠ t₀ → u t ≠ 0)
    (him : ∀ t ∈ Icc a b, t ≠ t₀ → ζ t ≠ 0 → (u t).im ≠ 0) :
    ∫ t in a..b, ((deriv u t + deriv ζ t) / (u t + ζ t) -
      (deriv u t - deriv ζ t) / (u t - ζ t)) = -(2 * Real.pi * Complex.I) := by
  have _ := hζ0
  have hs : ∀ t ∈ Icc a b, t ≠ t₀ → ∀ s : ℝ, u t ≠ s * ζ t * 1 := by
    intro t ht hne' s h
    by_cases hz : ζ t = 0
    · exact hne t ht hne' (by rw [h, hz]; simp)
    · exact him t ht hne' hz (by rw [h]; simp)
  have hs0 : ∀ s : ℝ, s ≠ 0 → u t₀ ≠ s * ζ t₀ * 1 := by
    intro s hs0 h
    rw [h0, mul_one] at h
    have h' : s * ζ t₀ = 0 := by exact_mod_cast h.symm
    exact (mul_ne_zero hs0 hpos.ne') h'
  have key := (integral_pushoff_sub_eq (u := u) (u' := deriv u) (ξ := ζ) (ξ' := deriv ζ)
    (e := 1)
    (fun t ht => ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hUab ht))).hasDerivAt)
    (fun t ht => ((hζ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hUab ht))).hasDerivAt)
    ((hu.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
    ((hζ.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
    (fun t ht h => by
      have h' : u t = ((-1 : ℝ) : ℂ) * ζ t * 1 := by
        rw [eq_neg_of_add_eq_zero_left h]; push_cast; ring
      by_cases htt : t = t₀
      · exact hs0 (-1) (by norm_num) (htt ▸ h')
      · exact hs t ht htt (-1) h')
    (fun t ht h => by
      have h' : u t = ((1 : ℝ) : ℂ) * ζ t * 1 := by
        rw [sub_eq_zero.1 h]; push_cast; ring
      by_cases htt : t = t₀
      · exact hs0 1 one_ne_zero (htt ▸ h')
      · exact hs t ht htt 1 h')
    ht₀.1 ht₀.2 ha hb h0 hpos fun t ht hne' s _ _ => hs t ht hne' s).2
      (by rwa [div_one])
  simpa only [mul_one] using key

/-- The integrand of the three statements above is continuous on the interval, if `u + ζ` and
`u - ζ` do not vanish there. -/
theorem continuousOn_logDeriv_add_sub {u : ℝ → ℂ} {ζ : ℝ → ℝ} {a b : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U) (hu : ContDiffOn ℝ 1 u U)
    (hζ : ContDiffOn ℝ 1 ζ U) (h1 : ∀ t ∈ Icc a b, u t + ζ t ≠ 0)
    (h2 : ∀ t ∈ Icc a b, u t - ζ t ≠ 0) :
    ContinuousOn (fun t => (deriv u t + deriv ζ t) / (u t + ζ t) -
      (deriv u t - deriv ζ t) / (u t - ζ t)) (Icc a b) := by
  have c1 : ContinuousOn u (Icc a b) := hu.continuousOn.mono hUab
  have c2 : ContinuousOn (fun t => (ζ t : ℂ)) (Icc a b) :=
    continuous_ofReal.comp_continuousOn (hζ.continuousOn.mono hUab)
  have c3 : ContinuousOn (deriv u) (Icc a b) :=
    (hu.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab
  have c4 : ContinuousOn (fun t => ((deriv ζ t : ℝ) : ℂ)) (Icc a b) :=
    continuous_ofReal.comp_continuousOn ((hζ.continuousOn_deriv_of_isOpen hU le_rfl).mono hUab)
  exact ((c3.add c4).div (c1.add c2) h1).sub ((c3.sub c4).div (c1.sub c2) h2)

end Analysis

end
