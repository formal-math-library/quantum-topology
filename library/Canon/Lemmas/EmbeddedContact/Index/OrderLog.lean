/-
Logarithms of functions with an order at a point, and model functions.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder

/-!
# Logarithms round a point

A function of order `m` at a point is there the power `(z - a) ^ m` times the exponential of a
continuous function.

## Main definitions

* `BorderedFloer.Strips.Adjunction.windingModel N`: a function with `N` simple zeros in the unit
  disc and the order `-N` at its centre.

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder.exists_exp`: the logarithm near the point.
* `BorderedFloer.Strips.Adjunction.exists_hasOrder_exp`: the logarithm on a punctured disc.
-/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {G : ℂ → ℂ} {a : ℂ} {m : ℤ}

/-- The powers of the difference to the point have their exponents as orders. -/
theorem hasOrder_sub_zpow (a : ℂ) (m : ℤ) : HasOrder (fun z => (z - a) ^ m) a m :=
  ⟨0, fun w => m * w, by fun_prop, fun w _ => ⟨by simp [← exp_int_mul], by ring⟩⟩

/-- The conjugate function has the opposite order. -/
theorem HasOrder.conj (h : HasOrder G a m) : HasOrder (fun z => conj (G z)) a (-m) := by
  obtain ⟨R, L, hL, he⟩ := h
  refine ⟨R, fun w => conj (L w), continuous_conj.comp_continuousOn hL, fun w hw => ⟨?_, ?_⟩⟩
  · exact (congrArg conj (he w hw).1).trans (exp_conj (L w)).symm
  · simp only [(he w hw).2, map_add, map_mul, conj_I, map_intCast, map_ofNat, conj_ofReal]
    push_cast
    ring

/-- A periodic function of the logarithm is a continuous function of the point. -/
theorem continuousAt_comp_log {H : ℂ → ℂ} (hH : Function.Periodic H (2 * π * I)) {z₀ : ℂ}
    (hz₀ : z₀ ≠ a) (hc : ContinuousAt H (log (z₀ - a))) :
    ContinuousAt (fun z => H (log (z - a))) z₀ := by
  have hz : z₀ - a ≠ 0 := sub_ne_zero.2 hz₀
  have h1 : ContinuousAt (fun z => log ((z - a) / (z₀ - a)) + log (z₀ - a)) z₀ := by
    refine (ContinuousAt.clog (by fun_prop) ?_).add continuousAt_const
    rw [div_self hz]
    exact one_mem_slitPlane
  refine (hc.comp_of_eq h1 (by simp [div_self hz])).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz₀] with z hza
  have h2 : exp (log ((z - a) / (z₀ - a)) + log (z₀ - a)) = exp (log (z - a)) := by
    rw [exp_add, exp_log (div_ne_zero (sub_ne_zero.2 hza) hz), exp_log hz,
      exp_log (sub_ne_zero.2 hza), div_mul_cancel₀ _ hz]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
  rw [Function.comp_apply, hn]
  exact hH.int_mul n _

/-- The power in a product with an exponential. -/
theorem exp_log_eq {z : ℂ} (hz : z ≠ a) (L : ℂ) :
    exp L = (z - a) ^ m * exp (L - m * log (z - a)) := by
  have h1 : (z - a) ^ m = exp (m * log (z - a)) := by
    rw [exp_int_mul, exp_log (sub_ne_zero.2 hz)]
  rw [h1, ← exp_add, add_sub_cancel]

/-- **Logarithms round a point.** -/
theorem HasOrder.exists_exp (h : HasOrder G a m) : ∃ g : ℂ → ℂ, ContinuousOn g {a}ᶜ ∧
    ∀ᶠ z in 𝓝[≠] a, G z = (z - a) ^ m * exp (g z) := by
  obtain ⟨R, L, hL, he⟩ := h
  -- the logarithm, continued to the right
  let τ (w : ℂ) : ℂ := (min w.re (R - 1) : ℝ) + w.im * I
  have hτR (w : ℂ) : (τ w).re < R := by
    have h1 := min_le_right w.re (R - 1)
    simp only [τ, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    linarith
  let H (w : ℂ) : ℂ := L (τ w) - m * w
  have hH : Continuous H :=
    (hL.comp_continuous (by fun_prop) hτR).sub (continuous_const.mul continuous_id)
  have hper : Function.Periodic H (2 * π * I) := fun w => by
    have h1 : τ (w + 2 * π * I) = τ w + 2 * π * I := by
      simp only [τ, add_re, add_im, show (2 * π * I : ℂ).re = 0 by simp,
        show (2 * π * I : ℂ).im = 2 * π by simp]
      push_cast
      rw [add_zero]
      ring
    simp only [H, h1, (he _ (hτR w)).2]
    ring
  refine ⟨fun z => H (log (z - a)), fun z hz =>
    (continuousAt_comp_log hper hz hH.continuousAt).continuousWithinAt, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds a (Real.exp_pos (R - 1))),
    self_mem_nhdsWithin] with z hz hza
  have hd : z - a ≠ 0 := sub_ne_zero.2 hza
  have h1 : (log (z - a)).re < R - 1 := by
    rwa [log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hd), ← dist_eq_norm]
  have h2 : τ (log (z - a)) = log (z - a) := by
    simp only [τ, min_eq_left h1.le, re_add_im]
  have h3 := (he _ (h1.trans (sub_one_lt R))).1
  rw [exp_log hd, add_sub_cancel] at h3
  rw [h3, exp_log_eq (m := m) hza]
  simp only [H, h2]

/-- **Logarithms on a punctured disc** of a continuous function without zeros. -/
theorem exists_hasOrder_exp {R : ℝ} (hR : 0 < R)
    (hG : ContinuousOn G {z | z ≠ a ∧ ‖z - a‖ < R}) (h0 : ∀ z, z ≠ a → ‖z - a‖ < R → G z ≠ 0) :
    ∃ (m : ℤ) (g : ℂ → ℂ), HasOrder G a m ∧ ContinuousOn g {z | z ≠ a ∧ ‖z - a‖ < R} ∧
      ∀ z, z ≠ a → ‖z - a‖ < R → G z = (z - a) ^ m * exp (g z) := by
  let S : Set ℂ := {w | w.re < Real.log R}
  have hS : IsOpen S := isOpen_lt continuous_re continuous_const
  have hmem {w : ℂ} (hw : w ∈ S) : a + exp w ≠ a ∧ ‖a + exp w - a‖ < R := by
    rw [add_sub_cancel_left, norm_exp, ← Real.lt_log_iff_exp_lt hR]
    exact ⟨by simp, hw⟩
  have hsimple : IsSimplyConnected S := by
    have := (convex_halfSpace_re_lt (Real.log R)).contractibleSpace
      ⟨((Real.log R - 1 : ℝ) : ℂ), by simp⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp hsimple hS
    (hG.comp (f := fun w => a + exp w) (by fun_prop) fun w hw => hmem hw)
    (by rintro ⟨w, hw, h⟩; exact h0 _ (hmem hw).1 (hmem hw).2 h)
  have hper {w : ℂ} (hw : w ∈ S) : w + 2 * π * I ∈ S := by simpa [S] using hw
  obtain ⟨m, hm⟩ := eq_add_of_exp_eq (L := fun w => L (w + 2 * π * I))
    (hL.comp (by fun_prop) fun w hw => hper hw) hL fun w hw => by
      have e1 : exp (L (w + 2 * π * I)) = G (a + exp (w + 2 * π * I)) := he (hper hw)
      have e2 : exp (L w) = G (a + exp w) := he hw
      rw [e1, e2, exp_add, exp_two_pi_mul_I, mul_one]
  let H : ℂ → ℂ := S.indicator fun w => L w - m * w
  have hH : Function.Periodic H (2 * π * I) := fun w => by
    by_cases hw : w ∈ S
    · simp only [H, indicator_of_mem hw, indicator_of_mem (hper hw), hm w hw]
      ring
    · have h1 : w + 2 * π * I ∉ S := by simpa [S] using hw
      simp only [H, indicator_of_notMem hw, indicator_of_notMem h1]
  have hlog {z : ℂ} (hz : z ≠ a) (hzR : ‖z - a‖ < R) : log (z - a) ∈ S := by
    show (log (z - a)).re < Real.log R
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hz)) hzR
  refine ⟨m, fun z => H (log (z - a)), ⟨Real.log R, L, hL, fun w hw => ⟨(he hw).symm, hm w hw⟩⟩,
    fun z hz => (continuousAt_comp_log hH hz.1 ?_).continuousWithinAt, fun z hz hzR => ?_⟩
  · have h1 : ContinuousOn H S := (hL.sub (continuousOn_const.mul continuousOn_id)).congr
      fun w hw => indicator_of_mem hw _
    exact h1.continuousAt (hS.mem_nhds (hlog hz.1 hz.2))
  · have h1 : exp (L (log (z - a))) = G (a + exp (log (z - a))) := he (hlog hz hzR)
    rw [exp_log (sub_ne_zero.2 hz), add_sub_cancel] at h1
    rw [← h1, exp_log_eq (m := m) hz]
    simp only [H, indicator_of_mem (hlog hz hzR)]

/-- A function with `N` simple zeros in the unit disc, of order `-N` at the centre, which outside
the disc is close to two. -/
def windingModel (N : ℕ) (z : ℂ) : ℂ :=
  (2 - z⁻¹ ^ N) / (max 1 (‖z⁻¹ ^ N‖ / 3) : ℝ)

section windingModel

variable (N : ℕ) {z : ℂ}

theorem continuousAt_windingModel (hz : z ≠ 0) : ContinuousAt (windingModel N) z := by
  have h1 : ContinuousAt (fun z : ℂ => z⁻¹ ^ N) z := (continuousAt_inv₀ hz).pow N
  refine (continuousAt_const.sub h1).div (continuous_ofReal.continuousAt.comp
    (continuousAt_const.max (h1.norm.div_const 3))) ?_
  exact ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem norm_windingModel_le (z : ℂ) : ‖windingModel N z‖ ≤ 5 := by
  have h0 : 0 < max 1 (‖z⁻¹ ^ N‖ / 3) := zero_lt_one.trans_le (le_max_left _ _)
  rw [windingModel, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos h0, div_le_iff₀ h0]
  have h1 := norm_sub_le (2 : ℂ) (z⁻¹ ^ N)
  rw [Complex.norm_ofNat] at h1
  linarith [le_max_left 1 (‖z⁻¹ ^ N‖ / 3), le_max_right 1 (‖z⁻¹ ^ N‖ / 3)]

theorem windingModel_eq_zero_iff : windingModel N z = 0 ↔ z⁻¹ ^ N = 2 := by
  have h0 : ((max 1 (‖z⁻¹ ^ N‖ / 3) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne'
  rw [windingModel, div_eq_zero_iff, or_iff_left h0, sub_eq_zero, eq_comm]

theorem one_le_re_windingModel (hz : 1 ≤ ‖z‖) : 1 ≤ (windingModel N z).re := by
  have h1 : ‖z⁻¹ ^ N‖ ≤ 1 := by
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz)
  rw [windingModel, max_eq_left (by linarith), ofReal_one, div_one, sub_re]
  have h2 := (re_le_norm (z⁻¹ ^ N)).trans h1
  have h3 : (2 : ℂ).re = 2 := rfl
  linarith

theorem windingModel_zero (z : ℂ) : windingModel 0 z = 1 := by
  norm_num [windingModel]

theorem three_le_norm_inv_pow {N : ℕ} (hN : N ≠ 0) (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1 / 3) :
    3 ≤ ‖z⁻¹ ^ N‖ := by
  have h1 : 3 ≤ ‖z‖⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (norm_pos_iff.2 hz)]
    linarith
  rw [norm_pow, norm_inv]
  exact h1.trans (le_self_pow₀ (by linarith) hN)

theorem one_le_norm_windingModel (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1 / 3) : 1 ≤ ‖windingModel N z‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [windingModel_zero]
  · have h1 := three_le_norm_inv_pow hN hz hz'
    rw [windingModel, max_eq_right (by linarith), norm_div, norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), one_le_div (by linarith), norm_sub_rev]
    have h2 := norm_sub_norm_le (z⁻¹ ^ N) (2 : ℂ)
    rw [Complex.norm_ofNat] at h2
    linarith

theorem hasOrder_windingModel : HasOrder (windingModel N) 0 (-N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact (hasOrder_const one_ne_zero 0).congr (.of_forall fun z => windingModel_zero z)
  · refine ((hasOrder_sub_zpow 0 (-N)).const_mul (neg_ne_zero.2 one_ne_zero)).of_re_div_pos
      (eventually_nhdsWithin_of_forall fun z hz => continuousAt_windingModel N hz) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ)
      (show (0 : ℝ) < 1 / 3 by norm_num))] with z hz hz'
    have h1 := three_le_norm_inv_pow hN hz (mem_closedBall_zero_iff.1 hz')
    have h2 : z⁻¹ ^ N ≠ 0 := pow_ne_zero _ (inv_ne_zero hz)
    have h3 : (z - 0) ^ (-N : ℤ) = z⁻¹ ^ N := by
      rw [sub_zero, zpow_neg, zpow_natCast, inv_pow]
    have h4 : windingModel N z / (-1 * z⁻¹ ^ N) =
        (1 - 2 * (z⁻¹ ^ N)⁻¹) / (max 1 (‖z⁻¹ ^ N‖ / 3) : ℝ) := by
      rw [windingModel, div_right_comm]
      refine congrArg (· / _) ?_
      generalize z⁻¹ ^ N = x at h2
      field_simp
      ring
    have h5 := (re_le_norm (z⁻¹ ^ N)⁻¹).trans_eq (norm_inv _)
    have h6 : ‖z⁻¹ ^ N‖⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h1
    have h7 : (1 - 2 * (z⁻¹ ^ N)⁻¹ : ℂ).re = 1 - 2 * ((z⁻¹ ^ N)⁻¹).re := by simp
    rw [h3, h4, div_ofReal_re, h7]
    exact div_pos (by linarith) (zero_lt_one.trans_le (le_max_left _ _))

/-- Near a zero the function is holomorphic with a simple zero. -/
theorem exists_hasDerivAt_windingModel {N : ℕ} (hz : windingModel N z = 0) :
    z ≠ 0 ∧ (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (windingModel N) w) ∧
      ∃ c ≠ 0, HasDerivAt (windingModel N) c z := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((windingModel_zero z).symm.trans hz)
  rw [windingModel_eq_zero_iff] at hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [inv_zero, zero_pow hN] at hz
    exact two_ne_zero hz.symm
  have h1 : windingModel N =ᶠ[𝓝 z] fun w => 2 - w⁻¹ ^ N := by
    have h2 : ContinuousAt (fun w : ℂ => ‖w⁻¹ ^ N‖) z := ((continuousAt_inv₀ hz0).pow N).norm
    filter_upwards [h2.eventually_lt continuousAt_const (show ‖z⁻¹ ^ N‖ < 3 by rw [hz]; norm_num)]
      with w hw
    rw [windingModel, max_eq_left (by linarith), ofReal_one, div_one]
  have h3 {w : ℂ} (hw : w ≠ 0) : HasDerivAt (fun w : ℂ => 2 - w⁻¹ ^ N)
      (-(N * w⁻¹ ^ (N - 1) * -(w ^ 2)⁻¹)) w := ((hasDerivAt_inv hw).pow N).const_sub 2
  refine ⟨hz0, ?_, _, ?_, (h3 hz0).congr_of_eventuallyEq h1⟩
  · filter_upwards [h1.eventuallyEq_nhds, isOpen_ne.mem_nhds hz0] with w hw hw0
    exact (h3 hw0).differentiableAt.congr_of_eventuallyEq hw
  · simp [hN, hz0]

end windingModel

end BorderedFloer.Strips.Adjunction
