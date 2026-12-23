import Canon.Lemmas.ExtendedBloch.Sheets
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The sheet on the cut

On the cut `(1, ∞)` the integral `Li₂` and the principal logarithm of `1 - z` are their limits
from the lower half-plane. Hence the formula of the sheet gives the continuous value modulo `4π²`
at every point of the curve `exp a + exp b = 1`, also over the cut.

## Main results

* `RogersSheets.tendsto_dilog_below`
* `RogersSheets.value_eq_mk_sheet`
-/

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace RogersSheets

/-- The logarithm of `1 - s (x - ε i)` is bounded by that at `ε = 0`, up to a constant. -/
theorem norm_log_one_sub_le {x s ε : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) (hεx : ε ≤ x) (hs : 0 < s)
    (hs1 : s ≤ 1) (hsx : 1 - s * x ≠ 0) :
    ‖log (1 - (s : ℂ) * (x - ε * I))‖ ≤ |Real.log (1 - s * x)| + (Real.log (1 + 2 * x) + π) := by
  set u : ℂ := 1 - (s : ℂ) * (x - ε * I) with hu
  have hre : u.re = 1 - s * x := by simp [hu]
  have hlow : |1 - s * x| ≤ ‖u‖ := hre ▸ abs_re_le_norm u
  have hupp : ‖u‖ ≤ 1 + 2 * x := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have h2 : ‖(x : ℂ) - ε * I‖ ≤ 2 * x := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hx,
        abs_of_nonneg hε]
      linarith
    have : s * ‖(x : ℂ) - ε * I‖ ≤ 1 * (2 * x) :=
      mul_le_mul hs1 h2 (norm_nonneg _) zero_le_one
    linarith
  have hC : 0 ≤ Real.log (1 + 2 * x) := Real.log_nonneg (by linarith)
  have habs : |Real.log ‖u‖| ≤ |Real.log (1 - s * x)| + Real.log (1 + 2 * x) := by
    rw [abs_le]
    have hpos : 0 < |1 - s * x| := abs_pos.2 hsx
    refine ⟨?_, ?_⟩
    · have h := Real.log_le_log hpos hlow
      rw [Real.log_abs] at h
      linarith [neg_abs_le (Real.log (1 - s * x))]
    · have h := Real.log_le_log (hpos.trans_le hlow) hupp
      linarith [abs_nonneg (Real.log (1 - s * x))]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  linarith [abs_arg_le_pi u]

/-- On the cut the dilogarithm is its limit from the lower half-plane. -/
theorem tendsto_dilog_below {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε : ℝ => dilog ((x : ℂ) - ε * I)) (𝓝[>] 0) (𝓝 (dilog (x : ℂ))) := by
  have hx0 : 0 < x := by linarith
  set K := Real.log (1 + 2 * x) + π
  have hK : 0 ≤ K := add_nonneg (Real.log_nonneg (by linarith)) Real.pi_pos.le
  have hint : IntervalIntegrable (fun s : ℝ => |Real.log (1 - s * x)|) volume 0 1 := by
    have h := ((intervalIntegral.intervalIntegrable_log' (a := (1 : ℝ)) (b := 1 - x)).comp_sub_left
      1).comp_mul_right (c := x)
    simp only [sub_self, zero_div, sub_sub_cancel, div_self hx0.ne'] at h
    exact h.abs
  have hbound : IntervalIntegrable (fun s : ℝ => 3 * x + 4 * x * (|Real.log (1 - s * x)| + K))
      volume 0 1 :=
    intervalIntegrable_const.add ((hint.add intervalIntegrable_const).const_mul (4 * x))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) x := Ioo_mem_nhdsGT hx0
  have hne : ∀ᵐ s : ℝ, s ≠ x⁻¹ := compl_mem_ae_iff.2 (measure_singleton x⁻¹)
  have hmain : Tendsto
      (fun ε : ℝ => ∫ s in (0 : ℝ)..1, log (1 - (s : ℂ) * (x - ε * I)) / s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..1, log (1 - (s : ℂ) * x) / s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun ε => ((measurable_log.comp (by fun_prop)).div
        (by fun_prop)).aestronglyMeasurable) ?_ hbound ?_
    · filter_upwards [hev] with ε hε
      filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le zero_le_one] at hs
      have hsx : 1 - s * x ≠ 0 := fun h => hs1 (eq_inv_of_mul_eq_one_left (by linarith))
      have hnz : ‖(x : ℂ) - ε * I‖ ≤ 2 * x := by
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hx0,
          abs_of_pos hε.1]
        linarith [hε.2]
      rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hs.1, div_le_iff₀ hs.1]
      have hA := abs_nonneg (Real.log (1 - s * x))
      by_cases hsmall : s ≤ 1 / (4 * x)
      · have hs4 : s * (4 * x) ≤ 1 := (le_div_iff₀ (by positivity)).1 hsmall
        have hv : ‖-((s : ℂ) * (x - ε * I))‖ ≤ s * (2 * x) := by
          rw [norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
          exact mul_le_mul_of_nonneg_left hnz hs.1.le
        have h := norm_log_one_add_half_le_self (z := -((s : ℂ) * (x - ε * I))) (by linarith)
        rw [← sub_eq_add_neg] at h
        nlinarith [mul_nonneg hs.1.le hx0.le,
          mul_nonneg (mul_nonneg hs.1.le hx0.le) (add_nonneg hA hK)]
      · have hs4 : 1 < s * (4 * x) := (div_lt_iff₀ (by positivity)).1 (not_le.1 hsmall)
        have h := norm_log_one_sub_le hx0 hε.1.le hε.2.le hs.1 hs.2 hsx
        nlinarith [mul_le_mul_of_nonneg_right hs4.le (add_nonneg hA hK),
          mul_nonneg hs.1.le hx0.le]
    · filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le zero_le_one] at hs
      have hsx : 1 - s * x ≠ 0 := fun h => hs1 (eq_inv_of_mul_eq_one_left (by linarith))
      refine Tendsto.div_const ?_ _
      have hto : Tendsto (fun ε : ℝ => 1 - (s : ℂ) * (x - ε * I)) (𝓝[>] 0)
          (𝓝[{w : ℂ | 0 ≤ w.im}] (1 - (s : ℂ) * x)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous fun ε : ℝ => 1 - (s : ℂ) * (x - ε * I) := by fun_prop
          simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        · filter_upwards [hev] with ε hε
          simpa using mul_nonneg hs.1.le hε.1.le
      rcases lt_or_gt_of_ne hsx with h | h
      · exact (continuousWithinAt_log_of_re_neg_of_im_zero (z := 1 - (s : ℂ) * x)
          (by simpa using h) (by simp)).tendsto.comp hto
      · exact ((continuousAt_clog (x := 1 - (s : ℂ) * x)
          (mem_slitPlane_iff.2 (Or.inl (by simpa using h)))).tendsto.mono_left
            nhdsWithin_le_nhds).comp hto
  exact hmain.neg

/-- At every point of the curve the value is the class of the sheet, also over the cut. -/
theorem value_eq_mk_sheet {w : ℂ × ℂ} (hw : w ∈ curve) : value w = (sheet w : ℂ ⧸ periods) := by
  by_cases hb : 1 - exp w.1 ∈ slitPlane
  · exact value_eq_sheet hb
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hb
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_eq_zero] at hb
  set z := exp w.1 with hz
  have hz1 : 1 - z ≠ 0 := exp_snd_eq hw ▸ exp_ne_zero _
  have hz0 : z ≠ 0 := exp_ne_zero _
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hb.2])
  have hx : 1 < z.re := lt_of_le_of_ne (by linarith [hb.1]) fun h =>
    hz1 (by rw [hzr, ← h]; simp)
  let γ : ℝ → ℂ × ℂ := fun ε =>
    (w.1 + log ((z - ε * I) / z), w.2 + log ((1 - z + ε * I) / (1 - z)))
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 w) := by
    have hc : ContinuousAt γ 0 := by
      refine (continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)).prodMk
        (continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_))
      · simp [div_self hz0]
      · simp [div_self hz1]
    simpa [γ, div_self hz0, div_self hz1] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, exp (γ ε).1 = (z.re : ℂ) - ε * I ∧
      exp (γ ε).2 = 1 - exp (γ ε).1 ∧ 1 - exp (γ ε).1 ∈ slitPlane := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h0 : z - ε * I ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        zero_re] at this
      linarith
    have h1 : 1 - z + ε * I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp only [add_im, sub_im, one_im, hb.2, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
        I_re, mul_zero, add_zero, zero_im, sub_zero, zero_add] at this
      linarith
    have e1 : exp (γ ε).1 = z - ε * I := by
      simp only [γ, exp_add]
      rw [exp_log (div_ne_zero h0 hz0), ← hz, mul_div_cancel₀ _ hz0]
    refine ⟨by rw [e1, ← hzr], ?_, ?_⟩
    · simp only [γ, exp_add] at e1 ⊢
      rw [e1, exp_log (div_ne_zero h1 hz1), exp_snd_eq hw, ← hz, mul_div_cancel₀ _ hz1]
      ring
    · rw [e1, mem_slitPlane_iff]
      exact Or.inr (by simp [hb.2, hε.ne'])
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, γ ε ∈ curve :=
    hev.mono fun ε hε => show exp (γ ε).1 + exp (γ ε).2 = 1 by rw [hε.2.1]; ring
  have h1 : Tendsto (fun ε => value (γ ε)) (𝓝[>] 0) (𝓝 (value w)) :=
    (continuousOn_value w hw).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ hmem)
  have hfst := (continuous_fst.tendsto w).comp hγ
  have hlog : Tendsto (fun ε => log (1 - exp (γ ε).1)) (𝓝[>] 0) (𝓝 (log (1 - z))) := by
    have hto : Tendsto (fun ε => 1 - exp (γ ε).1) (𝓝[>] 0) (𝓝[{u : ℂ | 0 ≤ u.im}] (1 - z)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_exp.tendsto _).comp hfst).const_sub 1) ?_
      filter_upwards [hev, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
      rw [hε.1]
      simpa using hε0.le
    exact (continuousWithinAt_log_of_re_neg_of_im_zero (z := 1 - z) (by simpa using hx)
      (by simp [hb.2])).tendsto.comp hto
  have hdil : Tendsto (fun ε => dilog (exp (γ ε).1)) (𝓝[>] 0) (𝓝 (dilog z)) := by
    rw [hzr]
    exact (tendsto_dilog_below hx).congr' (hev.mono fun ε hε => by simp only [hε.1])
  have h2 : Tendsto (fun ε => sheet (γ ε)) (𝓝[>] 0) (𝓝 (sheet w)) :=
    ((hdil.add (hfst.mul hlog)).sub
      ((hfst.mul ((continuous_snd.tendsto w).comp hγ)).div_const 2)).sub_const _
  have := t2Space_quotient
  exact tendsto_nhds_unique (h1.congr' (hev.mono fun ε hε => value_eq_sheet hε.2.2))
    ((continuous_quotient_mk'.tendsto _).comp h2)

end RogersSheets

end
