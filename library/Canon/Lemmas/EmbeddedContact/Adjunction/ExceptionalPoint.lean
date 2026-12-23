/-
Solutions of Cauchy–Riemann inequalities with one exceptional point.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.RiemannSurface.Similarity.PlaneCurves

/-!
# Cauchy–Riemann inequalities with an exceptional point

Let `D` be a continuous function of the plane such that `‖∂̄ D‖ ≤ C ‖D‖` off one point, where `D`
vanishes.  If this zero is isolated, then its order is positive: the means of the real part of a
logarithm over small circles tend to `-∞`, and by Stokes' theorem their slope is the order up to a
bounded term.  So `D` takes all small values near the point.

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder.pos_of_norm_dbar_le`: orders are positive.
* `BorderedFloer.Strips.Adjunction.exists_eq_of_norm_dbar_le`: all small values are taken.
-/

open Complex Filter Set Topology MeasureTheory
open HeegaardFloer.ModelDisk (HasWinding)
open scoped ComplexConjugate Interval Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- A continuous logarithm of a differentiable function is differentiable. -/
theorem hasFDerivAt_of_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F L : E → ℂ}
    {F' : E →L[ℝ] ℂ} {w : E} (hL : ContinuousAt L w) (hF : HasFDerivAt F F' w)
    (he : ∀ᶠ x in 𝓝 w, F x = exp (L x)) : HasFDerivAt L ((F w)⁻¹ • F') w := by
  have h0 : F w ≠ 0 := he.self_of_nhds ▸ exp_ne_zero _
  have h1 : HasFDerivAt (fun x => log (F x / F w) + L w) ((F w)⁻¹ • F') w := by
    have h2 : HasFDerivAt (fun x => F x / F w) ((F w)⁻¹ • F') w := by
      simpa [div_eq_mul_inv, mul_comm] using hF.const_mul (F w)⁻¹
    have h3 := (hasStrictDerivAt_log (x := F w / F w)
      (by rw [div_self h0]; exact one_mem_slitPlane)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    refine ((h3.comp w h2).add_const (L w)).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp [div_self h0]
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ x in 𝓝 w, ‖L x - L w‖ < π :=
    (hL.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [h2, he] with x hx hx'
  have h3 := (abs_im_le_norm _).trans_lt hx
  rw [hx', he.self_of_nhds, ← exp_sub, log_exp (abs_lt.1 h3).1 (abs_lt.1 h3).2.le, sub_add_cancel]

variable {G : ℂ → ℂ} {a : ℂ} {m : ℤ}

/-- A winding is kept by small translations. -/
theorem eventually_hasWinding_sub {g : ℂ → ℂ} (h : HasWinding g m)
    (hg : ContinuousOn g (Metric.sphere 0 1)) :
    ∀ᶠ c in 𝓝 (0 : ℂ), HasWinding (fun z => g z - c) m := by
  obtain ⟨b, hb1, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hg.norm
  have hb0 : 0 < ‖g b‖ := norm_pos_iff.2 (h.ne_zero (mem_sphere_zero_iff_norm.1 hb1))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hb0] with c hc
  refine HeegaardFloer.MultiplicityUnique.hasWinding_of_re_div_pos h hg
    (hg.sub continuousOn_const) fun z hz => ?_
  have h1 := h.ne_zero hz
  have h2 : ‖c / g z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
    exact (mem_ball_zero_iff.1 hc).trans_le (hmin (mem_sphere_zero_iff_norm.2 hz))
  rw [sub_div, div_self h1, sub_re, one_re, sub_pos]
  exact (re_le_norm _).trans_lt h2

/-- On small discs a function with an order is a function on the unit disc that winds as often. -/
theorem HasOrder.exists_hasWinding (h : HasOrder G a m) (hc : ∀ᶠ z in 𝓝 a, ContinuousAt G z)
    {N : Set ℂ} (hN : N ∈ 𝓝 a) : ∃ ε : ℝ, 0 < ε ∧ HasWinding (fun z => G (a + ε * z)) m ∧
      ContinuousOn (fun z : ℂ => G (a + ε * z)) (Metric.closedBall 0 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, a + ε * z ∈ N := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and (eventually_mem_set.2 hN))
  obtain ⟨ε, hε, hεr⟩ := (h.eventually_hasWinding.and (Ioo_mem_nhdsGT hr)).exists
  have hin {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : a + ε * z ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hεr.1.le]
    exact (mul_le_of_le_one_right hεr.1.le (mem_closedBall_zero_iff.1 hz)).trans_lt hεr.2
  exact ⟨ε, hεr.1, hε, fun z hz => ((hb _ (hin hz)).1.comp (x := z) (f := fun z : ℂ => a + ε * z)
    (by fun_prop)).continuousWithinAt, fun z hz => (hb _ (hin hz)).2⟩

/-- A function takes all small values near a zero if its order is not zero. -/
theorem HasOrder.eventually_exists_eq (h : HasOrder G a m) (hm : m ≠ 0)
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt G z) {N : Set ℂ} (hN : N ∈ 𝓝 a) :
    ∀ᶠ c in 𝓝 (0 : ℂ), ∃ z ∈ N, G z = c := by
  obtain ⟨ε, -, hε, hg, hεN⟩ := h.exists_hasWinding hc hN
  filter_upwards [eventually_hasWinding_sub hε (hg.mono Metric.sphere_subset_closedBall)] with c hc'
  by_contra! hne
  exact hm (hc'.unique (HeegaardFloer.ModelDisk.hasWinding_zero_of_forall_ne_zero
    (hg.sub continuousOn_const) fun z hz => sub_ne_zero.2 (hne _ (hεN z hz))))

open CauchyTransform (dbar)

/-- **Orders are positive** at an isolated zero of a solution of a Cauchy–Riemann inequality off the
zero. -/
theorem HasOrder.pos_of_norm_dbar_le (h : HasOrder G a m) {C : ℝ} (h0 : Tendsto G (𝓝[≠] a) (𝓝 0))
    (hG : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℝ G z ∧ ‖dbar G z‖ ≤ C * ‖G z‖) : 0 < m := by
  by_contra! hm
  obtain ⟨R, L, hL, hLe⟩ := h.exists_log hG
  have hop : IsOpen {w : ℂ | w.re < R} := isOpen_lt continuous_re continuous_const
  have hLd {w : ℂ} (hw : w.re < R) : DifferentiableAt ℝ L w ∧ ‖dbar L w‖ ≤ |C| * Real.exp w.re := by
    obtain ⟨h1, -, h2, h3⟩ := hLe w hw
    have h4 : HasFDerivAt (fun w : ℂ => a + exp w) _ w :=
      ((hasDerivAt_exp w).const_add a).hasFDerivAt.restrictScalars ℝ
    have h5 := hasFDerivAt_of_exp_eq (hL.continuousAt (hop.mem_nhds hw))
      (h2.hasFDerivAt.comp w h4) (by
        filter_upwards [hop.mem_nhds hw] with x hx using (hLe x hx).1)
    have hne : G (a + exp w) ≠ 0 := h1 ▸ exp_ne_zero _
    have h6 : dbar L w = (G (a + exp w))⁻¹ * (conj (exp w) * dbar G (a + exp w)) := by
      have h7 := CauchyTransform.dbar_polar G (a + exp w) (exp w).re (exp w).im
      have h8 (e : ℂ) : conj e = e.re - e.im * I := Complex.ext (by simp) (by simp)
      rw [h8, ← h7, re_add_im, dbar, h5.fderiv]
      simp
      ring
    refine ⟨h5.differentiableAt, ?_⟩
    rw [h6, norm_mul, norm_mul, norm_inv, RCLike.norm_conj, norm_exp, inv_mul_le_iff₀
      (norm_pos_iff.2 hne)]
    calc Real.exp w.re * ‖dbar G (a + exp w)‖ ≤ Real.exp w.re * (|C| * ‖G (a + exp w)‖) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (norm_nonneg _))) (Real.exp_nonneg _)
      _ = _ := by ring
  -- the means of the logarithm over circles
  let A (s : ℝ) : ℂ := ∫ y in (0 : ℝ)..2 * π, L (s + y * I)
  let s₀ : ℝ := R - 1
  have hA {s : ℝ} (hs : s ≤ s₀) :
      (A s₀).re - 2 * π * |C| * Real.exp s₀ ≤ (A s).re := by
    have hrect {z : ℂ} (hz : z ∈ [[s, s₀]] ×ℂ [[0, 2 * π]]) : z.re < R := by
      have h1 : z.re ∈ [[s, s₀]] := hz.1
      rw [uIcc_of_le hs] at h1
      have := h1.2
      simp only [s₀] at this
      linarith
    have hb {z : ℂ} (hz : z ∈ [[s, s₀]] ×ℂ [[0, 2 * π]]) :
        I • fderiv ℝ L z 1 - fderiv ℝ L z I = I * dbar L z := by
      rw [dbar, smul_eq_mul, mul_add, ← mul_assoc, I_mul_I]
      ring
    have hK : IsCompact ([[s, s₀]] ×ℂ [[0, 2 * π]]) := isCompact_uIcc.reProdIm isCompact_uIcc
    have h1 := integral_boundary_rect_of_differentiableOn_real L (s : ℂ) (s₀ + 2 * π * I)
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, re_ofNat, im_ofNat, I_re, I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, ofReal_zero, ofReal_mul,
      ofReal_ofNat] at h1
    replace h1 := h1 (fun z hz => (hLd (hrect hz)).1.differentiableWithinAt) (by
      refine Measure.integrableOn_of_bounded (M := |C| * Real.exp R) hK.measure_lt_top.ne
        (((measurable_fderiv_apply_const ℝ L 1).const_smul I).sub
          (measurable_fderiv_apply_const ℝ L I)).aestronglyMeasurable
        ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
      rw [hb hz, norm_mul, norm_I, one_mul]
      exact (hLd (hrect hz)).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hrect hz).le)
        (abs_nonneg C)))
    have hLx : IntervalIntegrable (fun x : ℝ => L x) volume s s₀ :=
      (hL.comp (f := fun x : ℝ => (x : ℂ)) (by fun_prop) fun x hx => by
        have h2 := uIcc_of_le hs ▸ hx
        simp only [s₀] at h2
        simpa using h2.2.trans_lt (by linarith)).intervalIntegrable
    have h2 : ∫ x in s..s₀, L (x + 2 * π * I) =
        (∫ x in s..s₀, L x) + (s₀ - s) * (m * (2 * π * I)) := by
      rw [intervalIntegral.integral_congr (g := fun x : ℝ => L x + m * (2 * π * I)) fun x hx => by
        have h2 := uIcc_of_le hs ▸ hx
        simp only [s₀] at h2
        exact (hLe x (by simpa using h2.2.trans_lt (by linarith))).2.1,
        intervalIntegral.integral_add hLx intervalIntegrable_const, intervalIntegral.integral_const,
        real_smul, ofReal_sub]
    rw [h2] at h1
    have h3 : ‖∫ x in s..s₀, ∫ y in (0 : ℝ)..2 * π,
        I • fderiv ℝ L (x + y * I) 1 - fderiv ℝ L (x + y * I) I‖ ≤
        ∫ x in s..s₀, |C| * Real.exp x * |2 * π - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le hs
        (Eventually.of_forall fun x hx => intervalIntegral.norm_integral_le_of_norm_le_const
          fun y hy => by
            have hz : (x + y * I : ℂ) ∈ [[s, s₀]] ×ℂ [[0, 2 * π]] :=
              ⟨by simpa using uIoc_subset_uIcc (by rwa [uIoc_of_le hs]), by
                simpa using uIoc_subset_uIcc hy⟩
            rw [hb hz, norm_mul, norm_I, one_mul]
            simpa using (hLd (hrect hz)).2)
        ((by fun_prop : Continuous fun x => |C| * Real.exp x * |2 * π - 0|).intervalIntegrable _ _)
    rw [← h1] at h3
    have h4 : ∫ x in s..s₀, |C| * Real.exp x * |2 * π - 0| ≤ 2 * π * |C| * Real.exp s₀ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_exp,
        sub_zero, abs_of_pos Real.two_pi_pos, mul_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg s)) (by positivity)
    have h5 := (abs_im_le_norm _).trans (h3.trans h4)
    have h6 : (m : ℝ) * (s₀ - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hm) (sub_nonneg.2 hs)
    have h7 := (le_abs_self _).trans h5
    simp [A] at h7 ⊢
    nlinarith [Real.pi_pos]
  obtain ⟨R', hR'⟩ := exists_forall_exp (a := a) (P := fun z => ‖G z‖ < Real.exp
    (((A s₀).re - 2 * π * |C| * Real.exp s₀ - 1) / (2 * π)))
    (h0.norm.eventually (gt_mem_nhds (by simpa using Real.exp_pos _)))
  let s := min s₀ (R' - 1)
  have hs : s < R := (min_le_left _ _).trans_lt (by simp [s₀])
  have hs' : s < R' := (min_le_right _ _).trans_lt (sub_one_lt R')
  have h1 : (A s).re ≤ (A s₀).re - 2 * π * |C| * Real.exp s₀ - 1 := by
    have hc : Continuous fun y : ℝ => L (s + y * I) :=
      hL.comp_continuous (by fun_prop) fun y => by simpa using hs
    have h2 : (A s).re = ∫ y in (0 : ℝ)..2 * π, (L (s + y * I)).re :=
      (reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
    refine h2.trans_le ((intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((continuous_re.comp hc).intervalIntegrable _ _) intervalIntegrable_const
        fun y _ => ?_).trans_eq (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          mul_div_cancel₀ _ Real.two_pi_pos.ne']))
    have h3 := hR' (s + y * I) (by simpa using hs')
    rw [(hLe _ (by simpa using hs)).1, norm_exp] at h3
    exact (Real.exp_lt_exp.1 h3).le
  linarith [hA (min_le_left s₀ (R' - 1))]

/-- **Solutions of a Cauchy–Riemann inequality are open**: near a zero they take all small values,
unless they vanish. -/
theorem eventually_exists_eq_of_norm_dbar_le {D : ℂ → ℂ} {C : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hD : ∀ ζ ∈ U, ContDiffAt ℝ 2 D ζ ∧ ‖dbar D ζ‖ ≤ C * ‖D ζ‖)
    (hne : ∃ ζ ∈ U, D ζ ≠ 0) (ha : a ∈ U) (h0 : D a = 0) {N : Set ℂ} (hN : N ∈ 𝓝 a) :
    ∀ᶠ c in 𝓝 (0 : ℂ), ∃ ζ ∈ N, D ζ = c := by
  have hs {z : ℂ} (hz : z ∈ U) : (∀ᶠ ζ in 𝓝 z, ContDiffAt ℝ 2 D ζ) ∧
      ∀ᶠ ζ in 𝓝 z, ‖dbar D ζ‖ ≤ C * ‖D ζ‖ :=
    eventually_and.1 ((hU.eventually_mem hz).mono hD)
  obtain h1 | ⟨m, q, hq, hqc, hqm⟩ :=
    CauchyTransform.eventually_eq_zero_or_exists_pow (hs ha).1 (hs ha).2
  · exfalso
    have h2 : U ⊆ interior {ζ | D ζ = 0} := by
      refine hU'.subset_of_closure_inter_subset isOpen_interior
        ⟨a, ha, mem_interior_iff_mem_nhds.2 h1⟩ fun x hx => ?_
      refine mem_interior_iff_mem_nhds.2 ((CauchyTransform.eventually_eq_zero_or_eventually_ne_zero
        (hs hx.2).1 (hs hx.2).2).resolve_right fun h3 => ?_)
      obtain ⟨y, hy, h4⟩ := ((mem_closure_iff_frequently.1 hx.1).and_eventually
        (eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 h3))).exists
      have h5 : ∀ᶠ ζ in 𝓝 y, ζ = x := by
        filter_upwards [h4, mem_interior_iff_mem_nhds.1 hy] with ζ h6 h7
        exact by_contra fun h => h6 h h7
      obtain ⟨ζ, h6, h7⟩ := ((eventually_nhdsWithin_of_eventually_nhds h5).and
        (self_mem_nhdsWithin : {y}ᶜ ∈ 𝓝[≠] y)).exists
      exact h7 (h6.trans h5.self_of_nhds.symm)
    obtain ⟨ζ, hζ, hζ'⟩ := hne
    exact hζ' (interior_subset (s := {ζ | D ζ = 0}) (h2 hζ))
  · have hm : m ≠ 0 := by
      rintro rfl
      exact hq (by simpa [h0] using hqm.self_of_nhds.symm)
    have h2 : HasOrder D a m := by
      simpa using ((hasOrder_sub_pow a m).mul (hasOrder_zero_of_ne hqc hq)).congr
        (eventually_nhdsWithin_of_eventually_nhds hqm)
    exact h2.eventually_exists_eq (by exact_mod_cast hm)
      ((hs ha).1.mono fun _ h => h.continuousAt) hN

/-- **A solution of a Cauchy–Riemann inequality with one exceptional point takes all small values**
near its zero at this point, unless it vanishes. -/
theorem exists_eq_of_norm_dbar_le {D : ℂ → ℂ} {C : ℝ} (hc : ∀ᶠ ζ in 𝓝 a, ContinuousAt D ζ)
    (hD : ∀ᶠ ζ in 𝓝[≠] a, ContDiffAt ℝ 2 D ζ ∧ ‖dbar D ζ‖ ≤ C * ‖D ζ‖)
    (h0 : D a = 0) (hne : ∃ᶠ ζ in 𝓝 a, D ζ ≠ 0) {N : Set ℂ} (hN : N ∈ 𝓝 a) :
    ∀ᶠ c in 𝓝 (0 : ℂ), ∃ ζ ∈ N, D ζ = c := by
  by_cases hi : ∀ᶠ ζ in 𝓝[≠] a, D ζ ≠ 0
  · obtain ⟨m, hm⟩ := exists_hasOrder ((eventually_nhdsWithin_of_eventually_nhds hc).and hi)
    exact hm.eventually_exists_eq (hm.pos_of_norm_dbar_le
      (h0 ▸ hc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds)
      (hD.mono fun z hz => ⟨hz.1.differentiableAt (by simp), hz.2⟩)).ne' hc hN
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 hD).and (eventually_mem_set.2 hN))
  have hU : IsOpen (Metric.ball a r \ {a}) := Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨z, hz0, hz⟩ := ((not_eventually.1 hi).and_eventually (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds a hr)))).exists
  obtain ⟨ζ, hζ, hζ'⟩ := (hne.and_eventually (Metric.ball_mem_nhds a hr)).exists
  exact eventually_exists_eq_of_norm_dbar_le hU
    (CauchyTransform.isPreconnected_ball_diff_center a hr) (fun ζ hζ => (hb ζ hζ.1).1 hζ.2) ⟨ζ, ⟨hζ', fun h => hζ (h ▸ h0)⟩, hζ⟩ ⟨hz.2, hz.1⟩
    (not_not.1 hz0) (mem_of_superset (Metric.isOpen_ball.mem_nhds hz.2) fun ζ hζ => (hb ζ hζ).2)

end BorderedFloer.Strips.Adjunction
