import Canon.Lemmas.ComplementaryLemmas.FigureEight.LatticeSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The saddle-point method for sums over the integers

A sum over the integers `k` near `x₀ N` of the exponentials of `h N (k / N)`, where `h N` is close
to `N f + c` for holomorphic functions `f` and `c`, is the Gaussian integral at a saddle `x₀ + i v`
of `f`, with `v > 0`, if `f` has on the line through the saddle a maximum of quadratic order of its
real part, and is not much larger below this line.

## Main results

* `ComplementaryLemmas.tendsto_integral_exp`: the integral along the line through the saddle.
* `ComplementaryLemmas.tendsto_sum_exp_div`: the sum.
-/

noncomputable section

open Complex Filter Topology Set intervalIntegral Asymptotics
open scoped Real Interval

namespace ComplementaryLemmas

/-- The Taylor polynomial of degree two at a critical point. -/
theorem isLittleO_of_critical {f g : ℂ → ℂ} {s H : ℂ} (hf : ∀ᶠ z in 𝓝 s, HasDerivAt f (g z) z)
    (hg : HasDerivAt g H s) (h0 : g s = 0) :
    (fun z => f z - f s - H / 2 * (z - s) ^ 2) =o[𝓝 s] fun z => (z - s) ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and ((hasDerivAt_iff_isLittleO.1 hg).def hε))
  filter_upwards [Metric.ball_mem_nhds s hr] with z hz
  have hw : ∀ w ∈ Metric.closedBall s ‖z - s‖, _ := fun w hw =>
    h2 w (mem_ball_iff_norm.2 ((mem_closedBall_iff_norm.1 hw).trans_lt (mem_ball_iff_norm.1 hz)))
  have h3 := (convex_closedBall s ‖z - s‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => f w - H / 2 * (w - s) ^ 2) (f' := fun w => g w - H * (w - s)) (C := ε * ‖z - s‖)
    (x := s) (y := z) (fun w h => ?_) (fun w h => ?_) (by simp) (by simp [dist_eq_norm])
  · rw [norm_pow, pow_two ‖z - s‖, ← mul_assoc, sub_right_comm]
    simpa using h3
  · refine ((hw w h).1.sub ((((hasDerivAt_id w).sub_const s).pow 2).const_mul
      (H / 2))).hasDerivWithinAt.congr_deriv ?_
    simp
    ring
  · have h5 := (hw w h).2
    rw [h0, sub_zero, smul_eq_mul, mul_comm (w - s)] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 h) hε.le)

theorem tendsto_const_div_sqrt (t : ℝ) : Tendsto (fun N : ℕ => t / √N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_add_div_sqrt (s : ℂ) (t : ℝ) :
    Tendsto (fun N : ℕ => s + (t / √N : ℝ)) atTop (𝓝 s) := by
  simpa using tendsto_const_nhds.add ((continuous_ofReal.tendsto 0).comp (tendsto_const_div_sqrt t))

theorem tendsto_mul_sub_of_critical {f g : ℂ → ℂ} {s H : ℂ} (hf : ∀ᶠ z in 𝓝 s, HasDerivAt f (g z) z)
    (hg : HasDerivAt g H s) (h0 : g s = 0) (t : ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ) * (f (s + (t / √N : ℝ)) - f s)) atTop (𝓝 (H / 2 * t ^ 2)) := by
  have h1 := (isBigO_refl (fun N : ℕ => (N : ℂ)) atTop).mul_isLittleO
    ((isLittleO_of_critical hf hg h0).comp_tendsto (tendsto_add_div_sqrt s t))
  have h2 : ∀ᶠ N : ℕ in atTop, (N : ℂ) * (s + (t / √N : ℝ) - s) ^ 2 = t ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [add_sub_cancel_left, ← ofReal_pow, div_pow, Real.sq_sqrt hN'.le]
    push_cast
    field_simp
  have h3 := (isLittleO_one_iff ℂ).1 ((h1.congr' (EventuallyEq.refl _ _) h2).trans_isBigO
    (isBigO_const_const _ one_ne_zero _))
  refine (zero_add (H / 2 * (t : ℂ) ^ 2) ▸ h3.add_const (H / 2 * (t : ℂ) ^ 2)).congr' ?_
  filter_upwards [h2] with N hN
  simp only [Function.comp]
  linear_combination -H / 2 * hN

variable {h : ℕ → ℂ → ℂ} {f g c : ℂ → ℂ} {R : Set ℂ} {s H : ℂ} {κ : ℝ}

/-- A uniform bound for the exponentials of exponents with the rate `f`. -/
theorem exists_norm_exp_le (hR : IsCompact R)
    (hu : TendstoUniformlyOn (fun N z => h N z - N * f z) c atTop R) (hc : ContinuousOn c R) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ z ∈ R, ‖exp (h N z)‖ ≤ Real.exp (N * (f z).re + C) := by
  obtain ⟨C, hC⟩ := hR.exists_bound_of_continuousOn hc
  refine ⟨C + 1, (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos).mono fun N hN z hz => ?_⟩
  have h1 := (re_le_norm _).trans (norm_sub_norm_le (h N z - N * f z) (c z) |> sub_le_iff_le_add'.1)
  have h2 := (hN z hz).le
  rw [dist_comm, dist_eq_norm] at h2
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h3 : (h N z - N * f z).re = (h N z).re - N * (f z).re := by simp
  linarith [hC z hz]

/-- **The integral along the line through a saddle.** -/
theorem tendsto_integral_exp (hR : IsCompact R) (hs : s ∈ R)
    (hh : ∀ᶠ N in atTop, ContinuousOn (h N) R)
    (hu : TendstoUniformlyOn (fun N z => h N z - N * f z) c atTop R) (hc : ContinuousOn c R)
    (hf : ∀ᶠ z in 𝓝 s, HasDerivAt f (g z) z) (hg : HasDerivAt g H s) (h0 : g s = 0) (hH : H.re < 0)
    (hκ : 0 < κ) (hline : ∀ t : ℝ, s + t ∈ R → (f (s + t)).re ≤ (f s).re - κ * t ^ 2)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hab : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Ioc (a N) (b N), s + (t / √N : ℝ) ∈ R) :
    Tendsto (fun N : ℕ => ∫ t in a N..b N, exp (h N (s + (t / √N : ℝ)) - N * f s)) atTop
      (𝓝 (exp (c s) * (π / (-(H / 2))) ^ (1 / 2 : ℂ))) := by
  obtain ⟨C, hC⟩ := exists_norm_exp_le hR hu hc
  have hi : exp (c s) * (π / (-(H / 2))) ^ (1 / 2 : ℂ) = ∫ t : ℝ, exp (c s + H / 2 * t ^ 2) := by
    rw [← integral_gaussian_complex (by simp; linarith), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [neg_neg, exp_add]
  rw [hi]
  have h1 : ∀ᶠ N : ℕ in atTop, ∫ t, (Ioc (a N) (b N)).indicator
      (fun t : ℝ => exp (h N (s + (t / √N : ℝ)) - N * f s)) t =
        ∫ t in a N..b N, exp (h N (s + (t / √N : ℝ)) - N * f s) := by
    filter_upwards [ha.eventually_le_atBot 0, hb.eventually_ge_atTop 0] with N h1 h2
    rw [integral_of_le (h1.trans h2), MeasureTheory.integral_indicator measurableSet_Ioc]
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp C * Real.exp (-κ * t ^ 2)) ?_ ?_
    ((integrable_exp_neg_mul_sq hκ).const_mul _) (Eventually.of_forall fun t => ?_)).congr' h1
  · filter_upwards [hh, hab] with N h2 h3
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2
      (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
    exact ((h2.comp (by fun_prop) fun t ht => h3 t ht).sub continuousOn_const).cexp
  · filter_upwards [hC, hab, eventually_gt_atTop 0] with N h2 h3 hN
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Ioc (a N) (b N)
    · rw [indicator_of_mem ht]
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have h4 := hline _ (h3 t ht)
      have h5 := h2 _ (h3 t ht)
      rw [div_pow, Real.sq_sqrt hN'.le] at h4
      rw [exp_sub, norm_div, Complex.norm_exp (N * f s), div_le_iff₀ (Real.exp_pos _),
        ← Real.exp_add, ← Real.exp_add]
      refine h5.trans (Real.exp_le_exp.2 ?_)
      have h6 := mul_le_mul_of_nonneg_left h4 hN'.le
      have h7 : (N : ℝ) * ((f s).re - κ * (t ^ 2 / N)) = N * (f s).re - κ * t ^ 2 := by
        field_simp
      have h8 : ((N : ℂ) * f s).re = N * (f s).re := by simp
      rw [h8]
      linarith
    · rw [indicator_of_notMem ht, norm_zero]
      positivity
  · have hz : Tendsto (fun N : ℕ => s + (t / √N : ℝ)) atTop (𝓝[R] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_add_div_sqrt s t, ?_⟩
      filter_upwards [hab, ha.eventually_lt_atBot t, hb.eventually_ge_atTop t] with N h2 h3 h4
      exact h2 t ⟨h3, h4⟩
    have h2 := ((hu.tendsto_comp (hc s hs) hz).add
      (tendsto_mul_sub_of_critical hf hg h0 t)).cexp
    refine h2.congr' ?_
    filter_upwards [ha.eventually_lt_atBot t, hb.eventually_ge_atTop t] with N h3 h4
    rw [indicator_of_mem (show t ∈ Ioc (a N) (b N) from ⟨h3, h4⟩)]
    ring_nf

theorem tendsto_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-(N * δ))) atTop (𝓝 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (Real.exp_nonneg (-δ))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ))
  refine h1.congr fun N => ?_
  rw [← Real.exp_nat_mul, mul_neg]

theorem inv_exp_sub_one_le {x : ℝ} (hx : 1 ≤ x) : (Real.exp x - 1)⁻¹ ≤ 2 * Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by linarith) (Real.exp_pos x)]
  linarith

/-- **The sum over the integers near a saddle.** -/
theorem tendsto_sum_exp_div {α β α' β' x₀ v w E : ℝ} (hv : 0 < v) (hw : 0 < w) (hκ : 0 < κ)
    (hα : α < α') (hα' : α' < x₀) (hβ' : x₀ < β') (hβ : β' < β) (hs : s = x₀ + v * I)
    (hR : R = Icc α β ×ℂ Icc (-w) v) (hd : ∀ᶠ N in atTop, DifferentiableOn ℂ (h N) R)
    (hu : TendstoUniformlyOn (fun N z => h N z - N * f z) c atTop R) (hc : ContinuousOn c R)
    (hf : ∀ᶠ z in 𝓝 s, HasDerivAt f (g z) z) (hg : HasDerivAt g H s) (h0 : g s = 0) (hH : H.re < 0)
    (hline : ∀ x ∈ Icc α β, (f (x + v * I)).re ≤ (f s).re - κ * (x - x₀) ^ 2)
    (hrect : ∀ x ∈ Icc α β, ∀ y ∈ Icc (-w) v, (f (x + y * I)).re ≤ (f s).re - κ * (x - x₀) ^ 2 + E)
    (hE : E < 2 * π * w) (hEα : E < κ * (α' - x₀) ^ 2) (hEβ : E < κ * (β' - x₀) ^ 2) {a b : ℕ → ℕ}
    (ha : Tendsto (fun N => (a N : ℝ) / N) atTop (𝓝 α'))
    (hb : Tendsto (fun N => (b N : ℝ) / N) atTop (𝓝 β')) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Ico (a N) (b N), exp (h N (k / N))) /
      ((√N : ℝ) * exp (N * f s))) atTop (𝓝 (exp (c s) * (π / (-(H / 2))) ^ (1 / 2 : ℂ))) := by
  have hRc : IsCompact R := hR ▸ isCompact_Icc.reProdIm isCompact_Icc
  have hmem : ∀ x y : ℝ, x ∈ Icc α β → y ∈ Icc (-w) v → (x + y * I : ℂ) ∈ R := fun x y hx hy => by
    rw [hR]
    exact ⟨by simpa using hx, by simpa using hy⟩
  obtain ⟨C, hC⟩ := exists_norm_exp_le hRc hu hc
  obtain ⟨η, hη, hηα, hηβ⟩ : ∃ η > 0, E - κ * (α' - x₀) ^ 2 < -η ∧ E - κ * (β' - x₀) ^ 2 < -η := by
    obtain ⟨η, h1, h2⟩ := exists_between (lt_min (sub_pos.2 hEα) (sub_pos.2 hEβ))
    rw [lt_min_iff] at h2
    exact ⟨η, h1, by linarith [h2.1], by linarith [h2.2]⟩
  have hhalf : Tendsto (fun N : ℕ => (1 / 2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun N => ((a N : ℝ) - 1 / 2) / N) atTop (𝓝 α') := by
    simpa [sub_div] using ha.sub hhalf
  have hq : Tendsto (fun N => ((b N : ℝ) - 1 / 2) / N) atTop (𝓝 β') := by
    simpa [sub_div] using hb.sub hhalf
  have hside : ∀ {p : ℕ → ℝ} {γ : ℝ}, Tendsto (fun N => p N / N) atTop (𝓝 γ) →
      E - κ * (γ - x₀) ^ 2 < -η → ∀ᶠ N : ℕ in atTop, E - κ * (p N / N - x₀) ^ 2 < -η := fun hp h =>
    (((hp.sub_const x₀).pow 2).const_mul κ).const_sub E |>.eventually_lt_const h
  -- the distance from the integral
  have herr : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Ico (a N) (b N), exp (h N (k / N)) -
      ∫ x in ((a N : ℝ) - 1 / 2)..(b N : ℝ) - 1 / 2, exp (h N ((x + (v * N : ℝ) * I) / N))) /
        ((√N : ℝ) * exp (N * f s))) atTop (𝓝 0) := by
    have hbd := (((tendsto_mul_exp_neg (sub_pos.2 hE)).const_mul ((β' + 1) * Real.exp C * 2)).add
      ((tendsto_mul_exp_neg (mul_pos Real.two_pi_pos hv)).const_mul
        ((β' + 1) * Real.exp C * 2))).add
      ((tendsto_mul_exp_neg hη).const_mul (2 * (v + w) * Real.exp C))
    simp only [mul_zero, add_zero] at hbd
    refine squeeze_zero_norm' ?_ hbd
    have hN1 : ∀ {t : ℝ}, 0 < t → ∀ᶠ N : ℕ in atTop, 1 ≤ N * t := fun ht =>
      (tendsto_natCast_atTop_atTop.atTop_mul_const ht).eventually_ge_atTop 1
    filter_upwards [hC, hd, eventually_gt_atTop 0, hp.eventually_const_lt hα,
      hq.eventually_lt_const hβ, hp.eventually_lt_const hα', hq.eventually_const_lt hβ',
      hside hp hηα, hside hq hηβ,
      hb.eventually_lt_const (lt_add_one β'), hN1 (mul_pos Real.two_pi_pos hv),
      hN1 (mul_pos Real.two_pi_pos hw)] with N hC hd hN hp hq hp' hq' hpE hqE hb hNv hNw
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hpq : ((a N : ℝ) - 1 / 2) < b N - 1 / 2 := by
      have := hp'.trans hq'
      rwa [div_lt_div_iff_of_pos_right hN'] at this
    have hdiv : ∀ x ∈ Icc ((a N : ℝ) - 1 / 2) (b N - 1 / 2), x / N ∈ Icc α β := fun x hx =>
      ⟨hp.le.trans (div_le_div_of_nonneg_right hx.1 hN'.le),
        (div_le_div_of_nonneg_right hx.2 hN'.le).trans hq.le⟩
    have hdiv' : ∀ y ∈ Icc (-(w * N)) (v * N), y / N ∈ Icc (-w) v := fun y hy =>
      ⟨(le_div_iff₀ hN').2 (by linarith [hy.1]), (div_le_iff₀ hN').2 hy.2⟩
    have hz : ∀ x y : ℝ, (x + y * I : ℂ) / N = (x / N : ℝ) + (y / N : ℝ) * I := fun x y => by
      push_cast
      ring
    have hgen : ∀ x ∈ Icc ((a N : ℝ) - 1 / 2) (b N - 1 / 2), ∀ y ∈ Icc (-(w * N)) (v * N),
        ‖exp (h N ((x + y * I) / N))‖ ≤
          Real.exp (N * ((f s).re - κ * (x / N - x₀) ^ 2 + E) + C) := fun x hx y hy => by
      rw [hz]
      refine (hC _ (hmem _ _ (hdiv x hx) (hdiv' y hy))).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left (hrect _ (hdiv x hx) _ (hdiv' y hy)) hN'.le
      linarith
    have key := norm_sum_sub_integral_le (H := fun z => exp (h N (z / N))) (a := a N) (b := b N)
      (y₁ := -(w * N)) (y₂ := v * N) (M₁ := Real.exp (N * ((f s).re + E) + C))
      (M₂ := Real.exp (N * (f s).re + C)) (M₃ := Real.exp (N * ((f s).re - η) + C))
      (by
        have : (a N : ℝ) < b N := by linarith
        exact_mod_cast this.le) (by nlinarith) (by positivity) ?_ ?_ ?_ ?_
    · have e0 : ((N : ℂ) * f s).re = N * (f s).re := by simp
      rw [norm_div, norm_mul, norm_real, Complex.norm_exp, e0,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hP := Real.exp_pos (N * (f s).re)
      have hN1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hN)
      refine (div_le_div_of_nonneg_left (norm_nonneg _) hP
        (le_mul_of_one_le_left hP.le hN1)).trans ((div_le_iff₀' hP).2 (key.trans ?_))
      have i1 := inv_exp_sub_one_le (x := -(2 * π * -(w * N))) (by linarith)
      have i2 := inv_exp_sub_one_le (x := 2 * π * (v * N)) (by linarith)
      have hba : (b N : ℝ) - a N ≤ (β' + 1) * N := by
        linarith [(div_lt_iff₀ hN').1 hb, (Nat.cast_nonneg (a N) : (0 : ℝ) ≤ a N)]
      have e1 : Real.exp (N * ((f s).re + E) + C) * (2 * Real.exp (- -(2 * π * -(w * N)))) =
          Real.exp (N * (f s).re) * (Real.exp C * 2 * Real.exp (-(N * (2 * π * w - E)))) := by
        rw [show -(N * (2 * π * w - E)) = - -(2 * π * -(w * N)) + N * E by ring,
          show N * ((f s).re + E) + C = N * (f s).re + C + N * E by ring, Real.exp_add,
          Real.exp_add, Real.exp_add]
        ring
      have e2 : Real.exp (N * (f s).re + C) * (2 * Real.exp (-(2 * π * (v * N)))) =
          Real.exp (N * (f s).re) * (Real.exp C * 2 * Real.exp (-(N * (2 * π * v)))) := by
        rw [show N * (2 * π * v) = 2 * π * (v * N) by ring, Real.exp_add]
        ring
      have e3 : Real.exp (N * ((f s).re - η) + C) =
          Real.exp (N * (f s).re) * (Real.exp C * Real.exp (-(N * η))) := by
        rw [show N * ((f s).re - η) + C = N * (f s).re + C + -(N * η) by ring, Real.exp_add,
          Real.exp_add]
        ring
      have i3 := mul_le_mul_of_nonneg_left i1 (Real.exp_nonneg (N * ((f s).re + E) + C))
      have i4 := mul_le_mul_of_nonneg_left i2 (Real.exp_nonneg (N * (f s).re + C))
      rw [e1] at i3
      rw [e2] at i4
      rw [e3]
      refine (add_le_add_left (mul_le_mul hba (add_le_add i3 i4) ?_ ?_) _).trans_eq ?_
      · have h1 := Real.one_le_exp (x := -(2 * π * -(w * N))) (by linarith)
        have h2 := Real.one_le_exp (x := 2 * π * (v * N)) (by linarith)
        have h3 := inv_nonneg.2 (sub_nonneg.2 h1)
        have h4 := inv_nonneg.2 (sub_nonneg.2 h2)
        positivity
      · linarith
      · ring
    · refine (hd.comp (by fun_prop) fun z hz => ?_).cexp
      rw [hR]
      exact ⟨by simpa only [mem_preimage, div_natCast_re] using hdiv _ hz.1,
        by simpa only [mem_preimage, div_natCast_im] using hdiv' _ hz.2⟩
    · intro x hx
      refine (hgen x hx _ ⟨le_rfl, by nlinarith⟩).trans (Real.exp_le_exp.2 ?_)
      have := mul_nonneg hN'.le (mul_nonneg hκ.le (sq_nonneg (x / N - x₀)))
      linarith
    · intro x hx
      simp only [hz, mul_div_cancel_right₀ v hN'.ne']
      refine (hC _ (hmem _ _ (hdiv x hx) ⟨by linarith, le_rfl⟩)).trans (Real.exp_le_exp.2 ?_)
      have h1 := mul_le_mul_of_nonneg_left (hline _ (hdiv x hx)) hN'.le
      have := mul_nonneg hN'.le (mul_nonneg hκ.le (sq_nonneg (x / N - x₀)))
      linarith
    · intro y hy
      refine ⟨(hgen _ ⟨le_rfl, hpq.le⟩ y hy).trans (Real.exp_le_exp.2 ?_),
        (hgen _ ⟨hpq.le, le_rfl⟩ y hy).trans (Real.exp_le_exp.2 ?_)⟩
      · have := mul_lt_mul_of_pos_left hpE hN'
        linarith
      · have := mul_lt_mul_of_pos_left hqE hN'
        linarith
  -- the integral
  have hint := tendsto_integral_exp (a := fun N => √N * (((a N : ℝ) - 1 / 2) / N - x₀))
    (b := fun N => √N * (((b N : ℝ) - 1 / 2) / N - x₀)) hRc
    (hs ▸ hmem x₀ v ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)
    (hd.mono fun N h => h.continuousOn) hu hc hf hg h0 hH hκ ?_ ?_ ?_ ?_
  · refine (zero_add (exp (c s) * (π / (-(H / 2))) ^ (1 / 2 : ℂ)) ▸ herr.add hint).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hr : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
    have hrr : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN'.le
    have e1 : ∀ p : ℝ, √(N : ℝ) * (√N * (p / N - x₀)) + N * x₀ = p := fun p => by
      rw [← mul_assoc, hrr]
      field_simp
      ring
    have e2 : ∀ t : ℝ, (((√(N : ℝ) * t + N * x₀ : ℝ) : ℂ) + (v * N : ℝ) * I) / N =
        s + (t / √N : ℝ) := fun t => by
      have h1 : √(N : ℝ) * t = N * (t / √N) := by
        rw [mul_div_assoc', eq_div_iff hr.ne', mul_right_comm, hrr]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      rw [h1, hs]
      push_cast
      field_simp
      ring
    have e3 := smul_integral_comp_mul_add (a := √N * (((a N : ℝ) - 1 / 2) / N - x₀))
      (b := √N * (((b N : ℝ) - 1 / 2) / N - x₀))
      (fun x : ℝ => exp (h N ((x + (v * N : ℝ) * I) / N))) √N (N * x₀)
    simp only [e1, e2] at e3
    have hrc : ((√(N : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp only [← e3, exp_sub, integral_div, real_smul]
    have := exp_ne_zero (N * f s)
    field_simp
    ring
  · intro t ht
    have h1 : s + t = (x₀ + t : ℝ) + v * I := by
      rw [hs]
      push_cast
      ring
    rw [h1] at ht ⊢
    rw [hR] at ht
    simpa using hline (x₀ + t) (by simpa using ht.1)
  · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_neg (sub_neg.2 hα')
      (hp.sub_const x₀)
  · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_pos (sub_pos.2 hβ')
      (hq.sub_const x₀)
  · filter_upwards [eventually_gt_atTop 0, hp.eventually_const_lt hα, hq.eventually_lt_const hβ]
      with N hN h1 h2 t ht
    have hr : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    have h3 : s + (t / √N : ℝ) = (x₀ + t / √N : ℝ) + v * I := by
      rw [hs]
      push_cast
      ring
    rw [h3]
    have h4 := (lt_div_iff₀' hr).2 ht.1
    have h5 := (div_le_iff₀' hr).2 ht.2
    exact hmem _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩

end ComplementaryLemmas
