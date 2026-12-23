/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adjusting an increasing smooth function outside an interval

A smooth function `f` on the line with positive derivative need not be a diffeomorphism of the
line, and it need not send a given interval `[0, w]` onto another given interval `[0, w']`.
This file changes `f` outside a subinterval `[a, b]` of `[0, w]` so that both hold: the new
function is smooth with positive derivative, agrees with `f` on `[a, b]`, sends `0` to `0` and
`w` to `w'`, and tends to infinity on both sides, so that it has a smooth inverse.

## Main statements

* `RescalingAdjust.exists_adjust_left`, `RescalingAdjust.exists_adjust_right`: a prescribed
  value at a point on one side of the interval.
* `RescalingAdjust.exists_adjust`: both ends of the box.
* `RescalingAdjust.exists_inverse`: the smooth inverse.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace RescalingAdjust

/-- A smooth function with positive derivative can be changed on the left of a point `a` so
that it takes a prescribed value `c` below `f a` at a prescribed point `p` on the left of `a`;
the new function has positive derivative, and constant derivative near `-∞`. -/
theorem exists_adjust_left {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x)
    {p a c : ℝ} (hpa : p < a) (hc : c < f a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ EqOn F f (Ici a) ∧ F p = c ∧
      Tendsto F atBot atBot := by
  -- a point between `p` and `a` where `f` is still above `c`
  obtain ⟨a', hca', hpa', ha'a⟩ : ∃ a', c < f a' ∧ p < a' ∧ a' < a :=
    (((hf.continuous.continuousAt.eventually (lt_mem_nhds hc)).filter_mono
      nhdsWithin_le_nhds).and (eventually_of_mem (Ioo_mem_nhdsLT hpa) fun x hx => hx)).exists
  have hd : 0 < (a - a') / 2 := by linarith
  -- a smooth step from `0` on the left of `a'` to `1` on the right of the midpoint
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((x - a') / ((a - a') / 2)) with hχ
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => Real.smoothTransition.nonneg _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hχl : ∀ x, x ≤ a' → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hχr : ∀ x, a ≤ x → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hf's : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf'c : Continuous (deriv f) := hf's.continuous
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hc1 : Continuous fun t => 1 - χ t := continuous_const.sub hχs.continuous
  have hc2 : Continuous fun t => (1 - χ t) * deriv f t := hc1.mul hf'c
  -- the two integrals that give the value at `p`
  have hQ : a' - p ≤ ∫ t in p..a, (1 - χ t) := by
    have h1 : ∫ t in p..a', (1 - χ t) = a' - p := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
        rw [uIcc_of_le hpa'.le] at ht
        simp only [hχl t ht.2, sub_zero]]
      simp
    have h2 : 0 ≤ ∫ t in a'..a, (1 - χ t) :=
      intervalIntegral.integral_nonneg ha'a.le fun t _ => sub_nonneg.2 (hχ1 t)
    have h3 : (∫ t in p..a', (1 - χ t)) + ∫ t in a'..a, (1 - χ t) = ∫ t in p..a, (1 - χ t) :=
      intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable _ _)
        (hc1.intervalIntegrable _ _)
    linarith
  have hP : f a' - f p ≤ ∫ t in p..a, (1 - χ t) * deriv f t := by
    have h1 : ∫ t in p..a', (1 - χ t) * deriv f t = f a' - f p := by
      rw [intervalIntegral.integral_congr (g := deriv f) fun t ht => by
        rw [uIcc_of_le hpa'.le] at ht
        simp only [hχl t ht.2, sub_zero, one_mul]]
      exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x)
        (hf'c.intervalIntegrable _ _)
    have h2 : 0 ≤ ∫ t in a'..a, (1 - χ t) * deriv f t :=
      intervalIntegral.integral_nonneg ha'a.le fun t _ =>
        mul_nonneg (sub_nonneg.2 (hχ1 t)) (hf' t).le
    have h3 : (∫ t in p..a', (1 - χ t) * deriv f t) + ∫ t in a'..a, (1 - χ t) * deriv f t =
        ∫ t in p..a, (1 - χ t) * deriv f t :=
      intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)
    linarith
  set Q : ℝ := ∫ t in p..a, (1 - χ t) with hQdef
  set P : ℝ := ∫ t in p..a, (1 - χ t) * deriv f t with hPdef
  have hQpos : 0 < Q := by linarith
  -- the slope on the left
  set m : ℝ := (f p + P - c) / Q with hm
  have hmpos : 0 < m := div_pos (by linarith) hQpos
  have hcont : Continuous fun t => (1 - χ t) * (deriv f t - m) :=
    (continuous_const.sub hχs.continuous).mul (hf'c.sub continuous_const)
  set F : ℝ → ℝ := fun x => f x - ∫ t in a..x, (1 - χ t) * (deriv f t - m) with hF
  have hFd : ∀ x, HasDerivAt F (deriv f x - (1 - χ x) * (deriv f x - m)) x := fun x =>
    (hdiff x).hasDerivAt.sub (hcont.integral_hasStrictDerivAt a x).hasDerivAt
  have hFderiv : deriv F = fun x => deriv f x - (1 - χ x) * (deriv f x - m) :=
    funext fun x => (hFd x).deriv
  have hFs : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hFd x).differentiableAt, ?_⟩
    rw [hFderiv]
    exact hf's.sub ((contDiff_const.sub hχs).mul (hf's.sub contDiff_const))
  refine ⟨F, hFs, fun x => ?_, fun x hx => ?_, ?_, ?_⟩
  · have e : deriv f x - (1 - χ x) * (deriv f x - m) = χ x * deriv f x + (1 - χ x) * m := by
      ring
    rw [(hFd x).deriv, e]
    rcases (hχ0 x).eq_or_lt with h | h
    · rw [← h]
      simpa using hmpos
    · have h1 := mul_pos h (hf' x)
      have h2 := mul_nonneg (sub_nonneg.2 (hχ1 x)) hmpos.le
      linarith
  · have h0 : ∫ t in a..x, (1 - χ t) * (deriv f t - m) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [uIcc_of_le (mem_Ici.1 hx)] at ht
        simp only [hχr t ht.1, sub_self, zero_mul]]
      simp
    simp only [hF, h0, sub_zero]
  · have h1 : ∫ t in a..p, (1 - χ t) * (deriv f t - m) = -(P - m * Q) := by
      have hc3 : Continuous fun t => m * (1 - χ t) := continuous_const.mul hc1
      have h2 : ∫ t in p..a, (1 - χ t) * (deriv f t - m) = P - m * Q := by
        have e1 : ∫ t in p..a, m * (1 - χ t) = m * Q := intervalIntegral.integral_const_mul m _
        have e2 : ∫ t in p..a, ((1 - χ t) * deriv f t - m * (1 - χ t)) =
            P - ∫ t in p..a, m * (1 - χ t) :=
          intervalIntegral.integral_sub (hc2.intervalIntegrable _ _)
            (hc3.intervalIntegrable _ _)
        rw [← e1, ← e2]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [intervalIntegral.integral_symm, h2]
    simp only [hF, h1]
    rw [hm]
    field_simp
    ring
  · have hbound : ∀ x, x ≤ a' → F x ≤ F a' - m * (a' - x) := fun x hx => by
      have := (convex_Iic a').mul_sub_le_image_sub_of_le_deriv hFs.continuous.continuousOn
        (hFs.differentiable (by simp)).differentiableOn (C := m) (fun y hy => by
          have hy' : y ∈ Iic a' := interior_subset hy
          rw [(hFd y).deriv, hχl y hy']
          linarith) x hx a' (mem_Iic.2 le_rfl) hx
      linarith
    refine tendsto_atBot_mono' atBot ((eventually_le_atBot a').mono hbound) ?_
    have e : (fun x => F a' - m * (a' - x)) = fun x => (F a' - m * a') + m * x := by
      funext x
      ring
    rw [e]
    exact tendsto_atBot_add_const_left atBot _ (tendsto_id.const_mul_atBot hmpos)

/-- A smooth function with positive derivative can be changed on the right of a point `b` so
that it takes a prescribed value `d` above `f b` at a prescribed point `q` on the right of
`b`. -/
theorem exists_adjust_right {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x)
    {q b d : ℝ} (hbq : b < q) (hd : f b < d) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ EqOn F f (Iic b) ∧ F q = d ∧
      Tendsto F atTop atTop := by
  have hrefl : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ x,
      HasDerivAt (fun x => -g (-x)) (deriv g (-x)) x := fun {g} hg x => by
    have h := ((hg.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    have e : -(deriv g (-x) * -1) = deriv g (-x) := by ring
    rw [e] at h
    exact h
  obtain ⟨G, hG, hG', hGf, hGp, hGt⟩ := exists_adjust_left (f := fun x => -f (-x))
    (contDiff_neg.comp (hf.comp contDiff_neg)) (fun x => by
      rw [(hrefl hf x).deriv]
      exact hf' _) (p := -q) (a := -b) (c := -d) (by linarith) (by simpa using hd)
  refine ⟨fun x => -G (-x), contDiff_neg.comp (hG.comp contDiff_neg), fun x => ?_,
    fun x hx => ?_, ?_, ?_⟩
  · rw [(hrefl hG x).deriv]
    exact hG' _
  · have := hGf (mem_Ici.2 (neg_le_neg (mem_Iic.1 hx)))
    simp only [this, neg_neg]
  · simp only [hGp, neg_neg]
  · exact tendsto_neg_atBot_atTop.comp (hGt.comp tendsto_neg_atTop_atBot)

/-- A smooth function `f` with positive derivative that sends an interval `[a, b]` inside
`[0, w]` into `[0, w']`, each end of `[a, b]` lying at an end of the box together with its
image or strictly inside together with its image, can be changed outside `[a, b]` into a
function with positive derivative that sends `0` to `0` and `w` to `w'` and tends to infinity
on both sides. -/
theorem exists_adjust {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x)
    {a b w w' : ℝ} (hab : a ≤ b) (h0 : a = 0 ∧ f 0 = 0 ∨ 0 < a ∧ 0 < f a)
    (hw : b = w ∧ f w = w' ∨ b < w ∧ f b < w') :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ EqOn F f (Icc a b) ∧ F 0 = 0 ∧
      F w = w' ∧ Tendsto F atBot atBot ∧ Tendsto F atTop atTop := by
  have ha0 : 0 ≤ a := by
    rcases h0 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ge
    · exact h.le
  obtain ⟨F₁, hF₁, hF₁', hF₁f, hF₁0, hF₁t⟩ : ∃ F₁ : ℝ → ℝ, ContDiff ℝ ∞ F₁ ∧
      (∀ x, 0 < deriv F₁ x) ∧ EqOn F₁ f (Ici a) ∧ F₁ 0 = 0 ∧ Tendsto F₁ atBot atBot := by
    rcases h0 with ⟨rfl, hf0⟩ | ⟨ha, hfa⟩
    · obtain ⟨F₁, h1, h2, h3, -, h5⟩ := exists_adjust_left hf hf' (p := -1) (a := 0) (c := -1)
        (by norm_num) (by rw [hf0]; norm_num)
      exact ⟨F₁, h1, h2, h3, (h3 (mem_Ici.2 le_rfl)).trans hf0, h5⟩
    · exact exists_adjust_left hf hf' ha hfa
  have hF₁b : F₁ b = f b := hF₁f (mem_Ici.2 hab)
  obtain ⟨F, hF, hF', hFf, hFw, hFt⟩ : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧
      EqOn F F₁ (Iic b) ∧ F w = w' ∧ Tendsto F atTop atTop := by
    rcases hw with ⟨rfl, hfw⟩ | ⟨hb, hfb⟩
    · obtain ⟨F, h1, h2, h3, -, h5⟩ := exists_adjust_right hF₁ hF₁' (q := b + 1) (b := b)
        (d := w' + 1) (by norm_num) (by rw [hF₁b, hfw]; norm_num)
      exact ⟨F, h1, h2, h3, (h3 (mem_Iic.2 le_rfl)).trans (hF₁b.trans hfw), h5⟩
    · exact exists_adjust_right hF₁ hF₁' hb (by rw [hF₁b]; exact hfb)
  refine ⟨F, hF, hF', fun x hx => (hFf (mem_Iic.2 hx.2)).trans (hF₁f (mem_Ici.2 hx.1)),
    (hFf (mem_Iic.2 (ha0.trans hab))).trans hF₁0, hFw, ?_, hFt⟩
  exact hF₁t.congr' ((eventually_le_atBot b).mono fun x hx => (hFf (mem_Iic.2 hx)).symm)

/-- A smooth function with positive derivative that tends to infinity on both sides has a
smooth inverse with positive derivative. -/
theorem exists_inverse {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hF' : ∀ x, 0 < deriv F x)
    (hbot : Tendsto F atBot atBot) (htop : Tendsto F atTop atTop) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ y, 0 < deriv Φ y) ∧ (∀ x, Φ (F x) = x) ∧
      ∀ y, F (Φ y) = y := by
  have hmono : StrictMono F := strictMono_of_deriv_pos hF'
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective F (hF.continuous.surjective htop hbot)
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hΦ : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.toHomeomorph.contDiff_symm_deriv (f' := deriv F) (fun x => (hF' x).ne')
      (fun x => (hdiff x).hasDerivAt) hF
  refine ⟨e.symm, hΦ, fun y => ?_, fun x => e.symm_apply_apply x, fun y => e.apply_symm_apply y⟩
  have h1 : HasDerivAt (fun y => F (e.symm y)) (deriv F (e.symm y) * deriv e.symm y) y :=
    (hdiff (e.symm y)).hasDerivAt.comp y (hΦ.differentiable (by simp) y).hasDerivAt
  have h2 : (fun y => F (e.symm y)) = id := funext fun y => e.apply_symm_apply y
  rw [h2] at h1
  have h3 : deriv F (e.symm y) * deriv e.symm y = 1 := h1.unique (hasDerivAt_id y)
  by_contra hneg
  have := mul_nonpos_of_nonneg_of_nonpos (hF' (e.symm y)).le (not_lt.1 hneg)
  linarith

end RescalingAdjust
