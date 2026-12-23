/-
Scalar equations on the line whose coefficient is positive at the ends.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ScalarEnergy
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Scalar equations with a coefficient positive at the ends

Let `l` be positive at the ends of the line.  Then the solutions of `r' + l r = g` with compact
support are bounded by `g` in mean square, and for every smooth function `g` with compact support
there are such solutions up to small errors.

## Main results

* `SemilinearFlow.exists_integral_sq_le_of_pos`: the bound.
* `SemilinearFlow.exists_integral_sub_sq_le`: the solutions.
-/

open scoped ContDiff
open Filter MeasureTheory Set Topology
open FurtherNotions.MongeAmpere (contDiff_integral)

namespace SemilinearFlow

/-- **The size of the solutions** of `ν' + l ν = g` where `l` is positive at both ends. -/
theorem exists_integral_sq_le_of_pos {ε : ℝ} (hε : 0 < ε) (M T : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ {l ν : ℝ → ℝ}, Continuous l → (∀ t, -M ≤ l t) → (∀ t, T ≤ |t| → ε ≤ l t) →
      ContDiff ℝ 1 ν → HasCompactSupport ν →
        ∫ t, ν t ^ 2 ≤ K * ∫ t, (deriv ν t + l t * ν t) ^ 2 := by
  set κ := (|M| + ε) * (1 + T ^ 2)
  have hκ : 0 < κ := by positivity
  have hA (t : ℝ) : HasDerivAt (fun t => κ * Real.arctan t) (κ * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul κ
  refine ⟨_, by positivity, fun {l ν} hl hM hT hν hνc => integral_sq_le_of_le_mul_add_deriv
    (A := fun t => κ * Real.arctan t) (M := κ * (Real.pi / 2)) hν hνc hl
    (contDiff_const.mul Real.contDiff_arctan) (one_mul 1) hε (fun t => ?_) fun t => ?_⟩
  · rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan t).le,
      (Real.arctan_lt_pi_div_two t).le⟩) hκ.le
  · rw [(hA t).deriv, one_mul]
    rcases le_or_gt T |t| with ht | ht
    · have h1 : 0 ≤ κ * (1 / (1 + t ^ 2)) := by positivity
      linarith [hT t ht]
    · have h1 : |M| + ε ≤ κ * (1 / (1 + t ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_abs t, abs_nonneg t]
      linarith [hM t, le_abs_self M]

/-- **Solutions with compact support** up to small errors. -/
theorem exists_integral_sub_sq_le {l g : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) {m T : ℝ} (hm : 0 < m)
    (hT : ∀ t, T ≤ t → m ≤ l t) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {δ : ℝ}
    (hδ : 0 < δ) : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ HasCompactSupport r ∧
      ∫ t, (deriv r t + l t * r t - g t) ^ 2 ≤ δ := by
  obtain ⟨hL, hL'⟩ := contDiff_integral hl 0
  set L : ℝ → ℝ := fun t => ∫ x in 0..t, l x with hLdef
  obtain ⟨R, hR0, h0⟩ : ∃ R, T ≤ R ∧ ∀ t, R ≤ |t| → g t = 0 := by
    obtain ⟨R, hR⟩ := hgc.isBounded.subset_ball 0
    refine ⟨max T R, le_max_left _ _, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have h1 := mem_ball_zero_iff.1 (hR h)
    rw [Real.norm_eq_abs] at h1
    exact h1.not_ge ((le_max_right _ _).trans ht)
  have hE : ContDiff ℝ ∞ fun t => Real.exp (L t) * g t := (Real.contDiff_exp.comp hL).mul hg
  obtain ⟨hK, hK'⟩ := contDiff_integral hE (-R)
  set K : ℝ → ℝ := fun t => ∫ x in (-R)..t, Real.exp (L x) * g x
  have hK0 (t : ℝ) (ht : t ≤ -R) : K t = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge ht] at hx
    simp only [h0 x ((le_neg_of_le_neg hx.2).trans (neg_le_abs x)), mul_zero]
  have hK1 (t : ℝ) (ht : R ≤ t) : K t = K R := by
    refine (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hE.continuous.intervalIntegrable _ R)
        (hE.continuous.intervalIntegrable R t)).symm.trans (add_eq_left.2 ?_)
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ht] at hx
    simp only [h0 x (hx.1.trans (le_abs_self x)), mul_zero]
  have hL1 : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (L R)
      ((tendsto_atTop_add_const_right atTop (-R) tendsto_id).const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop R] with t ht
    have h1 : L R + ∫ x in R..t, l x = L t := intervalIntegral.integral_add_adjacent_intervals
      (hl.continuous.intervalIntegrable _ _) (hl.continuous.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_mono_on (μ := volume) ht
      (intervalIntegrable_const (c := m)) (hl.continuous.intervalIntegrable R t)
      fun x hx => hT x (hR0.trans hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
    rw [← h1]
    exact add_le_add_right h2 _
  have hr : ContDiff ℝ ∞ fun t => Real.exp (-L t) * K t := (Real.contDiff_exp.comp hL.neg).mul hK
  have hr' (t : ℝ) : deriv (fun t => Real.exp (-L t) * K t) t + l t * (Real.exp (-L t) * K t) =
      g t := by
    have h1 : HasDerivAt (fun t => Real.exp (-L t) * K t) _ t :=
      (hL.differentiable (by simp) t).hasDerivAt.neg.exp.mul
        (hK.differentiable (by simp) t).hasDerivAt
    rw [h1.deriv, hL', hK']
    have h2 : Real.exp (-L t) * Real.exp (L t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [Pi.neg_apply]
    linear_combination g t * h2
  have hr0 : Tendsto (fun t => Real.exp (-L t) * K t) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL1).mul_const (K R)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop R] with t ht
    rw [hK1 t ht]
    rfl
  set r : ℝ → ℝ := fun t => Real.exp (-L t) * K t with hrdef
  -- the cut-off
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hθ0 (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition x = 0 := by
    rcases not_and_or.1 hx with h | h
    · exact (EventuallyEq.deriv_eq (f := fun _ => 0) (eventually_of_mem
        (Iio_mem_nhds (not_le.1 h)) fun y hy => Real.smoothTransition.zero_of_nonpos
          (le_of_lt hy))).trans (deriv_const x 0)
    · exact (EventuallyEq.deriv_eq (f := fun _ => 1) (eventually_of_mem
        (Ioi_mem_nhds (not_le.1 h)) fun y hy => Real.smoothTransition.one_of_one_le
          (le_of_lt hy))).trans (deriv_const x 1)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hθ.continuous_deriv (by simp)).continuousOn
  have hδ' : 0 < √δ / (|D| + 1) := by positivity
  obtain ⟨n, hn, hnR⟩ : ∃ n, (∀ t, n ≤ t → ‖r t‖ ≤ √δ / (|D| + 1)) ∧ R ≤ n := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Tendsto.eventually_le_const (u := √δ / (|D| + 1))
      (by rwa [norm_zero]) hr0.norm)
    exact ⟨max n R, fun t ht => hn t ((le_max_left _ _).trans ht), le_max_right _ _⟩
  have hχ : ContDiff ℝ ∞ fun t => Real.smoothTransition (n + 1 - t) :=
    hθ.comp (contDiff_const.sub contDiff_id)
  have hχ' (t : ℝ) : deriv (fun t => Real.smoothTransition (n + 1 - t)) t =
      -deriv Real.smoothTransition (n + 1 - t) := deriv_comp_const_sub _ _ _
  refine ⟨fun t => Real.smoothTransition (n + 1 - t) * r t, hχ.mul hr, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := n + 1)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · simp [hrdef, hK0 t (not_le.1 h).le]
    · simp [Real.smoothTransition.zero_of_nonpos (x := n + 1 - t) (by linarith)]
  · have h1 (t : ℝ) : deriv (fun t => Real.smoothTransition (n + 1 - t) * r t) t +
        l t * (Real.smoothTransition (n + 1 - t) * r t) - g t =
          -deriv Real.smoothTransition (n + 1 - t) * r t := by
      have h2 : (Real.smoothTransition (n + 1 - t) - 1) * g t = 0 := by
        rcases le_total t n with h | h
        · rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
        · rw [h0 t (hnR.trans (h.trans (le_abs_self t))), mul_zero]
      rw [deriv_fun_mul (hχ.differentiable (by simp) t) (hr.differentiable (by simp) t), hχ']
      linear_combination h2 + Real.smoothTransition (n + 1 - t) * hr' t
    simp only [h1]
    have h2 : IntegrableOn (fun _ : ℝ => δ) (Icc n (n + 1)) := integrableOn_const (by simp)
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
      (h2.integrable_indicator measurableSet_Icc) (ae_of_all _ fun t => ?_)).trans_eq ?_
    · by_cases ht : t ∈ Icc n (n + 1)
      · rw [indicator_of_mem ht, ← Real.sq_sqrt hδ.le, ← sq_abs, abs_mul, abs_neg]
        refine pow_le_pow_left₀ (by positivity) ((mul_le_mul ((hD _ ⟨by linarith [ht.2],
          by linarith [ht.1]⟩).trans (le_abs_self D)) (hn t ht.1) (abs_nonneg _)
            (abs_nonneg D)).trans ?_) 2
        rw [mul_div_left_comm]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg δ)
          (div_le_one_of_le₀ (by linarith) (by positivity))
      · rw [indicator_of_notMem ht]
        have h3 : n + 1 - t ∉ Icc (0 : ℝ) 1 := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [hθ0 _ h3]
    · rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp

end SemilinearFlow
