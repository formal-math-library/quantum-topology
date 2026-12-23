/-
The reflection principle across the real line and maps of half-discs into the half-plane.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Reflection across the real line

A function that is continuous on an open set and holomorphic off the real line is holomorphic.
Hence a function on the upper half of a symmetric open set that is real on the real line extends
by conjugation, and a non-constant holomorphic map taking the closed upper half-plane near a real
point into the closed upper half-plane, and the point to a real value, has positive derivative
there.

## Main results

* `RealLineReflection.differentiableOn_of_off_line`
* `RealLineReflection.exists_symmetric_extension`
* `RealLineReflection.deriv_pos_of_mapsTo`
-/

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped ComplexConjugate Interval

namespace RealLineReflection

/-- A function continuous on an open set and differentiable off the real line is holomorphic. -/
theorem differentiableOn_of_off_line {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn F U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ F U := by
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  refine ⟨fun z w hzw => ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  -- rectangles whose interior does not meet the line
  have key : ∀ p q : ℂ, Rectangle p q ⊆ U → (0 : ℝ) ∉ Ioo (min p.im q.im) (max p.im q.im) →
      (∫ x : ℝ in p.re..q.re, F (x + p.im * I)) - (∫ x : ℝ in p.re..q.re, F (x + q.im * I)) +
        I • (∫ y : ℝ in p.im..q.im, F (q.re + y * I)) -
        I • (∫ y : ℝ in p.im..q.im, F (p.re + y * I)) = 0 := fun p q hpq h0 => by
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F p q
      (hc.mono hpq) fun x hx => (hd x (hpq ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩)
        fun h => h0 (h ▸ hx.2)).differentiableWithinAt
  by_cases h0 : (0 : ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have h0' : (0 : ℝ) ∈ [[z.im, w.im]] := Ioo_subset_Icc_self h0
    have h1 : Rectangle z ⟨w.re, 0⟩ ⊆ U := fun x hx =>
      hzw ⟨hx.1, uIcc_subset_uIcc left_mem_uIcc h0' hx.2⟩
    have h2 : Rectangle ⟨z.re, 0⟩ w ⊆ U := fun x hx =>
      hzw ⟨hx.1, uIcc_subset_uIcc h0' right_mem_uIcc hx.2⟩
    have e1 := key z ⟨w.re, 0⟩ h1 fun h => by
      rcases le_total z.im 0 with h' | h' <;> simp [h'] at h
    have e2 := key ⟨z.re, 0⟩ w h2 fun h => by
      rcases le_total w.im 0 with h' | h' <;> simp [h'] at h
    simp only at e1 e2
    have hint : ∀ a ∈ [[z.re, w.re]], ∀ b₁ ∈ [[z.im, w.im]], ∀ b₂ ∈ [[z.im, w.im]],
        IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume b₁ b₂ := fun a ha b₁ h₁ b₂ h₂ =>
      ContinuousOn.intervalIntegrable <| hc.comp (by fun_prop) fun y hy =>
        hzw ⟨by simpa using ha, by simpa using uIcc_subset_uIcc h₁ h₂ hy⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint w.re right_mem_uIcc z.im left_mem_uIcc 0 h0')
        (hint w.re right_mem_uIcc 0 h0' w.im right_mem_uIcc),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint z.re left_mem_uIcc z.im left_mem_uIcc 0 h0')
        (hint z.re left_mem_uIcc 0 h0' w.im right_mem_uIcc), smul_add, smul_add]
    linear_combination e1 + e2
  · exact key z w hzw h0

/-- A function on the closed upper half of a symmetric open set, holomorphic above the real line
and real on it, extends to a holomorphic function commuting with conjugation. -/
theorem exists_symmetric_extension {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsym : ∀ z ∈ U, conj z ∈ U) (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (hr : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ U, F (conj z) = conj (F z) := by
  classical
  let F : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else conj (f (conj z))
  have hup : ∀ z : ℂ, 0 ≤ z.im → F z = f z := fun z h => if_pos h
  have hdown : ∀ z ∈ U, z.im ≤ 0 → F z = conj (f (conj z)) := fun z hz h => by
    rcases h.lt_or_eq with h' | h'
    · exact if_neg (not_le.2 h')
    · rw [hup z h'.ge, conj_eq_iff_im.2 h', conj_eq_iff_im.2 (hr z hz h')]
  refine ⟨F, differentiableOn_of_off_line hU (fun z hz => ?_) fun z hz hne => ?_,
    fun z hz => hup z hz.2, fun z hz => ?_⟩
  · have hcov : (U ∩ {z : ℂ | 0 ≤ z.im}) ∪ (U ∩ {z : ℂ | z.im ≤ 0}) = U := by
      rw [← inter_union_distrib_left]
      exact inter_eq_left.2 fun x _ => le_total 0 x.im
    rw [← hcov, continuousWithinAt_union]
    constructor
    · by_cases h : 0 ≤ z.im
      · exact (hc z ⟨hz, h⟩).congr (fun x hx => hup x hx.2) (hup z h)
      · exact continuousWithinAt_of_notMem_closure fun h' => h
          (closure_minimal inter_subset_right (isClosed_le continuous_const continuous_im) h')
    · by_cases h : z.im ≤ 0
      · have hm : MapsTo conj (U ∩ {z : ℂ | z.im ≤ 0}) (U ∩ {z : ℂ | 0 ≤ z.im}) :=
          fun x hx => ⟨hsym x hx.1, by simpa using hx.2⟩
        exact ((continuous_conj.continuousAt.comp_continuousWithinAt
          ((hc _ (hm ⟨hz, h⟩)).comp continuous_conj.continuousWithinAt hm))).congr
          (fun x hx => hdown x hx.1 hx.2) (hdown z hz h)
      · exact continuousWithinAt_of_notMem_closure fun h' => h
          (closure_minimal inter_subset_right (isClosed_le continuous_im continuous_const) h')
  · rcases lt_or_gt_of_ne hne with h | h
    · have h1 := (hd (conj z) (hsym z hz) (by simpa using h)).conj_conj
      simp only [conj_conj] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h),
        hU.mem_nhds hz] with x hx hxU
      exact hdown x hxU hx.le
    · refine (hd z hz h).congr_of_eventuallyEq ?_
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact hup x hx.le
  · rcases le_total 0 z.im with h | h
    · rw [hdown _ (hsym z hz) (by simpa using h), hup z h, conj_conj]
    · rw [hup _ (by simpa using h), hdown z hz h, conj_conj]

/-- A holomorphic function that takes the closed upper half-plane near a real point into the
closed upper half-plane and the point to a real value is locally constant or has positive
derivative at the point. -/
theorem deriv_pos_of_mapsTo {F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F x)
    (h0 : (F x).im = 0) (hup : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → 0 ≤ (F z).im)
    (hne : ¬ ∀ᶠ z in 𝓝 (x : ℂ), F z = F x) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt F c x := by
  have hG : AnalyticAt ℂ (fun z => F z - F x) x := hF.sub analyticAt_const
  have htop : analyticOrderAt (fun z => F z - F x) x ≠ ⊤ := fun h => hne <| by
    filter_upwards [analyticOrderAt_eq_top.1 h] with z hz
    exact sub_eq_zero.1 hz
  obtain ⟨g, hg, hg0, hfg⟩ := hG.analyticOrderAt_ne_top.1 htop
  set n := analyticOrderNatAt (fun z => F z - F x) (x : ℂ)
  have hn : n ≠ 0 := fun h => hg0 <| by
    have := hfg.self_of_nhds
    simp only [sub_self, h, pow_zero, one_smul] at this
    exact this.symm
  set R : ℝ := ‖g x‖
  set φ : ℝ := (g x).arg
  -- the leading coefficient takes the directions of the half-plane into the half-plane
  have key : ∀ θ : ℝ, θ ∈ Icc 0 Real.pi → 0 ≤ Real.sin (n * θ + φ) := fun θ hθ => by
    have hcd : ContinuousAt (fun s : ℝ => (x : ℂ) + s * exp (θ * I)) 0 := by fun_prop
    have ht : Tendsto (fun s : ℝ => (x : ℂ) + s * exp (θ * I)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have := hcd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hlim : Tendsto (fun s : ℝ => (exp (θ * I) ^ n * g (x + s * exp (θ * I))).im) (𝓝[>] 0)
        (𝓝 (exp (θ * I) ^ n * g x).im) :=
      continuous_im.continuousAt.tendsto.comp ((hg.continuousAt.tendsto.comp ht).const_mul _)
    have h1 : 0 ≤ (exp (θ * I) ^ n * g x).im := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [ht.eventually hfg, ht.eventually hup, self_mem_nhdsWithin]
        with s hs hs' (hspos : 0 < s)
      have him : 0 ≤ ((x : ℂ) + s * exp (θ * I)).im := by
        simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
        exact mul_nonneg hspos.le (Real.sin_nonneg_of_mem_Icc hθ)
      have h2 := hs' him
      have h3 : F (x + s * exp (θ * I)) =
          F x + ((s ^ n : ℝ) : ℂ) * (exp (θ * I) ^ n * g (x + s * exp (θ * I))) := by
        rw [smul_eq_mul, add_sub_cancel_left, mul_pow] at hs
        push_cast
        linear_combination hs
      rw [h3, add_im, h0, zero_add, im_ofReal_mul] at h2
      exact nonneg_of_mul_nonneg_right h2 (pow_pos hspos n)
    have h4 : exp (θ * I) ^ n * g x = (R : ℂ) * exp ((n * θ + φ : ℝ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (g x)]
      rw [← exp_nat_mul, mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    rw [h4, im_ofReal_mul, exp_ofReal_mul_I_im] at h1
    exact nonneg_of_mul_nonneg_right h1 (norm_pos_iff.2 hg0)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφ : φ = 0 := by
    have h0φ : 0 ≤ φ := by
      by_contra h
      have h1 := key 0 ⟨le_rfl, Real.pi_pos.le⟩
      rw [mul_zero, zero_add] at h1
      linarith [Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 h) (neg_pi_lt_arg _)]
    by_contra h
    have hpos : 0 < φ := lt_of_le_of_ne h0φ fun e => h e.symm
    have hle : φ ≤ Real.pi := arg_le_pi _
    have h1 := key ((Real.pi - φ / 2) / n) ⟨div_nonneg (by linarith) hnpos.le, by
      rw [div_le_iff₀ hnpos]; nlinarith [Real.pi_pos]⟩
    rw [mul_div_cancel₀ _ hnpos.ne', show Real.pi - φ / 2 + φ = φ / 2 + Real.pi by ring,
      Real.sin_add_pi] at h1
    have := Real.sin_pos_of_pos_of_lt_pi (half_pos hpos) (by linarith)
    linarith
  have hn2 : n = 1 := by
    by_contra h
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast show 2 ≤ n by omega
    have h1 := key (3 * Real.pi / 2 / n) ⟨by positivity, by
      rw [div_le_iff₀ hnpos]; nlinarith [Real.pi_pos]⟩
    rw [mul_div_cancel₀ _ hnpos.ne', hφ, add_zero,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two] at h1
    linarith
  refine ⟨R, norm_pos_iff.2 hg0, ?_⟩
  have hR : (R : ℂ) = g x := by
    have := norm_mul_exp_arg_mul_I (g x)
    rwa [show (g x).arg = 0 from hφ, ofReal_zero, zero_mul, exp_zero, mul_one] at this
  rw [hR]
  have h5 : HasDerivAt (fun z => (z - (x : ℂ)) * g z + F x) (g x) x := by
    have := (((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).mul hg.differentiableAt.hasDerivAt).add_const
      (F x)
    simpa using this
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [hfg] with z hz
  rw [hn2, pow_one, smul_eq_mul] at hz
  linear_combination hz

end RealLineReflection
