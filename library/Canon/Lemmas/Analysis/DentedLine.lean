import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The real line with a half-circle above the origin

For a function which is holomorphic near the real line except at the origin, the integral along a
parallel line above the real one is the integral along the real line in which the origin is
bypassed by a half-circle in the upper half-plane.

## Main results

* `Complex.exists_hasDerivAt_of_punctured_strip`: a primitive on the strip without the lower half
  of the imaginary axis.
* `Complex.integral_line_eq_dentedLine`
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real Interval

namespace Complex

/-- A function which is holomorphic on a horizontal strip except at the origin has a primitive on
the strip without the lower half of the imaginary axis. -/
theorem exists_hasDerivAt_of_punctured_strip {f : ℂ → ℂ} {m : ℝ}
    (hf : ∀ w : ℂ, |w.im| < m → w ≠ 0 → DifferentiableAt ℂ f w) :
    ∃ F : ℂ → ℂ, ∀ w : ℂ, |w.im| < m → 0 < w.im ∨ w.re ≠ 0 → HasDerivAt F (f w) w := by
  rcases le_or_gt m 0 with hm | hm
  · exact ⟨0, fun w hw _ => absurd hw (by linarith [abs_nonneg w.im])⟩
  have hconv : Convex ℝ {w : ℂ | |w.im| < m} := by
    have : {w : ℂ | |w.im| < m} = {w : ℂ | -m < w.im} ∩ {w : ℂ | w.im < m} := by
      ext w
      simp [abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hopen : IsOpen {w : ℂ | |w.im| < m} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  -- the three convex parts
  have key : ∀ H : Set ℂ, IsOpen H → Convex ℝ H → (0 : ℂ) ∉ H →
      ∃ g : ℂ → ℂ, ∀ w ∈ {w : ℂ | |w.im| < m} ∩ H, HasDerivAt g (f w) w := fun H ho hc h0 => by
    obtain ⟨g, hg⟩ := (hconv.inter hc).exists_forall_hasDerivWithinAt (f := f) fun w hw =>
      (hf w hw.1 fun h => h0 (h ▸ hw.2)).differentiableWithinAt
    exact ⟨g, fun w hw => (hg w hw).hasDerivAt ((hopen.inter ho).mem_nhds hw)⟩
  have oU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have oL : IsOpen {w : ℂ | w.re < 0} := isOpen_lt continuous_re continuous_const
  have oR : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  obtain ⟨U, hU⟩ := key _ oU (convex_halfSpace_im_gt 0) (by simp)
  obtain ⟨L, hL⟩ := key _ oL (convex_halfSpace_re_lt 0) (by simp)
  obtain ⟨R, hR⟩ := key _ oR (convex_halfSpace_re_gt 0) (by simp)
  -- the primitives differ by constants on the overlaps
  have glue : ∀ (H : Set ℂ) (g : ℂ → ℂ), IsOpen H → Convex ℝ H →
      (∀ w ∈ {w : ℂ | |w.im| < m} ∩ H, HasDerivAt g (f w) w) →
      ∃ a : ℂ, ∀ w ∈ {w : ℂ | |w.im| < m} ∩ H, 0 < w.im → U w = g w + a :=
    fun H g ho hc hg => by
    obtain ⟨a, ha⟩ := ((hopen.inter ho).inter oU).exists_eq_add_of_deriv_eq
      (((hconv.inter hc).inter (convex_halfSpace_im_gt 0)).isPreconnected)
      (f := U) (g := g) (fun w hw => (hU w ⟨hw.1.1, hw.2⟩).differentiableAt.differentiableWithinAt)
      (fun w hw => (hg w hw.1).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [(hU w ⟨hw.1.1, hw.2⟩).deriv, (hg w hw.1).deriv])
    exact ⟨a, fun w hw h => ha ⟨hw, h⟩⟩
  obtain ⟨l, hl⟩ := glue _ L oL (convex_halfSpace_re_lt 0) hL
  obtain ⟨r, hr⟩ := glue _ R oR (convex_halfSpace_re_gt 0) hR
  refine ⟨fun w => if 0 < w.im then U w else if w.re < 0 then L w + l else R w + r,
    fun w hw h => ?_⟩
  rcases h with h | h
  · refine (hU w ⟨hw, h⟩).congr_of_eventuallyEq ?_
    filter_upwards [oU.mem_nhds h] with v hv using if_pos hv
  rcases lt_or_gt_of_ne h with h | h
  · refine ((hL w ⟨hw, h⟩).add_const l).congr_of_eventuallyEq ?_
    filter_upwards [(hopen.inter oL).mem_nhds ⟨hw, h⟩] with v hv
    by_cases h' : 0 < v.im
    · rw [if_pos h', hl v hv h']
    · rw [if_neg h', if_pos (show v.re < 0 from hv.2)]
  · refine ((hR w ⟨hw, h⟩).add_const r).congr_of_eventuallyEq ?_
    filter_upwards [(hopen.inter oR).mem_nhds ⟨hw, h⟩] with v hv
    by_cases h' : 0 < v.im
    · rw [if_pos h', hr v hv h']
    · rw [if_neg h', if_neg (not_lt.2 (show 0 < v.re from hv.2).le)]

/-- **A half-circle in place of a parallel line.** Let `f` be holomorphic for `|Im w| < m` except
at the origin, and let it tend to zero on far vertical segments. Then its integral along the line
`Im w = c`, `0 < c < m`, is the integral along the real line in which the origin is bypassed by the
half-circle of radius `r < m` in the upper half-plane. -/
theorem integral_line_eq_dentedLine {f : ℂ → ℂ} {m c r : ℝ} (hc : 0 < c) (hcm : c < m)
    (hr : 0 < r) (hrm : r < m) (hf : ∀ w : ℂ, |w.im| < m → w ≠ 0 → DifferentiableAt ℂ f w)
    (hfc : Integrable fun t : ℝ => f (t + c * I))
    (hfl : IntegrableOn (fun t : ℝ => f t) (Iic (-r)))
    (hfr : IntegrableOn (fun t : ℝ => f t) (Ioi r)) {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbd : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc 0 c, ‖f (R + y * I)‖ ≤ B R ∧ ‖f (-R + y * I)‖ ≤ B R) :
    ∫ t : ℝ, f (t + c * I) = (∫ t : ℝ in Iic (-r), f t) +
      (∫ θ : ℝ in π..0, f (circleMap 0 r θ) * (circleMap 0 r θ * I)) + ∫ t : ℝ in Ioi r, f t := by
  obtain ⟨F, hF⟩ := exists_hasDerivAt_of_punctured_strip hf
  -- the fundamental theorem of calculus along a path off the lower half-axis
  have ftc : ∀ (γ γ' : ℝ → ℂ) (a b : ℝ), (∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t) →
      ContinuousOn γ' [[a, b]] → (∀ t ∈ [[a, b]], |(γ t).im| < m) →
      (∀ t ∈ [[a, b]], 0 < (γ t).im ∨ (γ t).re ≠ 0) →
      ∫ t in a..b, f (γ t) * γ' t = F (γ b) - F (γ a) := fun γ γ' a b h1 h2 h3 h4 => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (γ t))
      (fun t ht => (hF _ (h3 t ht) (h4 t ht)).scomp_of_eq t (h1 t ht) rfl |>.congr_deriv ?_) ?_
    · simp [mul_comm]
    · refine (ContinuousOn.mul (fun t ht => ?_) h2).intervalIntegrable
      refine (ContinuousAt.comp (g := f) (hf _ (h3 t ht) fun h0 => ?_).continuousAt
        (h1 t ht).continuousAt).continuousWithinAt
      have := h4 t ht
      simp [h0] at this
  have real : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hm : (0 : ℝ) < m := hr.trans hrm
  have arc : ∫ θ : ℝ in π..0, f (circleMap 0 r θ) * (circleMap 0 r θ * I) = F r - F (-r) := by
    have him : ∀ θ : ℝ, (circleMap 0 r θ).im = r * Real.sin θ := fun θ => by simp [circleMap]
    have hre : ∀ θ : ℝ, (circleMap 0 r θ).re = r * Real.cos θ := fun θ => by simp [circleMap]
    rw [ftc (circleMap 0 r) (fun θ => circleMap 0 r θ * I) π 0
      (fun θ _ => hasDerivAt_circleMap 0 r θ) (by fun_prop) (fun θ _ => ?_) fun θ hθ => ?_]
    · simp [circleMap]
    · rw [him, abs_mul, abs_of_pos hr]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)) hrm
    · rw [uIcc_of_ge Real.pi_pos.le] at hθ
      rw [him, hre]
      rcases (Real.sin_nonneg_of_mem_Icc hθ).eq_or_lt with h | h
      · refine Or.inr (mul_ne_zero hr.ne' fun h' => ?_)
        have := Real.sin_sq_add_cos_sq θ
        rw [← h, h'] at this
        norm_num at this
      · exact Or.inl (mul_pos hr h)
  have side : ∀ a b : ℝ, 0 ∉ [[a, b]] → ∫ t : ℝ in a..b, f t = F b - F a := fun a b h => by
    have := ftc (fun t => t) (fun _ => 1) a b (fun t _ => real t) continuousOn_const
      (fun t _ => by simpa using hm) fun t ht => Or.inr fun h0 => h (by simp_all)
    simpa using this
  have line : ∀ R : ℝ, ∫ t : ℝ in -R..R, f (t + c * I) = F (R + c * I) - F (-R + c * I) :=
    fun R => by
    have := ftc (fun t => t + c * I) (fun _ => 1) (-R) R (fun t _ => (real t).add_const _)
      continuousOn_const (fun t _ => by simpa [abs_of_pos hc] using hcm)
      fun t _ => Or.inl (by simpa using hc)
    simpa using this
  have wall : ∀ x : ℝ, x ≠ 0 → ∀ K : ℝ, (∀ y ∈ Icc 0 c, ‖f (x + y * I)‖ ≤ K) →
      ‖F (x + c * I) - F x‖ ≤ K * c := fun x hx K hK => by
    have h := ftc (fun y => x + y * I) (fun _ => I) 0 c
      (fun y _ => by simpa using ((real y).mul_const I).const_add (x : ℂ)) continuousOn_const
      (fun y hy => ?_) fun y _ => Or.inr (by simpa using hx)
    · rw [ofReal_zero, zero_mul, add_zero] at h
      rw [← h]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun y hy => ?_).trans
        (by rw [sub_zero, abs_of_pos hc])
      rw [norm_mul, norm_I, mul_one]
      rw [uIoc_of_le hc.le] at hy
      exact hK y ⟨hy.1.le, hy.2⟩
    · rw [uIcc_of_le hc.le] at hy
      simpa [abs_of_nonneg hy.1] using hy.2.trans_lt hcm
  -- the two contours differ by the walls at the ends
  have lim : Tendsto (fun R : ℝ => (F (R + c * I) - F R) - (F (-R + c * I) - F (-R))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => B R * c + B R * c) ?_
      (by simpa using (hB.mul_const c).add (hB.mul_const c))
    filter_upwards [hbd, eventually_gt_atTop 0] with R h h0
    refine (norm_sub_le _ _).trans (add_le_add (wall R h0.ne' _ fun y hy => (h y hy).1) ?_)
    have := wall (-R) (neg_ne_zero.2 h0.ne') _ fun y hy => by
      rw [ofReal_neg]
      exact (h y hy).2
    rwa [ofReal_neg] at this
  have h1 := (intervalIntegral_tendsto_integral_Iic (-r) hfl tendsto_neg_atTop_atBot).add_const
    (F r - F (-r)) |>.add (intervalIntegral_tendsto_integral_Ioi r hfr tendsto_id)
  have h2 := intervalIntegral_tendsto_integral hfc tendsto_neg_atTop_atBot tendsto_id
  rw [arc]
  refine sub_eq_zero.1 (tendsto_nhds_unique (h2.sub h1) (lim.congr' ?_))
  filter_upwards [eventually_gt_atTop r] with R hR
  simp only [id]
  rw [line, side, side]
  · push_cast
    ring
  · rw [uIcc_of_le hR.le]
    exact fun h => absurd h.1 (not_le.2 hr)
  · rw [uIcc_of_le (by linarith)]
    exact fun h => absurd h.2 (by linarith)

end Complex

end
