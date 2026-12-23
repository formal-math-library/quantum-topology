/-
The profiles of the standard returning arcs.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Profiles of the standard returning arcs

For the times in `(π, 2π)` and a small number `δ`:

* `Aarhus.Closure.bump`: the depth profile, `0` near the ends and `1` away from them.
* `Aarhus.Closure.level c`: the depth profile at the level `c`, slowly increasing in the middle.
* `Aarhus.Closure.swing`: the horizontal profile, rising from `0` to `1` and falling back.
* `Aarhus.Closure.rise h`: the height, falling below `0`, rising above `h` while the swing is `1`,
  and falling to `h`. The pair of swing and height is an embedded curve.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff Real

noncomputable section

namespace Aarhus.Closure

/-- The depth profile: `0` near the two ends of `(π, 2π)`, `1` in the middle. -/
def bump (δ t : ℝ) : ℝ :=
  smoothStep (π + δ / 4) (π + δ / 2) t * (1 - smoothStep (2 * π - δ / 2) (2 * π - δ / 4) t)

/-- The depth profile at the level `c`. -/
def level (δ c t : ℝ) : ℝ :=
  bump δ t * (c + (t - π) / (4 * π))

/-- The horizontal profile. -/
def swing (δ t : ℝ) : ℝ :=
  smoothStep (π + 2 * δ) (π + 3 * δ) t * (1 - smoothStep (2 * π - 3 * δ) (2 * π - 2 * δ) t)

/-- The affine height of the middle of the standard arc. -/
def climb (h δ t : ℝ) : ℝ :=
  -2 * δ + (h + 4 * δ) / (π - 6 * δ) * (t - (π + 3 * δ))

/-- The switch from the lower straight piece to the middle one. -/
def lowSwitch (δ t : ℝ) : ℝ :=
  smoothStep (π + 2 * δ + δ / 4) (π + 2 * δ + 3 * δ / 4) t

/-- The switch from the middle piece to the upper straight one. -/
def highSwitch (δ t : ℝ) : ℝ :=
  smoothStep (2 * π - 2 * δ - 3 * δ / 4) (2 * π - 2 * δ - δ / 4) t

/-- The height of the standard arc. -/
def rise (h δ t : ℝ) : ℝ :=
  (1 - highSwitch δ t) * ((1 - lowSwitch δ t) * (π - t) + lowSwitch δ t * climb h δ t) +
    highSwitch δ t * (h + 2 * π - t)

theorem contDiff_bump (δ : ℝ) : ContDiff ℝ ∞ (bump δ) :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

theorem contDiff_level (δ c : ℝ) : ContDiff ℝ ∞ (level δ c) :=
  (contDiff_bump δ).mul (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _))

theorem contDiff_swing (δ : ℝ) : ContDiff ℝ ∞ (swing δ) :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

theorem contDiff_climb (h δ : ℝ) : ContDiff ℝ ∞ (climb h δ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem contDiff_rise (h δ : ℝ) : ContDiff ℝ ∞ (rise h δ) :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul
    (((contDiff_const.sub (contDiff_smoothStep _ _)).mul (contDiff_const.sub contDiff_id)).add
      ((contDiff_smoothStep _ _).mul (contDiff_climb h δ)))).add
    ((contDiff_smoothStep _ _).mul (contDiff_const.sub contDiff_id))

variable {h δ t : ℝ}

theorem bump_mem (δ t : ℝ) : bump δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _)),
    mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))⟩

theorem bump_eq_one (hδ : 0 < δ) (h1 : π + δ / 2 ≤ t) (h2 : t ≤ 2 * π - δ / 2) :
    bump δ t = 1 := by
  rw [bump, smoothStep_of_ge (by linarith) h1, smoothStep_of_le (by linarith) h2]
  ring

theorem bump_eq_zero (hδ : 0 < δ) (h' : t ≤ π + δ / 4 ∨ 2 * π - δ / 4 ≤ t) : bump δ t = 0 := by
  rcases h' with h' | h'
  · rw [bump, smoothStep_of_le (by linarith) h', zero_mul]
  · rw [bump, smoothStep_of_ge (a := 2 * π - δ / 2) (by linarith) h', sub_self, mul_zero]

theorem level_eq_zero (hδ : 0 < δ) (c : ℝ) (h' : t ≤ π + δ / 4 ∨ 2 * π - δ / 4 ≤ t) :
    level δ c t = 0 := by
  rw [level, bump_eq_zero hδ h', zero_mul]

/-- The five pieces of the standard arc. -/
theorem swing_cases (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) (t : ℝ) :
    (t ≤ π + 2 * δ ∧ swing δ t = 0) ∨
    (t ∈ Ioo (π + 2 * δ) (π + 3 * δ) ∧ swing δ t ∈ Ioo 0 1) ∨
    (t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ) ∧ swing δ t = 1) ∨
    (t ∈ Ioo (2 * π - 3 * δ) (2 * π - 2 * δ) ∧ swing δ t ∈ Ioo 0 1) ∨
    (2 * π - 2 * δ ≤ t ∧ swing δ t = 0) := by
  have hab : π + 2 * δ < π + 3 * δ := by linarith
  have hcd : 2 * π - 3 * δ < 2 * π - 2 * δ := by linarith
  rcases le_or_gt t (π + 2 * δ) with h1 | h1
  · exact Or.inl ⟨h1, by rw [swing, smoothStep_of_le hab h1, zero_mul]⟩
  rcases lt_or_ge t (π + 3 * δ) with h2 | h2
  · refine Or.inr (Or.inl ⟨⟨h1, h2⟩, ?_⟩)
    have hpos := strictMonoOn_smoothStep hab (left_mem_Icc.2 hab.le) ⟨h1.le, h2.le⟩ h1
    have hlt := strictMonoOn_smoothStep hab ⟨h1.le, h2.le⟩ (right_mem_Icc.2 hab.le) h2
    rw [smoothStep_of_le hab le_rfl] at hpos
    rw [smoothStep_of_ge hab le_rfl] at hlt
    rw [swing, smoothStep_of_le hcd (by linarith), sub_zero, mul_one]
    exact ⟨hpos, hlt⟩
  rcases le_or_gt t (2 * π - 3 * δ) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h2, h3⟩, by
      rw [swing, smoothStep_of_ge hab h2, smoothStep_of_le hcd h3]; ring⟩))
  rcases lt_or_ge t (2 * π - 2 * δ) with h4 | h4
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h3, h4⟩, ?_⟩)))
    have hpos := strictMonoOn_smoothStep hcd (left_mem_Icc.2 hcd.le) ⟨h3.le, h4.le⟩ h3
    have hlt := strictMonoOn_smoothStep hcd ⟨h3.le, h4.le⟩ (right_mem_Icc.2 hcd.le) h4
    rw [smoothStep_of_le hcd le_rfl] at hpos
    rw [smoothStep_of_ge hcd le_rfl] at hlt
    rw [swing, smoothStep_of_ge hab h2, one_mul]
    exact ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, by
      rw [swing, smoothStep_of_ge hcd h4, sub_self, mul_zero]⟩)))

theorem swing_mem (δ t : ℝ) : swing δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _)),
    mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))⟩

theorem swing_eq_zero (hδ : 0 < δ) (h' : t ≤ π + 2 * δ ∨ 2 * π - 2 * δ ≤ t) :
    swing δ t = 0 := by
  rcases h' with h' | h'
  · rw [swing, smoothStep_of_le (by linarith) h', zero_mul]
  · rw [swing, smoothStep_of_ge (a := 2 * π - 3 * δ) (by linarith) h', sub_self, mul_zero]

theorem rise_low (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) (h' : t ≤ π + 2 * δ + δ / 4) :
    rise h δ t = π - t := by
  rw [rise, highSwitch, lowSwitch, smoothStep_of_le (by linarith) h',
    smoothStep_of_le (by linarith) (by linarith)]
  ring

theorem rise_high (hδ : 0 < δ) (h' : 2 * π - 2 * δ - δ / 4 ≤ t) :
    rise h δ t = h + 2 * π - t := by
  rw [rise, highSwitch, smoothStep_of_ge (by linarith) h']
  ring

theorem rise_middle (hδ : 0 < δ) (h1 : π + 2 * δ + 3 * δ / 4 ≤ t)
    (h2 : t ≤ 2 * π - 2 * δ - 3 * δ / 4) : rise h δ t = climb h δ t := by
  rw [rise, highSwitch, lowSwitch, smoothStep_of_ge (by linarith) h1,
    smoothStep_of_le (by linarith) h2]
  ring

/-- The rise stays below `-δ` until the middle piece. -/
theorem rise_lt (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) (h1 : π + δ < t)
    (h2 : t < π + 3 * δ) : rise h δ t < -δ := by
  rcases le_or_gt t (π + 2 * δ + δ / 4) with h' | h'
  · rw [rise_low hδ hδπ h']
    linarith
  have hs0 := smoothStep_nonneg (π + 2 * δ + δ / 4) (π + 2 * δ + 3 * δ / 4) t
  have hs1 := smoothStep_le_one (π + 2 * δ + δ / 4) (π + 2 * δ + 3 * δ / 4) t
  have hc : climb h δ t ≤ -2 * δ := by
    have : (h + 4 * δ) / (π - 6 * δ) * (t - (π + 3 * δ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by linarith)) (by linarith)
    unfold climb
    linarith
  rw [rise, highSwitch, smoothStep_of_le (by linarith) (by linarith), lowSwitch]
  nlinarith [mul_le_mul_of_nonneg_left hc hs0,
    mul_le_mul_of_nonneg_left (show π - t ≤ -2 * δ by linarith) (sub_nonneg.2 hs1)]

/-- After the middle piece the rise stays above `h + δ`. -/
theorem lt_rise (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) (h1 : 2 * π - 3 * δ < t)
    (h2 : t < 2 * π - δ) : h + δ < rise h δ t := by
  rcases le_or_gt (2 * π - 2 * δ - δ / 4) t with h' | h'
  · rw [rise_high hδ h']
    linarith
  have hs0 := smoothStep_nonneg (2 * π - 2 * δ - 3 * δ / 4) (2 * π - 2 * δ - δ / 4) t
  have hs1 := smoothStep_le_one (2 * π - 2 * δ - 3 * δ / 4) (2 * π - 2 * δ - δ / 4) t
  have hc : h + 2 * δ ≤ climb h δ t := by
    have hpos : 0 < π - 6 * δ := by linarith
    have : (h + 4 * δ) / (π - 6 * δ) * (π - 6 * δ) ≤
        (h + 4 * δ) / (π - 6 * δ) * (t - (π + 3 * δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hpos.le)
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    unfold climb
    linarith
  rw [rise, lowSwitch, smoothStep_of_ge (by linarith) (by linarith), highSwitch]
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hs1),
    mul_le_mul_of_nonneg_left (show h + 2 * δ ≤ h + 2 * π - t by linarith) hs0]

/-- Where the height of the standard arc lies in `[0, h]` the swing is `1`. -/
theorem swing_eq_one_of_rise (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π)
    (ht : t ∈ Ioo π (2 * π)) (hr : rise h δ t ∈ Icc 0 h) :
    t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ) := by
  refine ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩
  · rcases le_or_gt t (π + δ) with h2 | h2
    · rw [rise_low hδ hδπ (by linarith)] at hr
      linarith [hr.1, ht.1]
    · linarith [hr.1, rise_lt hh hδ hδπ h2 h1]
  · rcases le_or_gt (2 * π - δ) t with h2 | h2
    · rw [rise_high hδ (by linarith)] at hr
      linarith [hr.2, ht.2]
    · linarith [hr.2, lt_rise hh hδ hδπ h1 h2]

/-- A height with the monotone pieces of the rise makes an injective curve with the swing. -/
theorem eq_of_swing_of_monotone (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) {f : ℝ → ℝ} (hh : 0 < h)
    (hlo : StrictAntiOn f (Ioc π (π + 2 * δ)))
    (hmid : StrictMonoOn f (Icc (π + 3 * δ) (2 * π - 3 * δ)))
    (hhi : StrictAntiOn f (Ico (2 * π - 2 * δ) (2 * π)))
    (hneg : ∀ t ∈ Ioc π (π + 3 * δ), f t < 0)
    (hbig : ∀ t ∈ Ico (2 * π - 3 * δ) (2 * π), h < f t) {s : ℝ}
    (hs : s ∈ Ioo π (2 * π)) (ht : t ∈ Ioo π (2 * π)) (hw : swing δ s = swing δ t)
    (hr : f s = f t) : s = t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs hw.symm hr.symm (le_of_not_ge hst)).symm
  have hab : π + 2 * δ < π + 3 * δ := by linarith
  have hcd : 2 * π - 3 * δ < 2 * π - 2 * δ := by linarith
  rcases swing_cases hδ hδπ s with ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, ea⟩ <;>
    rcases swing_cases hδ hδπ t with ⟨b, eb⟩ | ⟨b, eb⟩ | ⟨b, eb⟩ | ⟨b, eb⟩ | ⟨b, eb⟩
  case inl.inl => exact hlo.injOn ⟨hs.1, a⟩ ⟨ht.1, b⟩ hr
  case inl.inr.inr.inr.inr =>
    linarith [hneg s ⟨hs.1, by linarith⟩, hbig t ⟨by linarith, ht.2⟩]
  case inr.inl.inr.inl =>
    rw [swing, swing, smoothStep_of_le hcd (by linarith [a.2]),
      smoothStep_of_le hcd (by linarith [b.2]), sub_zero, mul_one, mul_one] at hw
    exact (strictMonoOn_smoothStep hab).injOn (Ioo_subset_Icc_self a) (Ioo_subset_Icc_self b) hw
  case inr.inl.inr.inr.inr.inl =>
    linarith [hneg s ⟨hs.1, a.2.le⟩, hbig t ⟨b.1.le, ht.2⟩]
  case inr.inr.inl.inr.inr.inl => exact hmid.injOn a b hr
  case inr.inr.inr.inl.inr.inr.inr.inl =>
    rw [swing, swing, smoothStep_of_ge hab (by linarith [a.1]),
      smoothStep_of_ge hab (by linarith [b.1]), one_mul, one_mul, sub_right_inj] at hw
    exact (strictMonoOn_smoothStep hcd).injOn (Ioo_subset_Icc_self a) (Ioo_subset_Icc_self b) hw
  case inr.inr.inr.inr.inr.inr.inr.inr => exact hhi.injOn ⟨a, hs.2⟩ ⟨b, ht.2⟩ hr
  all_goals
    first
      | (exfalso; linarith [hst, a.1, a.2, b.1, b.2])
      | (exfalso; linarith [ea.1, ea.2, eb])
      | (exfalso; linarith [ea, eb.1, eb.2])
      | (exfalso; linarith [ea, eb])

/-- The monotone pieces of the rise. -/
theorem deriv_rise (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) :
    (t ≤ π + 2 * δ → deriv (rise h δ) t < 0) ∧
      (t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ) → 0 < deriv (rise h δ) t) ∧
      (2 * π - 2 * δ ≤ t → deriv (rise h δ) t < 0) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have he : rise h δ =ᶠ[𝓝 t] fun s => π - s := by
      filter_upwards [eventually_lt_nhds (show t < π + 2 * δ + δ / 4 by linarith)] with s hs
      exact rise_low hδ hδπ hs.le
    rw [he.deriv_eq]
    simp
  · have he : rise h δ =ᶠ[𝓝 t] climb h δ := by
      filter_upwards [Ioo_mem_nhds (show π + 2 * δ + 3 * δ / 4 < t by linarith [a.1])
        (show t < 2 * π - 2 * δ - 3 * δ / 4 by linarith [a.2])] with s hs
      exact rise_middle hδ hs.1.le hs.2.le
    have hd : HasDerivAt (climb h δ) ((h + 4 * δ) / (π - 6 * δ)) t :=
      ((((hasDerivAt_id' t).sub_const (π + 3 * δ)).const_mul _).congr_deriv
        (mul_one _)).const_add _
    rw [he.deriv_eq, hd.deriv]
    exact div_pos (by linarith) (by linarith)
  · have he : rise h δ =ᶠ[𝓝 t] fun s => h + 2 * π - s := by
      filter_upwards [eventually_gt_nhds (show 2 * π - 2 * δ - δ / 4 < t by linarith)] with s hs
      exact rise_high hδ hs.le
    rw [he.deriv_eq]
    simp

/-- The rise is below the box until the middle piece. -/
theorem rise_neg (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) (ht : t ∈ Ioc π (π + 3 * δ)) :
    rise h δ t < 0 := by
  rcases le_or_gt t (π + δ) with h2 | h2
  · rw [rise_low hδ hδπ (by linarith)]
    linarith [ht.1]
  rcases ht.2.eq_or_lt with rfl | h3
  · rw [rise_middle hδ (by linarith) (by linarith), climb]
    linarith
  · linarith [rise_lt hh hδ hδπ h2 h3]

/-- The rise is above the box after the middle piece. -/
theorem rise_gt (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π)
    (ht : t ∈ Ico (2 * π - 3 * δ) (2 * π)) : h < rise h δ t := by
  rcases le_or_gt (2 * π - δ) t with h2 | h2
  · rw [rise_high hδ (by linarith)]
    linarith [ht.2]
  rcases ht.1.eq_or_lt with rfl | h3
  · rw [rise_middle hδ (by linarith) (by linarith), climb]
    have : (h + 4 * δ) / (π - 6 * δ) * (π - 6 * δ) = h + 4 * δ :=
      div_mul_cancel₀ _ (show π - 6 * δ ≠ 0 by linarith)
    rw [show 2 * π - 3 * δ - (π + 3 * δ) = π - 6 * δ by ring, this]
    linarith
  · linarith [lt_rise hh hδ hδπ h3 h2]

/-- A function with a derivative of one sign on a convex set is strictly monotone there. -/
theorem strictMonoOn_of_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {D : Set ℝ}
    (hD : Convex ℝ D) :
    ((∀ x ∈ D, 0 < deriv f x) → StrictMonoOn f D) ∧
      ((∀ x ∈ D, deriv f x < 0) → StrictAntiOn f D) :=
  ⟨fun h' => strictMonoOn_of_deriv_pos hD hf.continuous.continuousOn
      fun x hx => h' x (interior_subset hx),
    fun h' => strictAntiOn_of_deriv_neg hD hf.continuous.continuousOn
      fun x hx => h' x (interior_subset hx)⟩

/-- The curve of swing and rise is injective. -/
theorem eq_of_swing_rise (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) {s : ℝ}
    (hs : s ∈ Ioo π (2 * π)) (ht : t ∈ Ioo π (2 * π)) (hw : swing δ s = swing δ t)
    (hr : rise h δ s = rise h δ t) : s = t := by
  have hf : Differentiable ℝ (rise h δ) := (contDiff_rise h δ).differentiable (by simp)
  exact eq_of_swing_of_monotone hδ hδπ hh
    ((strictMonoOn_of_deriv hf (convex_Ioc _ _)).2 fun x hx => (deriv_rise hh hδ hδπ).1 hx.2)
    ((strictMonoOn_of_deriv hf (convex_Icc _ _)).1 fun x hx => (deriv_rise hh hδ hδπ).2.1 hx)
    ((strictMonoOn_of_deriv hf (convex_Ico _ _)).2 fun x hx => (deriv_rise hh hδ hδπ).2.2 hx.1)
    (fun _ hx => rise_neg hh hδ hδπ hx) (fun _ hx => rise_gt hh hδ hδπ hx) hs ht hw hr

/-- Swing and a height with the monotone pieces of the rise never both stand still. -/
theorem deriv_swing_or (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) {f : ℝ → ℝ} {t : ℝ}
    (hlo : t ≤ π + 2 * δ → deriv f t ≠ 0)
    (hmid : t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ) → deriv f t ≠ 0)
    (hhi : 2 * π - 2 * δ ≤ t → deriv f t ≠ 0) :
    deriv (swing δ) t ≠ 0 ∨ deriv f t ≠ 0 := by
  rcases swing_cases hδ hδπ t with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · exact Or.inr (hlo a)
  · refine Or.inl ?_
    have he : swing δ =ᶠ[𝓝 t] smoothStep (π + 2 * δ) (π + 3 * δ) := by
      filter_upwards [eventually_lt_nhds a.2] with s hs
      rw [swing, smoothStep_of_le (a := 2 * π - 3 * δ) (by linarith) (by linarith), sub_zero,
        mul_one]
    rw [he.deriv_eq]
    exact (deriv_smoothStep_pos (by linarith) a).ne'
  · exact Or.inr (hmid a)
  · refine Or.inl ?_
    have he : swing δ =ᶠ[𝓝 t] fun s => 1 - smoothStep (2 * π - 3 * δ) (2 * π - 2 * δ) s := by
      filter_upwards [eventually_gt_nhds a.1] with s hs
      rw [swing, smoothStep_of_ge (a := π + 2 * δ) (by linarith) (by linarith), one_mul]
    rw [he.deriv_eq, deriv_const_sub]
    exact neg_ne_zero.2 (deriv_smoothStep_pos (by linarith) a).ne'
  · exact Or.inr (hhi a)

/-- Swing and rise never both stand still. -/
theorem deriv_swing_or_rise (hh : 0 < h) (hδ : 0 < δ) (hδπ : 8 * δ ≤ π) (t : ℝ) :
    deriv (swing δ) t ≠ 0 ∨ deriv (rise h δ) t ≠ 0 :=
  deriv_swing_or hδ hδπ (fun a => ((deriv_rise hh hδ hδπ).1 a).ne)
    (fun a => ((deriv_rise hh hδ hδπ).2.1 a).ne') fun a => ((deriv_rise hh hδ hδπ).2.2 a).ne

end Aarhus.Closure

end
