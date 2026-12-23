/-
The height of a zigzag of a strand along the arc of a cup.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Arc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The zigzag of a cup

A strand that goes once around the others by way of the arc of a cup has, at the parameter `t`,
the height `t + π` when it is straight.  Lowered by `2π` over an interval from `-β` to `π + 2β`
it makes the zigzag: the height vanishes exactly at `-π`, `0` and `π`, and is negative between `0`
and `π`.  Near these two ends it is linear, and it descends only for `|t| ≤ β`, where the arc is
nowhere vertical.

## Main definitions and results

* `Lasagna.Cup.step β`, `Lasagna.Cup.height β`: the lowering and the height of the zigzag.
* `Lasagna.Cup.weight`, `Lasagna.Cup.place`: the places of the strand.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Lasagna.Cup

/-- A step from `0` to `1` that is linear about `1/2`. -/
def linearStep (x : ℝ) : ℝ :=
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  φ x * x + (1 - φ x) * Real.smoothTransition (4 * x - 3 / 2)

theorem contDiff_linearStep : ContDiff ℝ ∞ linearStep :=
  ((ContDiffBump.contDiff _).mul contDiff_id).add
    ((contDiff_const.sub (ContDiffBump.contDiff _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem linearStep_of_near {x : ℝ} (hx : |x - 1 / 2| ≤ 1 / 8) : linearStep x = x := by
  simp only [linearStep]
  rw [ContDiffBump.one_of_mem_closedBall _ (by simpa [Real.dist_eq] using hx)]
  ring

theorem linearStep_of_le {x : ℝ} (hx : x ≤ 0) : linearStep x = 0 := by
  simp only [linearStep]
  rw [ContDiffBump.zero_of_le_dist _ (by rw [Real.dist_eq, le_abs]; right; linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem linearStep_of_ge {x : ℝ} (hx : 1 ≤ x) : linearStep x = 1 := by
  simp only [linearStep]
  rw [ContDiffBump.zero_of_le_dist _ (by rw [Real.dist_eq, le_abs]; left; linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The step is at most the parameter before `1/2` and at least the parameter after it. -/
theorem linearStep_compare {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    linearStep x ∈ Icc (0 : ℝ) 1 ∧
      (x ≤ 1 / 2 → linearStep x ≤ x) ∧ (1 / 2 ≤ x → x ≤ linearStep x) := by
  by_cases h : |x - 1 / 2| ≤ 1 / 8
  · rw [linearStep_of_near h]
    exact ⟨hx, fun _ => le_rfl, fun _ => le_rfl⟩
  simp only [linearStep]
  set φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have h0 := φ.nonneg (x := x)
  have h1 := φ.le_one (x := x)
  rw [not_le, lt_abs] at h
  rcases h with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    refine ⟨⟨?_, ?_⟩, fun _ => absurd h (by linarith), fun _ => ?_⟩ <;> nlinarith [hx.1, hx.2]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    refine ⟨⟨?_, ?_⟩, fun _ => ?_, fun _ => absurd h (by linarith)⟩ <;> nlinarith [hx.1, hx.2]

/-- The lowering of the zigzag. -/
def step (β t : ℝ) : ℝ :=
  linearStep ((t + β) / (2 * β)) * Real.smoothTransition ((Real.pi + 2 * β - t) / β)

/-- The height of the zigzag. -/
def height (β t : ℝ) : ℝ := t + Real.pi - 2 * Real.pi * step β t

theorem contDiff_step (β : ℝ) : ContDiff ℝ ∞ (step β) :=
  (contDiff_linearStep.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem contDiff_height (β : ℝ) : ContDiff ℝ ∞ (height β) :=
  (contDiff_id.add contDiff_const).sub (contDiff_const.mul (contDiff_step β))

variable {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 16)

include hβ in
theorem step_of_le {t : ℝ} (ht : t ≤ -β) : step β t = 0 := by
  rw [step, linearStep_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

include hβ in
theorem step_of_ge {t : ℝ} (ht : Real.pi + 2 * β ≤ t) : step β t = 0 := by
  rw [step, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le), mul_zero]

include hβ in
theorem step_of_mem {t : ℝ} (ht : t ∈ Icc β (Real.pi + β)) : step β t = 1 := by
  rw [step, linearStep_of_ge ((one_le_div (by linarith)).2 (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div hβ).2 (by linarith [ht.2])), one_mul]

theorem step_mem (β t : ℝ) : step β t ∈ Icc (0 : ℝ) 1 := by
  have h : linearStep ((t + β) / (2 * β)) ∈ Icc (0 : ℝ) 1 := by
    rcases le_total ((t + β) / (2 * β)) 0 with h | h
    · rw [linearStep_of_le h]; norm_num
    rcases le_total 1 ((t + β) / (2 * β)) with h' | h'
    · rw [linearStep_of_ge h']; norm_num
    exact (linearStep_compare ⟨h, h'⟩).1
  exact ⟨mul_nonneg h.1 (Real.smoothTransition.nonneg _),
    mul_le_one₀ h.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

include hβ hβ' in
theorem step_of_abs_le {t : ℝ} (ht : |t| ≤ β) : step β t = linearStep ((t + β) / (2 * β)) := by
  have := Real.pi_gt_three
  rw [step, Real.smoothTransition.one_of_one_le
    ((one_le_div hβ).2 (by linarith [(abs_le.1 ht).2])), mul_one]

include hβ hβ' in
/-- Near `0` and near `π` the height is linear. -/
theorem height_linear {t : ℝ} :
    (|t| ≤ β / 4 → height β t = (1 - Real.pi / β) * t) ∧
      (|t - Real.pi| ≤ β → height β t = t - Real.pi) := by
  have hπ := Real.pi_gt_three
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [height, step_of_abs_le hβ hβ' (ht.trans (by linarith)), linearStep_of_near]
    · field_simp
      ring
    · rw [show (t + β) / (2 * β) - 1 / 2 = t / (2 * β) by field_simp; ring, abs_div,
        abs_of_pos (by linarith : 0 < 2 * β), div_le_iff₀ (by linarith)]
      linarith
  · rw [height, step_of_mem hβ ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩]
    ring

include hβ hβ' in
/-- The signs of the height. -/
theorem height_sign (t : ℝ) :
    (t ∈ Ioo 0 Real.pi → height β t < 0) ∧ (Real.pi < t → 0 < height β t) ∧
      (t ∈ Ioo (-Real.pi) 0 → 0 < height β t) ∧ (t < -Real.pi → height β t < 0) := by
  have hπ := Real.pi_gt_three
  have hK : 1 - Real.pi / β < 0 := by
    rw [sub_neg, lt_div_iff₀ hβ]
    linarith
  have hin : ∀ {t}, |t| ≤ β → height β t = t + Real.pi -
      2 * Real.pi * linearStep ((t + β) / (2 * β)) ∧
      (t + β) / (2 * β) ∈ Icc (0 : ℝ) 1 ∧
      t + Real.pi - 2 * Real.pi * ((t + β) / (2 * β)) = (1 - Real.pi / β) * t := fun {t} ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine ⟨by rw [height, step_of_abs_le hβ hβ' ht],
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    field_simp
    ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases le_total t β with hb | hb
    · obtain ⟨e, hx, e'⟩ := hin (abs_le.2 ⟨by linarith [h.1], hb⟩)
      have := (linearStep_compare hx).2.2 (by
        rw [le_div_iff₀ (by linarith)]; linarith [h.1])
      rw [e]
      nlinarith [mul_neg_of_neg_of_pos hK h.1]
    · rw [height, step_of_mem hβ ⟨hb, by linarith [h.2]⟩]
      linarith [h.2]
  · have := (step_mem β t).2
    unfold height
    nlinarith
  · rcases le_total t (-β) with hb | hb
    · rw [height, step_of_le hβ hb]
      linarith [h.1]
    · obtain ⟨e, hx, e'⟩ := hin (abs_le.2 ⟨hb, by linarith [h.2]⟩)
      have := (linearStep_compare hx).2.1 (by
        rw [div_le_iff₀ (by linarith)]; linarith [h.2])
      rw [e]
      nlinarith [mul_pos_of_neg_of_neg hK h.2]
  · rw [height, step_of_le hβ (by linarith)]
    linarith

include hβ hβ' in
/-- The zeros of the height. -/
theorem height_zeros : height β (-Real.pi) = 0 ∧ height β 0 = 0 ∧ height β Real.pi = 0 := by
  have hπ := Real.pi_gt_three
  refine ⟨?_, ?_, ?_⟩
  · rw [height, step_of_le hβ (by linarith)]; ring
  · rw [(height_linear hβ hβ').1 (by simp; linarith), mul_zero]
  · rw [(height_linear hβ hβ').2 (by simp; linarith), sub_self]

include hβ hβ' in
/-- Bounds on the height. -/
theorem height_mem {t : ℝ} (ht : t ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi)) :
    height β t ∈ Ioo (-Real.pi) (3 * Real.pi) := by
  have hπ := Real.pi_gt_three
  obtain ⟨h0, h1⟩ := step_mem β t
  constructor
  · rcases lt_trichotomy t 0 with h | rfl | h
    · rcases le_total t (-β) with hb | hb
      · rw [height, step_of_le hβ hb]
        linarith [ht.1]
      · linarith [(height_sign hβ hβ' t).2.2.1 ⟨by linarith, h⟩]
    · rw [(height_zeros hβ hβ').2.1]
      linarith
    · unfold height
      nlinarith
  · unfold height
    nlinarith [ht.2]

include hβ in
/-- Where the step rises, the parameter is within `β` of `0`. -/
theorem abs_le_of_deriv_step_pos {t : ℝ} (h : 0 < deriv (step β) t) : |t| ≤ β := by
  have hπ := Real.pi_gt_three
  rw [abs_le]
  constructor <;> by_contra hc <;> rw [not_le] at hc
  · have e : step β =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hc] with x hx using step_of_le hβ (le_of_lt hx)
    rw [e.deriv_eq, deriv_const] at h
    exact lt_irrefl _ h
  · have e : step β =ᶠ[𝓝 t] fun x => Real.smoothTransition ((Real.pi + 2 * β - x) / β) := by
      filter_upwards [Ioi_mem_nhds hc] with x hx
      rw [step, linearStep_of_ge ((one_le_div (by linarith)).2 (by
        linarith [show β < x from hx])), one_mul]
    have ha : Antitone fun x => Real.smoothTransition ((Real.pi + 2 * β - x) / β) :=
      fun x y hxy => Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right hβ).2
        (by linarith))
    rw [e.deriv_eq] at h
    linarith [ha.deriv_nonpos (x := t)]

include hβ in
/-- Where the height is stationary or descends, the parameter is within `β` of `0`. -/
theorem abs_le_of_deriv_height_nonpos {t : ℝ} (h : deriv (height β) t ≤ 0) : |t| ≤ β := by
  refine abs_le_of_deriv_step_pos hβ ?_
  have e : deriv (height β) t = 1 - 2 * Real.pi * deriv (step β) t :=
    (((hasDerivAt_id t).add_const Real.pi).sub (((contDiff_step β).differentiable (by simp)
      t).hasDerivAt.const_mul (2 * Real.pi))).deriv
  rw [e] at h
  nlinarith [Real.pi_pos]

/-- How far the strand is on the arc. -/
def weight (t : ℝ) : ℝ :=
  Real.smoothTransition ((t + Real.pi / 2) / (Real.pi / 4)) *
    Real.smoothTransition ((3 * Real.pi / 2 - t) / (Real.pi / 4))

/-- The place of a strand that leaves `p`, runs along the arc and comes back. -/
def place (σ c₀ c₁ p t : ℝ) : ℂ := (1 - weight t) • (p : ℂ) + weight t • point σ c₀ c₁ t

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem contDiff_place (σ c₀ c₁ p : ℝ) : ContDiff ℝ ∞ (place σ c₀ c₁ p) :=
  ((contDiff_const.sub contDiff_weight).smul contDiff_const).add
    (contDiff_weight.smul contDiff_point)

theorem weight_mem (t : ℝ) : weight t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem weight_of_mem {t : ℝ} (ht : t ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4)) : weight t = 1 := by
  have h4 : (0 : ℝ) < Real.pi / 4 := by positivity
  rw [weight, Real.smoothTransition.one_of_one_le ((one_le_div h4).2 (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div h4).2 (by linarith [ht.2])), one_mul]

theorem weight_eq_zero {t : ℝ} (ht : t ≤ -(Real.pi / 2) ∨ 3 * Real.pi / 2 ≤ t) :
    weight t = 0 := by
  have h4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  rcases ht with ht | ht
  · rw [weight, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) h4), zero_mul]
  · rw [weight, Real.smoothTransition.zero_of_nonpos (x := (3 * Real.pi / 2 - t) / (Real.pi / 4))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) h4), mul_zero]

theorem place_of_mem {σ c₀ c₁ p t : ℝ} (ht : t ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4)) :
    place σ c₀ c₁ p t = point σ c₀ c₁ t := by
  simp [place, weight_of_mem ht]

theorem place_of_outside {σ c₀ c₁ p t : ℝ} (ht : t ≤ -(Real.pi / 2) ∨ 3 * Real.pi / 2 ≤ t) :
    place σ c₀ c₁ p t = (p : ℂ) := by
  simp [place, weight_eq_zero ht]

/-- Off the start the strand is on the arc at its ends or off the real axis. -/
theorem place_real {σ c₀ c₁ p t : ℝ} (h₀ : c₀ ∈ Ico (1 / 2 : ℝ) 1) (h₁ : c₁ ∈ Ico (1 / 2 : ℝ) 1)
    (h : (place σ c₀ c₁ p t).im = 0) :
    place σ c₀ c₁ p t = (p : ℂ) ∨ t = 0 ∨ t = Real.pi := by
  have him : (place σ c₀ c₁ p t).im = weight t * (point σ c₀ c₁ t).im := by
    simp [place]
  rw [him, mul_eq_zero] at h
  rcases h with h | h
  · left
    simp [place, h]
  · by_cases ht : t ≤ -(Real.pi / 2) ∨ 3 * Real.pi / 2 ≤ t
    · exact .inl (place_of_outside ht)
    rw [not_or, not_le, not_le] at ht
    right
    rcases lt_trichotomy t 0 with ht' | ht' | ht'
    · exact absurd h (im_point_pos h₀ h₁ (Real.sin_neg_of_neg_of_neg_pi_lt ht'
        (by linarith [Real.pi_pos]))).ne'
    · exact .inl ht'
    rcases lt_trichotomy t Real.pi with hp | hp | hp
    · exact absurd h (im_point_neg h₀ h₁ (Real.sin_pos_of_pos_of_lt_pi ht' hp)).ne
    · exact .inr hp
    · refine absurd h (im_point_pos h₀ h₁ ?_).ne'
      rw [← Real.sin_sub_two_pi t]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

end Lasagna.Cup

end
