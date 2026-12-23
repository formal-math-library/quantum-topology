import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The height along an arc of six runs

The arc of a symmetric union climbs and falls six times between the bottom level `2` and the top
level `2 + D`: it starts and ends on the plane of height `0`, and its five turns take one unit of
time each.  Near its two ends its height is a multiple of the sine of the time, so that it extends
to a smooth symmetric knot.

## Main definitions

* `Canon.TwoBridgeRibbon.height`: the height at a time.

## Main results

* `Canon.TwoBridgeRibbon.height_run`, `Canon.TwoBridgeRibbon.height_turn`: its values.
* `Canon.TwoBridgeRibbon.height'_run`, `Canon.TwoBridgeRibbon.height'_turn`: its slope.
-/

noncomputable section

open Real Set
open scoped Topology ContDiff

namespace Canon.TwoBridgeRibbon

variable {D t v : ℝ}

/-- The bend that turns the slope by two in one unit of time. -/
def bend (v : ℝ) : ℝ := (2 * v - 1) * smoothTransition v

/-- The slope of the bend. -/
def bend' (v : ℝ) : ℝ := 2 * smoothTransition v + (2 * v - 1) * deriv smoothTransition v

/-- How far a turn reaches beyond its level. -/
def turnReach (v : ℝ) : ℝ := v - bend v

/-- The time at which a turn begins. -/
def turnTime (D : ℝ) (i : ℕ) : ℝ := 2 + D + i * (D + 1)

/-- The time of the whole arc. -/
def totalTime (D : ℝ) : ℝ := 6 * D + 9

/-- The number by which time is divided at the ends of the arc to be the parameter of the knot. -/
def timeRate (D : ℝ) : ℝ := totalTime D / π

/-- The correction of the height at an end of the arc. -/
def foot (D t : ℝ) : ℝ :=
  (1 - smoothTransition (2 * t - 1)) * (timeRate D * sin (t / timeRate D) - t)

/-- The slope of the correction at an end. -/
def foot' (D t : ℝ) : ℝ :=
  (1 - smoothTransition (2 * t - 1)) * (cos (t / timeRate D) - 1) -
    2 * deriv smoothTransition (2 * t - 1) * (timeRate D * sin (t / timeRate D) - t)

/-- The height without the corrections at the ends. -/
def bentHeight (D t : ℝ) : ℝ :=
  t - bend (t - turnTime D 0) + bend (t - turnTime D 1) - bend (t - turnTime D 2) +
    bend (t - turnTime D 3) - bend (t - turnTime D 4)

/-- The height along the arc. -/
def height (D t : ℝ) : ℝ := bentHeight D t + foot D t + foot D (totalTime D - t)

/-- The slope of the height. -/
def height' (D t : ℝ) : ℝ :=
  1 - bend' (t - turnTime D 0) + bend' (t - turnTime D 1) - bend' (t - turnTime D 2) +
    bend' (t - turnTime D 3) - bend' (t - turnTime D 4) + foot' D t - foot' D (totalTime D - t)

/-- Before it begins the bend is zero. -/
theorem bend_of_nonpos (h : v ≤ 0) : bend v = 0 := by simp [bend, smoothTransition.zero_of_nonpos h]

/-- After a unit of time the bend is a line of slope two. -/
theorem bend_of_one_le (h : 1 ≤ v) : bend v = 2 * v - 1 := by
  simp [bend, smoothTransition.one_of_one_le h]

/-- Before the bend begins its slope is zero. -/
theorem bend'_of_nonpos (h : v ≤ 0) : bend' v = 0 := by
  simp [bend', smoothTransition.zero_of_nonpos h, deriv_smoothTransition_eq_zero (.inl h)]

/-- After a unit of time the slope of the bend is two. -/
theorem bend'_of_one_le (h : 1 ≤ v) : bend' v = 2 := by
  simp [bend', smoothTransition.one_of_one_le h, deriv_smoothTransition_eq_zero (.inr h)]

/-- The bend is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).mul smoothTransition.contDiff

/-- The derivative of the bend. -/
theorem hasDerivAt_bend (v : ℝ) : HasDerivAt bend (bend' v) v :=
  ((((hasDerivAt_id v).const_mul 2).sub_const 1).fun_mul
    (hasDerivAt_smoothTransition v)).congr_deriv (by simp [bend'])

/-- At the middle of a turn the slope of the bend grows at the rate `8`. -/
theorem hasDerivAt_bend'_half : HasDerivAt bend' 8 (1 / 2) := by
  have hd : HasDerivAt (deriv smoothTransition) (deriv (deriv smoothTransition) (1 / 2)) (1 / 2) :=
    (((contDiff_infty_iff_deriv.1 (smoothTransition.contDiff (n := ⊤))).2).differentiable
      (by simp) _).hasDerivAt
  refine (((hasDerivAt_smoothTransition (1 / 2)).const_mul 2).fun_add
    ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).fun_mul hd)).congr_deriv ?_
  rw [smoothTransition_hasDerivAt_half.deriv]
  simp
  norm_num

/-- In the middle a turn reaches half a unit. -/
theorem turnReach_half : turnReach (1 / 2) = 1 / 2 := by simp [turnReach, bend]

/-- A turn does not reach back. -/
theorem turnReach_nonneg (h₀ : 0 ≤ v) (h₁ : v ≤ 1) : 0 ≤ turnReach v := by
  have hT := smoothTransition.nonneg v
  have hT' := smoothTransition.le_one v
  rw [turnReach, bend]
  nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - smoothTransition v by linarith),
    mul_nonneg (sub_nonneg.2 h₁) hT]

/-- In the first half of a turn the reach grows. -/
theorem bend'_lt_one (h : v < 1 / 2) : bend' v < 1 := by
  rcases le_or_gt v 0 with h0 | h0
  · simp [bend'_of_nonpos h0]
  have := smoothTransition_lt_half h
  have := deriv_smoothTransition_pos h0 (h.trans (by norm_num))
  rw [bend']
  nlinarith

/-- In the second half of a turn the reach falls. -/
theorem one_lt_bend' (h : 1 / 2 < v) : 1 < bend' v := by
  rcases le_or_gt 1 v with h1 | h1
  · norm_num [bend'_of_one_le h1]
  have := smoothTransition_lt_half (x := 1 - v) (by linarith)
  rw [smoothTransition_one_sub] at this
  have := deriv_smoothTransition_pos ((show (0 : ℝ) < 1 / 2 by norm_num).trans h) h1
  rw [bend']
  nlinarith

/-- The reach is stationary in the middle only. -/
theorem bend'_eq_one_iff : bend' v = 1 ↔ v = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => by norm_num [h, bend', smoothTransition_half]⟩
  rcases lt_trichotomy v (1 / 2) with h' | h' | h'
  · exact absurd h (bend'_lt_one h').ne
  · exact h'
  · exact absurd h (one_lt_bend' h').ne'

/-- The rate of the time is positive. -/
theorem timeRate_pos (hD : 0 ≤ D) : 0 < timeRate D := by
  unfold timeRate totalTime
  positivity

/-- After the first unit of time there is no correction. -/
theorem foot_of_one_le (h : 1 ≤ t) : foot D t = 0 := by
  simp [foot, smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith)]

/-- After the first unit of time the correction is constant. -/
theorem foot'_of_one_le (h : 1 ≤ t) : foot' D t = 0 := by
  simp [foot', smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith),
    deriv_smoothTransition_eq_zero (.inr (show 1 ≤ 2 * t - 1 by linarith))]

/-- At the very end the correction makes the height a sine. -/
theorem foot_of_le_half (h : t ≤ 1 / 2) : foot D t = timeRate D * sin (t / timeRate D) - t := by
  simp [foot, smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith)]

/-- The derivative of the correction. -/
theorem hasDerivAt_foot (hD : 0 ≤ D) (t : ℝ) : HasDerivAt (foot D) (foot' D t) t := by
  have hc := (timeRate_pos hD).ne'
  have h1 : HasDerivAt (fun t => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun t => sin (t / timeRate D)) (cos (t / timeRate D) * (1 / timeRate D)) t :=
    ((hasDerivAt_id t).div_const _).sin
  refine ((((hasDerivAt_smoothTransition _).comp t h1).const_sub 1).fun_mul
    ((h2.const_mul (timeRate D)).fun_sub (hasDerivAt_id t))).congr_deriv ?_
  simp only [foot', Function.comp_apply, id]
  field_simp
  ring

/-- The derivative of the height. -/
theorem hasDerivAt_height (hD : 0 ≤ D) (t : ℝ) : HasDerivAt (height D) (height' D t) t := by
  have h : ∀ i, HasDerivAt (fun t => bend (t - turnTime D i)) (bend' (t - turnTime D i)) t :=
    fun i => (hasDerivAt_bend _).comp_sub_const t _
  exact ((((((((hasDerivAt_id t).fun_sub (h 0)).fun_add (h 1)).fun_sub (h 2)).fun_add (h 3)).fun_sub
    (h 4)).fun_add (hasDerivAt_foot hD t)).fun_add
      ((hasDerivAt_foot hD _).comp_const_sub (totalTime D) t)).congr_deriv
        (by simp [height']; ring)

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ (height D) := by
  have hf : ContDiff ℝ ∞ (foot D) :=
    (contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))).mul
      ((contDiff_const.mul (contDiff_sin.comp (by fun_prop))).sub contDiff_id)
  have hb : ∀ i, ContDiff ℝ ∞ fun t => bend (t - turnTime D i) :=
    fun i => contDiff_bend.comp (by fun_prop)
  exact ((((((contDiff_id.sub (hb 0)).add (hb 1)).sub (hb 2)).add (hb 3)).sub (hb 4)).add hf).add
    (hf.comp (by fun_prop))

/-- The time at which a run begins. -/
def runStart (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => turnTime D i + 1

/-- The time at which a run ends. -/
def runEnd (D : ℝ) (i : ℕ) : ℝ := if i = 5 then totalTime D else turnTime D i

/-- The height of a run as a line. -/
def runLine (D : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | 1, t => turnTime D 0 + 1 + (2 + D) - t
  | 2, t => t - turnTime D 1 - 1 + 2
  | 3, t => turnTime D 2 + 1 + (2 + D) - t
  | 4, t => t - turnTime D 3 - 1 + 2
  | _, t => totalTime D - t

/-- The direction of a run. -/
def runSign (i : ℕ) : ℝ := (-1) ^ i

/-- Every time of the arc is in a run or inside a turn. -/
theorem exists_run_or_turn (ht : t ∈ Icc 0 (totalTime D)) :
    (∃ i ≤ 5, t ∈ Icc (runStart D i) (runEnd D i)) ∨
      ∃ i ≤ 4, t - turnTime D i ∈ Ioo 0 1 := by
  obtain ⟨h0, hN⟩ := ht
  have key : ∀ i : ℕ, turnTime D i < t ∧ t < turnTime D i + 1 ∨ t ≤ turnTime D i ∨
      turnTime D i + 1 ≤ t := fun i => by
    rcases le_or_gt t (turnTime D i) with h | h
    · exact .inr (.inl h)
    rcases le_or_gt (turnTime D i + 1) t with h' | h'
    · exact .inr (.inr h')
    · exact .inl ⟨h, h'⟩
  have turn : ∀ i ≤ 4, turnTime D i < t ∧ t < turnTime D i + 1 →
      ∃ i ≤ 4, t - turnTime D i ∈ Ioo (0 : ℝ) 1 :=
    fun i hi h => ⟨i, hi, by constructor <;> linarith [h.1, h.2]⟩
  rcases key 0 with h | h | h
  · exact .inr (turn 0 (by omega) h)
  · exact .inl ⟨0, by omega, h0, by simpa [runEnd] using h⟩
  rcases key 1 with h' | h' | h'
  · exact .inr (turn 1 (by omega) h')
  · exact .inl ⟨1, by omega, h, by simpa [runEnd] using h'⟩
  rcases key 2 with h'' | h'' | h''
  · exact .inr (turn 2 (by omega) h'')
  · exact .inl ⟨2, by omega, h', by simpa [runEnd] using h''⟩
  rcases key 3 with h₃ | h₃ | h₃
  · exact .inr (turn 3 (by omega) h₃)
  · exact .inl ⟨3, by omega, h'', by simpa [runEnd] using h₃⟩
  rcases key 4 with h₄ | h₄ | h₄
  · exact .inr (turn 4 (by omega) h₄)
  · exact .inl ⟨4, by omega, h₃, by simpa [runEnd] using h₄⟩
  · exact .inl ⟨5, le_rfl, h₄, by simpa [runEnd] using hN⟩

/-- The height on a run, up to the corrections at the ends. -/
theorem height_run (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 5) (ht : t ∈ Icc (runStart D i) (runEnd D i)) :
    height D t = runLine D i t + (if i = 0 then foot D t else 0) +
      if i = 5 then foot D (totalTime D - t) else 0 := by
  obtain ⟨h₀, h₁⟩ := ht
  interval_cases i <;>
    simp [runStart, runEnd, runLine, height, bentHeight, turnTime, totalTime] at h₀ h₁ ⊢ <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only [bend_of_nonpos, bend_of_one_le, foot_of_one_le] <;> ring

/-- A run rises or falls at full speed, apart from the ends. -/
theorem height'_run (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 5) (ht : t ∈ Icc (runStart D i) (runEnd D i)) :
    0 < runSign i * height' D t := by
  obtain ⟨h₀, h₁⟩ := ht
  have hfoot : ∀ {s}, 0 ≤ s → s ≤ 2 + D → 0 < 1 + foot' D s := by
    intro s hs hs'
    rcases le_or_gt 1 s with h | h
    · simp [foot'_of_one_le h]
    have hc := timeRate_pos hD
    have hπ : s / timeRate D < π / 2 := by
      rw [timeRate, totalTime, div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith [pi_pos]
    have hcos : 0 < cos (s / timeRate D) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, div_nonneg hs hc.le], hπ⟩
    have hsin : timeRate D * sin (s / timeRate D) ≤ s := by
      have := mul_le_mul_of_nonneg_left (sin_le (div_nonneg hs hc.le)) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hT := smoothTransition.nonneg (2 * s - 1)
    have hT' := smoothTransition.le_one (2 * s - 1)
    have hd : 0 ≤ deriv smoothTransition (2 * s - 1) := by
      rcases le_or_gt (2 * s - 1) 0 with h' | h'
      · rw [deriv_smoothTransition_eq_zero (.inl h')]
      · exact (deriv_smoothTransition_pos h' (by linarith)).le
    rw [foot']
    nlinarith [mul_nonneg hd (sub_nonneg.2 hsin),
      mul_nonneg (sub_nonneg.2 hT') (sub_nonneg.2 (cos_le_one (s / timeRate D))),
      mul_nonneg hT (sub_nonneg.2 (cos_le_one (s / timeRate D)))]
  interval_cases i <;>
    simp [runStart, runEnd, runSign, height', turnTime, totalTime] at h₀ h₁ ⊢ <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only [bend'_of_nonpos, bend'_of_one_le, foot'_of_one_le]
  · linarith [hfoot (by linarith : (0 : ℝ) ≤ t) (by linarith)]
  iterate 4 norm_num
  linarith [hfoot (by linarith : 0 ≤ 6 * D + 9 - t) (by linarith)]

/-- The height in a turn: beyond the top level in the even turns, below the bottom level in the
others. -/
theorem height_turn (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 4) (ht : t - turnTime D i ∈ Icc 0 1) :
    height D t = if Even i then 2 + D + turnReach (t - turnTime D i)
      else 2 - turnReach (t - turnTime D i) := by
  obtain ⟨h₀, h₁⟩ := ht
  interval_cases i <;>
    simp [height, bentHeight, turnTime, totalTime, turnReach, parity_simps] at h₀ h₁ ⊢ <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only [bend_of_nonpos, bend_of_one_le, foot_of_one_le] <;> ring

/-- The slope in a turn. -/
theorem height'_turn (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 4) (ht : t - turnTime D i ∈ Icc 0 1) :
    height' D t = runSign i * (1 - bend' (t - turnTime D i)) := by
  obtain ⟨h₀, h₁⟩ := ht
  interval_cases i <;>
    simp [height', turnTime, totalTime, runSign] at h₀ h₁ ⊢ <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only [bend'_of_nonpos, bend'_of_one_le, foot'_of_one_le] <;> ring

/-- The slope vanishes only in the middle of a turn. -/
theorem exists_turn_of_height'_eq_zero (hD : 0 ≤ D) (ht : t ∈ Icc 0 (totalTime D))
    (h : height' D t = 0) : ∃ i ≤ 4, t = turnTime D i + 1 / 2 := by
  rcases exists_run_or_turn ht with ⟨i, hi, hr⟩ | ⟨i, hi, hr⟩
  · simpa [h] using height'_run hD hi hr
  · refine ⟨i, hi, ?_⟩
    rw [height'_turn hD hi (Ioo_subset_Icc_self hr), mul_eq_zero] at h
    have := bend'_eq_one_iff.1 (by linarith [h.resolve_left (pow_ne_zero _ (by norm_num))] :
      bend' (t - turnTime D i) = 1)
    linarith

/-- In the middle of a turn the height bends. -/
theorem hasDerivAt_height'_turn (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 4) :
    HasDerivAt (height' D) (runSign i * -8) (turnTime D i + 1 / 2) := by
  have hb : HasDerivAt (fun s => runSign i * (1 - bend' (s - turnTime D i))) (runSign i * -8)
      (turnTime D i + 1 / 2) := by
    have h := (show (turnTime D i + 1 / 2) - turnTime D i = 1 / 2 by ring) ▸ hasDerivAt_bend'_half
    exact ((h.comp_sub_const _ _).const_sub 1).const_mul _
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show turnTime D i < turnTime D i + 1 / 2 by linarith)
    (show turnTime D i + 1 / 2 < turnTime D i + 1 by linarith)] with s hs
  exact height'_turn hD hi ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The two ends are on the plane. -/
theorem height_zero (hD : 0 ≤ D) : height D 0 = 0 := by
  rw [height_run hD (i := 0) (t := 0) (Nat.zero_le _) ⟨le_of_eq rfl, by simp [runEnd, turnTime]; linarith⟩]
  simp [runLine, foot]

/-- The last end is on the plane. -/
theorem height_totalTime (hD : 0 ≤ D) : height D (totalTime D) = 0 := by
  rw [height_run hD (i := 5) le_rfl ⟨by simp [runStart, turnTime, totalTime]; linarith,
    by simp [runEnd]⟩]
  simp [runLine, foot]

/-- The values on a run lie between those at its ends. -/
theorem height_run_mem (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 5)
    (ht : t ∈ Icc (runStart D i) (runEnd D i)) :
    (if i = 0 ∨ i = 5 then 0 else 2) ≤ height D t ∧ height D t ≤ 2 + D := by
  have hmono : ∀ {f : ℝ → ℝ} {a b : ℝ}, (∀ x, HasDerivAt f (runSign i * height' D x) x) →
      a ∈ Icc (runStart D i) (runEnd D i) → b ∈ Icc (runStart D i) (runEnd D i) → a ≤ b →
        f a ≤ f b := fun {f a b} hf ha hb hab =>
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
      fun x hx => (height'_run hD hi (interior_subset hx)).le) ha hb hab
  have hd : ∀ x, HasDerivAt (fun x => runSign i * height D x) (runSign i * height' D x) x :=
    fun x => (hasDerivAt_height hD x).const_mul _
  have hle : runStart D i ≤ runEnd D i := ht.1.trans ht.2
  have h₁ := hmono hd (left_mem_Icc.2 hle) ht ht.1
  have h₂ := hmono hd ht (right_mem_Icc.2 hle) ht.2
  have top : ∀ j, j = 0 ∨ j = 2 ∨ j = 4 →
      height D (turnTime D j) = 2 + D ∧ height D (turnTime D j + 1) = 2 + D := fun j hj => by
    constructor <;> rw [height_turn hD (i := j) (by omega) (by simp)] <;>
      rcases hj with rfl | rfl | rfl <;> simp [turnReach, bend, parity_simps] <;> norm_num
  have bot : ∀ j, j = 1 ∨ j = 3 →
      height D (turnTime D j) = 2 ∧ height D (turnTime D j + 1) = 2 := fun j hj => by
    constructor <;> rw [height_turn hD (i := j) (by omega) (by simp)] <;>
      rcases hj with rfl | rfl <;> simp [turnReach, bend, parity_simps] <;> norm_num
  have e₀ := height_zero hD
  have e₅ := height_totalTime hD
  interval_cases i <;> simp [runStart, runEnd, runSign] at h₁ h₂ ⊢ <;>
    constructor <;>
    linarith [(top 0 (by simp)).1, (top 0 (by simp)).2, (top 2 (by simp)).1, (top 2 (by simp)).2,
      (top 4 (by simp)).1, (top 4 (by simp)).2, (bot 1 (by simp)).1, (bot 1 (by simp)).2,
      (bot 3 (by simp)).1, (bot 3 (by simp)).2]

/-- The height is positive between the ends. -/
theorem height_pos (hD : 0 ≤ D) (ht : t ∈ Ioo 0 (totalTime D)) : 0 < height D t := by
  rcases exists_run_or_turn (Ioo_subset_Icc_self ht) with ⟨i, hi, hr⟩ | ⟨i, hi, hr⟩
  · have hm := (height_run_mem hD hi hr).1
    by_cases h05 : i = 0 ∨ i = 5
    · rcases h05 with rfl | rfl
      · have h : StrictMonoOn (height D) (Icc 0 (runEnd D 0)) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_height.continuous.continuousOn
            fun x hx => by
              rw [(hasDerivAt_height hD x).deriv]
              simpa [runSign] using height'_run hD hi (interior_subset hx)
        exact height_zero hD ▸ h (left_mem_Icc.2 (ht.1.le.trans hr.2)) ⟨ht.1.le, hr.2⟩ ht.1
      · have h : StrictAntiOn (height D) (Icc (runStart D 5) (totalTime D)) :=
          strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_height.continuous.continuousOn
            fun x hx => by
              rw [(hasDerivAt_height hD x).deriv]
              have := height'_run hD hi (t := x) (by simpa [runEnd] using interior_subset hx)
              norm_num [runSign] at this
              linarith
        exact height_totalTime hD ▸ h ⟨hr.1, ht.2.le⟩ (right_mem_Icc.2 (hr.1.trans ht.2.le)) ht.2
    · rw [if_neg h05] at hm
      linarith
  · rw [height_turn hD hi (Ioo_subset_Icc_self hr)]
    have h1 := turnReach_nonneg hr.1.le hr.2.le
    have hT := smoothTransition.nonneg (t - turnTime D i)
    have hT' := smoothTransition.le_one (t - turnTime D i)
    split_ifs
    · linarith
    · rw [turnReach, bend]
      nlinarith [hr.1, hr.2]

end Canon.TwoBridgeRibbon

end
