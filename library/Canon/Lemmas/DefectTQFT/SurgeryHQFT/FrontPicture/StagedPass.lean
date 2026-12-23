/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedMeet

/-!
# A staged leg seen by its height

The shears `1` and `3` move the height, so along a staged line the height turns at most twice, each
time at the width of a shear and exactly when the slope changes sign there.  At a height between
the widths of two shears the line is met on its linear stretch and once more behind every turn of
a finer shear, where the place across is linear.

## Main definitions

* `RibbonGraphB.ScreenShear.legHeight`: the height along a staged line.
* `RibbonGraphB.ScreenShear.Turns`: a shear at which the height turns.
* `RibbonGraphB.ScreenShear.InZone`: a place at which one shear acts at a time.
* `RibbonGraphB.ScreenShear.IsPass`: the turns, the monotone stretches, the rows and the slabs of
  a staged line.

## Main results

* `RibbonGraphB.ScreenShear.exists_isPass`: with a large ratio every line in general position
  has them.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.ScreenShear

/-- The height along a staged line. -/
def legHeight (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v : ℝ × ℝ × ℝ) (s : ℝ) : ℝ :=
  (staged g P ξ 1 (s • v)).2.2

/-- The stage `i` moves the height and changes the sign of its slope. -/
def Turns (g : ℕ → ℝ × ℝ) (v : ℝ × ℝ × ℝ) (i : ℕ) : Prop :=
  i % 2 = 1 ∧ i < 4 ∧ (state g v i).2.2 * (state g v (i + 1)).2.2 < 0

/-- At the time `s` of a line the stages before `k` are linear and those after do nothing. -/
structure InZone (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v : ℝ × ℝ × ℝ) (k : ℕ) (s : ℝ) : Prop where
  le_reach : ∀ j < k, |s * v.1| ≤ (stage g P ξ j).reach
  le_width : ∀ j < k, |s * gain g v j| ≤ (stage g P ξ j).width
  far : ∀ j, k < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|

/-- **A staged line seen by its height.**  The time `t i` is that of the turn at the stage `i`,
if there is one.  Between the stages `k` and `k + 1` the heights are within the factor `A` of
`(stage g P ξ k).width / P`; above all stages they are at least `C * ξ`. -/
structure IsPass (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v : ℝ × ℝ × ℝ) (A c C : ℝ) (t : ℕ → ℝ) : Prop where
  one_lt_ratio : 1 < P
  scale_pos : 0 < ξ
  /-- The times have the sizes of the widths. -/
  time_mem : ∀ i < 4, i % 2 = 1 →
    t i ∈ Ico (c * (stage g P ξ i).width) (C * (stage g P ξ i).width)
  /-- All of a window of the inner turn is before the outer one. -/
  window_lt : C * (stage g P ξ 3).width < t 1
  /-- Around a turn one shear acts. -/
  inZone_window : ∀ i < 4, i % 2 = 1 →
    ∀ s ∈ Icc (c * (stage g P ξ i).width) (C * (stage g P ξ i).width), InZone g P ξ v i s
  /-- A turn is not degenerate. -/
  turn : ∀ i, Turns g v i →
    t i * |gain g v i| ∈ Ioo (stage g P ξ i).width (3 * (stage g P ξ i).width) ∧
      deriv (legHeight g P ξ v) (t i) = 0 ∧ iteratedDeriv 2 (legHeight g P ξ v) (t i) ≠ 0 ∧
      0 < (state g v (i + 1)).2.2 * legHeight g P ξ v (t i) ∧
      |legHeight g P ξ v (t i)| ∈ Icc (c * (stage g P ξ i).width) (C * (stage g P ξ i).width) ∧
      A * (stage g P ξ i).width / P < |legHeight g P ξ v (t i)| ∧
      |legHeight g P ξ v (t i)| < (stage g P ξ (i - 1)).width / (A * P)
  /-- The slope before the turns. -/
  deriv_before : ∀ s, 0 ≤ s → s < t 3 →
    0 < (state g v 4).2.2 * deriv (legHeight g P ξ v) s
  /-- The slope between the turns. -/
  deriv_between : ∀ s, t 3 < s → s < t 1 →
    0 < (state g v 2).2.2 * deriv (legHeight g P ξ v) s
  /-- The slope after the turns. -/
  deriv_after : ∀ s, t 1 < s → 0 < (state g v 0).2.2 * deriv (legHeight g P ξ v) s
  /-- Without a turn the slope does not vanish. -/
  deriv_ne : ∀ i < 4, i % 2 = 1 → ¬Turns g v i →
    0 < (state g v i).2.2 * deriv (legHeight g P ξ v) (t i)
  /-- Above the shears the line is the given one. -/
  line_top : ∀ s, 0 < s → C * ξ ≤ |s * v.2.2| → staged g P ξ 1 (s • v) = s • v
  /-- At a height above the shears there is only the line. -/
  row_top : ∀ s, 0 < s → C * ξ ≤ |legHeight g P ξ v s| → legHeight g P ξ v s = s * v.2.2
  /-- Between two stages the line is linear, before the turns of the finer ones. -/
  line : ∀ k < 4, ∀ s, 0 < s → |s * (state g v (k + 1)).2.2| ∈
      Icc ((stage g P ξ k).width / (A * P)) (A * (stage g P ξ k).width / P) →
    staged g P ξ 1 (s • v) = s • state g v (k + 1) ∧ InZone g P ξ v (k + 1) s ∧
      ∀ i ≤ k, s < c * (stage g P ξ i).width
  /-- At a height between two stages there are only the line and the passes behind finer turns. -/
  row : ∀ k < 4, ∀ s, 0 < s → |legHeight g P ξ v s| ∈
      Icc ((stage g P ξ k).width / (A * P)) (A * (stage g P ξ k).width / P) →
    legHeight g P ξ v s = s * (state g v (k + 1)).2.2 ∨
      ∃ i ≤ k, Turns g v i ∧ s ∈ Ioc (t i) (C * (stage g P ξ i).width)
  /-- Behind a turn every height of a finer stage is met once. -/
  pass : ∀ i, Turns g v i → ∀ z, |z| ≤ A * (stage g P ξ i).width / P →
    ∃! s, s ∈ Ioc (t i) (C * (stage g P ξ i).width) ∧ legHeight g P ξ v s = z
  /-- The heights between two gaps are met in one zone and behind the finer turns. -/
  slab : ∀ k ≤ 4, ∀ s, 0 < s →
    (k < 4 → (stage g P ξ k).width / (A * P) ≤ |legHeight g P ξ v s|) →
    (0 < k → |legHeight g P ξ v s| ≤ A * (stage g P ξ (k - 1)).width / P) →
    InZone g P ξ v k s ∨ ∃ i < k, Turns g v i ∧ s ∈ Ioc (t i) (C * (stage g P ξ i).width)

variable {g : ℕ → ℝ × ℝ} {P ξ A c C : ℝ} {v : ℝ × ℝ × ℝ} {t : ℕ → ℝ} {i k : ℕ} {s : ℝ}

/-! ### The states -/

theorem height_state_succ_odd (hi : i % 2 = 1) :
    (state g v (i + 1)).2.2 = (state g v i).2.2 + gain g v i := by
  simpa [moved, hi] using (moved_state_succ (g := g) (v := v) i).1

theorem height_state_succ_even (hi : i % 2 = 0) :
    (state g v (i + 1)).2.2 = (state g v i).2.2 := by
  simpa [kept, hi] using (moved_state_succ (g := g) (v := v) i).2

theorem moved_eq_height (hi : i % 2 = 1) : moved i (state g v i) = (state g v i).2.2 := by
  simp [moved, hi]

theorem Turns.gain_ne_zero (h : Turns g v i) : gain g v i ≠ 0 := fun e => by
  have := h.2.2
  rw [height_state_succ_odd h.1, e, add_zero] at this
  exact (mul_self_nonneg _).not_gt this

/-- Two states on the linear stretch between two stages. -/
theorem staged_linear (hP : 0 < P) (hξ : 0 < ξ) (hk : k ≤ 4)
    (hx : ∀ j < k, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < k, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, k ≤ j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|) :
    staged g P ξ 1 (s • v) = s • state g v k := by
  have hfix : ∀ n, k + n ≤ 4 → stagedUpTo g P ξ 1 (k + n) (s • v) = s • state g v k := by
    intro n
    induction n with
    | zero => exact fun _ => stagedUpTo_of_small hP hξ hx hg
    | succ n ih =>
      intro hn
      rw [← add_assoc, stagedUpTo, move_of_reach _ (reach_pos hP hξ _) ?_, ih (by omega)]
      rw [stagedUpTo_fst, Prod.smul_fst, smul_eq_mul]
      exact hfar _ (by omega) (by omega)
  simpa [staged, show k + (4 - k) = 4 by omega] using hfix (4 - k) (by omega)

theorem InZone.linear (h : InZone g P ξ v k s) (h' : InZone g P ξ v (k + 1) s) (hP : 0 < P)
    (hξ : 0 < ξ) (hk : k < 4) : staged g P ξ 1 (s • v) = s • state g v (k + 1) :=
  staged_linear hP hξ hk h'.le_reach h'.le_width fun j hj hj' => h.far j hj hj'

theorem inZone_zero (hP : 0 < P) (hξ : 0 < ξ) : InZone g P ξ v 4 0 where
  le_reach j _ := by simpa using (reach_pos (g := g) hP hξ j).le
  le_width j _ := by simpa using (width_pos (g := g) hP hξ j).le
  far j hj hj' := by omega

theorem legHeight_zero (hP : 0 < P) (hξ : 0 < ξ) : legHeight g P ξ v 0 = 0 := by
  have h := inZone_zero (g := g) (v := v) hP hξ
  rw [legHeight, staged_core hP hξ h.le_reach h.le_width, zero_smul]
  rfl

theorem contDiff_legHeight : ContDiff ℝ ∞ (legHeight g P ξ v) := by
  have h : ContDiff ℝ ∞ fun y : ℝ => staged g P ξ 1 (y • v) :=
    ((contDiff_stagedUpTo 4).comp (f := fun y : ℝ => ((1 : ℝ), y • v))
      (contDiff_const.prodMk (contDiff_id.smul contDiff_const)) :)
  exact contDiff_snd.comp (contDiff_snd.comp h)

/-- Where the height is moved the place across is linear. -/
theorem InZone.across (h : InZone g P ξ v i s) (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hodd : i % 2 = 1) : (staged g P ξ 1 (s • v)).2.1 = s * (state g v i).2.1 := by
  rw [staged_zone hP hξ hi h.le_reach h.le_width h.far]
  simp [screenPoint, kept, hodd]

/-- Where the height is moved it is the profile. -/
theorem InZone.height_odd (h : InZone g P ξ v i s) (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hodd : i % 2 = 1) : legHeight g P ξ v s =
      profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2 (gain g v i) s := by
  rw [legHeight, staged_zone hP hξ hi h.le_reach h.le_width h.far, moved_eq_height hodd]
  simp [screenPoint, hodd]

/-- Elsewhere the height is linear. -/
theorem InZone.height_even (h : InZone g P ξ v i s) (hP : 0 < P) (hξ : 0 < ξ) (hi : i ≤ 4)
    (heven : i % 2 = 0) : legHeight g P ξ v s = s * (state g v i).2.2 := by
  rcases hi.lt_or_eq with hi | rfl
  · rw [legHeight, staged_zone hP hξ hi h.le_reach h.le_width h.far]
    simp [screenPoint, kept, heven]
  · rw [legHeight, staged_core hP hξ h.le_reach h.le_width]
    rfl

theorem deriv_legHeight_odd (h : ∀ᶠ y in 𝓝 s, InZone g P ξ v i y) (hP : 0 < P) (hξ : 0 < ξ)
    (hi : i < 4) (hodd : i % 2 = 1) :
    deriv (legHeight g P ξ v) s = deriv (profile (stage g P ξ i).width (stage g P ξ i).reach v.1
      (state g v i).2.2 (gain g v i)) s :=
  EventuallyEq.deriv_eq (h.mono fun _ hy => hy.height_odd hP hξ hi hodd)

theorem deriv_legHeight_even (h : ∀ᶠ y in 𝓝 s, InZone g P ξ v i y) (hP : 0 < P) (hξ : 0 < ξ)
    (hi : i ≤ 4) (heven : i % 2 = 0) :
    deriv (legHeight g P ξ v) s = (state g v i).2.2 := by
  rw [EventuallyEq.deriv_eq (f := fun y => y * (state g v i).2.2)
    (h.mono fun _ hy => hy.height_even hP hξ hi heven)]
  simp

/-! ### The size of a profile -/

variable {η ρ x a b : ℝ}

/-- A profile is a line up to twice the width. -/
theorem abs_profile_sub_le (hη : 0 < η) : |profile η ρ x a b s - a * s| ≤ 2 * η := by
  rw [profile, add_sub_cancel_left, abs_mul, abs_of_nonneg (fade_mem _ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (fade_mem _ _).2).trans
    (Real.smoothSaturation.abs_le hη _)

/-- The linear stretch about the origin. -/
theorem IsZoned.profile_eq_linear (h : IsZoned η ρ x a b) (hs : |b * s| ≤ η) :
    profile η ρ x a b s = (a + b) * s := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [profile, Real.smoothSaturation]
  have hin : |x * s| ≤ ρ := by
    have h3 := h.saturated.resolve_left hb
    have h4 : |b| * |x * s| ≤ η * |x| := by
      rw [abs_mul, ← mul_assoc, mul_comm |b|, mul_assoc, ← abs_mul b, mul_comm η]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg x)
    nlinarith [abs_pos.2 hb, h.width_pos, abs_nonneg x]
  rw [profile_of_le h.reach_pos hin, Real.smoothSaturation.of_abs_le h.width_pos hs]
  ring

/-- Running as at the origin a profile passes the height at the end of the linear stretch. -/
theorem IsZoned.le_mul_profile (h : IsZoned η ρ x a b)
    (hmono : ∀ y, 0 ≤ y → y < s → 0 < (a + b) * deriv (profile η ρ x a b) y)
    (hs : η ≤ |b| * s) (hb : b ≠ 0) :
    (a + b) ^ 2 * η ≤ |b| * ((a + b) * profile η ρ x a b s) := by
  have hb' : 0 < |b| := abs_pos.2 hb
  have he : η / |b| ≤ s := by rwa [div_le_iff₀' hb']
  have he0 : 0 ≤ η / |b| := (div_pos h.width_pos hb').le
  have hd : ∀ y, HasDerivAt (fun y => (a + b) * profile η ρ x a b y)
      ((a + b) * deriv (profile η ρ x a b) y) y := fun y =>
    ((hasDerivAt_profile x a b y).differentiableAt.hasDerivAt).const_mul _
  have hm : MonotoneOn (fun y => (a + b) * profile η ρ x a b y) (Icc 0 s) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      fun y hy => by
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        exact hmono y hy.1.le hy.2).monotoneOn
  have hle := hm ⟨he0, he⟩ ⟨he0.trans he, le_rfl⟩ he
  simp only [h.profile_eq_linear (s := η / |b|)
    (by rw [abs_mul, abs_of_nonneg he0, mul_div_cancel₀ _ hb'.ne'])] at hle
  calc (a + b) ^ 2 * η = |b| * ((a + b) * ((a + b) * (η / |b|))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hb'.le

/-- **A profile is above a line, except behind a turn.** -/
theorem IsZoned.mul_le_or (h : IsZoned η ρ x a b) (hab : a + b ≠ 0) {m t₀ : ℝ}
    (hm : 2 * m ≤ |a|) (hm' : 4 * m * (|a| + |b|) ≤ |a + b| * |a|) (hs : 0 ≤ s)
    (hmono : a * (a + b) < 0 →
      ∀ y, 0 ≤ y → y < t₀ → 0 < (a + b) * deriv (profile η ρ x a b) y) :
    m * s ≤ |profile η ρ x a b s| ∨ a * (a + b) < 0 ∧ t₀ < s ∧ |a| * s < 4 * η := by
  have ha : 0 < |a| := by
    by_contra ha
    have := mul_nonpos_of_nonneg_of_nonpos h.reach_pos.le (not_lt.1 ha)
    have := mul_nonneg h.width_pos.le (abs_nonneg x)
    linarith [h.slow]
  have habp : 0 < |a + b| := abs_pos.2 hab
  rcases le_or_gt (4 * η) (|a| * s) with hfar | hnear
  · left
    have := (abs_sub_abs_le_abs_sub (a * s) _).trans_eq (abs_sub_comm _ _) |>.trans
      (abs_profile_sub_le (ρ := ρ) (x := x) (a := a) (b := b) (s := s) h.width_pos)
    rw [abs_mul, abs_of_nonneg hs] at this
    nlinarith
  rcases le_or_gt |b * s| η with hin | hout
  · left
    rw [h.profile_eq_linear hin, abs_mul, abs_of_nonneg hs]
    refine mul_le_mul_of_nonneg_right ?_ hs
    nlinarith [abs_nonneg b]
  rw [abs_mul, abs_of_nonneg hs] at hout
  have hb : b ≠ 0 := fun hb => by
    rw [hb, abs_zero, zero_mul] at hout
    exact (lt_asymm hout) h.width_pos
  have key : (∀ y, 0 ≤ y → y < s → 0 < (a + b) * deriv (profile η ρ x a b) y) →
      m * s ≤ |profile η ρ x a b s| := fun hmn => by
    have h1 := h.le_mul_profile hmn hout.le hb
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self ((a + b) * profile η ρ x a b s))
      (abs_nonneg b)
    rw [abs_mul] at h2
    rw [← sq_abs] at h1
    have h3 : |a + b| * η ≤ |b| * |profile η ρ x a b s| := by nlinarith
    have h4 : m * s * |b| ≤ |a + b| * η := by
      rcases le_or_gt m 0 with hm0 | hm0
      · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm0 hs)
          (abs_nonneg b)
        have := mul_pos habp h.width_pos
        linarith
      · nlinarith [mul_le_mul_of_nonneg_left hnear.le habp.le,
          mul_nonneg (mul_nonneg hm0.le hs) ha.le]
    nlinarith [abs_pos.2 hb]
  by_cases hturn : a * (a + b) < 0
  · rcases lt_or_ge t₀ s with hlt | hge
    · exact Or.inr ⟨hturn, hlt, hnear⟩
    · exact Or.inl (key fun y hy hy' => hmono hturn y hy (hy'.trans_le hge))
  · refine Or.inl (key fun y _ _ => ?_)
    have hpos : 0 < a * (a + b) :=
      lt_of_le_of_ne (not_lt.1 hturn) (mul_ne_zero (abs_pos.1 ha) hab).symm
    have := mul_pos hpos (h.mul_deriv_pos hpos y)
    exact pos_of_mul_pos_right (lt_of_lt_of_eq this (by ring : _ =
      a * a * ((a + b) * deriv (profile η ρ x a b) y))) (mul_self_nonneg a)

/-! ### The pass -/

/-- A zone inside a turning stage is before its turn. -/
theorem IsPass.lt_time (h : IsPass g P ξ v A c C t) (hi : Turns g v i) (hik : i < k)
    (hs : InZone g P ξ v k s) : s < t i := by
  by_contra hle
  rw [not_lt] at hle
  have hw := hs.le_width i hik
  rw [abs_mul] at hw
  have := (h.turn i hi).1.1
  have := mul_le_mul_of_nonneg_right (hle.trans (le_abs_self s)) (abs_nonneg (gain g v i))
  linarith

/-- The passes behind the turns are not horizontal. -/
theorem IsPass.deriv_pass (h : IsPass g P ξ v A c C t) (hi : Turns g v i)
    (hs : s ∈ Ioc (t i) (C * (stage g P ξ i).width)) :
    0 < (state g v i).2.2 * deriv (legHeight g P ξ v) s := by
  obtain ⟨h1, h4, -⟩ := hi
  obtain rfl | rfl : i = 1 ∨ i = 3 := by omega
  · rw [height_state_succ_even (i := 0) rfl]
    exact h.deriv_after s hs.1
  · rw [height_state_succ_even (i := 2) rfl]
    exact h.deriv_between s hs.1 (hs.2.trans_lt h.window_lt)

/-! ### The proof -/

/-- The slopes of a line are between `m` and `M`; the windows of its turns are from `c` to `C`
times the widths. -/
structure LegBounds (g : ℕ → ℝ × ℝ) (v : ℝ × ℝ × ℝ) (m M c C : ℝ) : Prop where
  low_pos : 0 < m
  high_pos : 0 < M
  start_pos : 0 < c
  stop_pos : 0 < C
  low_le : ∀ k ≤ 4, m ≤ |(state g v k).2.2|
  two_low : ∀ i < 4, 2 * m ≤ |(state g v i).2.2|
  four_low : ∀ i < 4, 4 * m * (|(state g v i).2.2| + |gain g v i|) ≤
    |(state g v (i + 1)).2.2| * |(state g v i).2.2|
  le_high : ∀ k ≤ 4, |(state g v k).2.2| + |gain g v k| ≤ M
  start_depth : c * |v.1| ≤ 1
  start_gain : ∀ i < 4, c * |gain g v i| ≤ 1
  start_next : ∀ i < 4, c * |gain g v i| ≤ |(state g v (i + 1)).2.2|
  stop_depth : 1 < C * |v.1|
  stop_high : 2 * M < C * |v.1|
  stop_slope : ∀ i < 4, 4 < C * |(state g v i).2.2|
  stop_gain : ∀ i < 4, gain g v i = 0 ∨ 3 < C * |gain g v i| ∧ 3 * M < C * |gain g v i|

theorem exists_legBounds (hv : v.1 ≠ 0) (hh : ∀ k ≤ 4, (state g v k).2.2 ≠ 0) :
    ∃ m M c C, LegBounds g v m M c C := by
  classical
  have hx : 0 < |v.1| := abs_pos.2 hv
  have hh' : ∀ k ≤ 4, 0 < |(state g v k).2.2| := fun k hk => abs_pos.2 (hh k hk)
  have hsmall : ∀ K L : ℝ, 0 < L → ∀ᶠ e in 𝓝[>] (0 : ℝ), e * K ≤ L := fun K L hL =>
    ((((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds hL)).mono fun e he => le_of_lt he
  have hlarge : ∀ K L : ℝ, 0 < K → ∀ᶠ e in atTop, L < e * K := fun K L hK =>
    (eventually_gt_atTop (L / K)).mono fun e he => (div_lt_iff₀ hK).1 he
  have h5 : ∀ k ∈ Finset.range 5, k ≤ 4 := fun k hk => by have := Finset.mem_range.1 hk; omega
  have h4 : ∀ i ∈ Finset.range 4, i < 4 := fun i hi => Finset.mem_range.1 hi
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ∈ Finset.range 5, |(state g v k).2.2| + |gain g v k| ≤ M :=
    ((Finset.eventually_all _).2 fun k _ => eventually_ge_atTop _).exists (f := (atTop : Filter ℝ))
  have em : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m ∧ (∀ k ∈ Finset.range 5,
      m * 1 ≤ |(state g v k).2.2|) ∧ ∀ i ∈ Finset.range 4, m * 2 ≤ |(state g v i).2.2| ∧
        m * (4 * (|(state g v i).2.2| + |gain g v i|)) ≤
          |(state g v (i + 1)).2.2| * |(state g v i).2.2| := by
    refine (show ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m from self_mem_nhdsWithin).and
      (((Finset.eventually_all _).2 fun k hk => hsmall _ _ (hh' k (h5 k hk))).and
        ((Finset.eventually_all _).2 fun i hi => (hsmall _ _ (hh' i (h4 i hi).le)).and
          (hsmall _ _ (mul_pos (hh' (i + 1) (h4 i hi)) (hh' i (h4 i hi).le)))))
  have ec : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c * |v.1| ≤ 1 ∧ ∀ i ∈ Finset.range 4,
      c * |gain g v i| ≤ 1 ∧ c * |gain g v i| ≤ |(state g v (i + 1)).2.2| :=
    (show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and ((hsmall _ _ one_pos).and
      ((Finset.eventually_all _).2 fun i hi =>
        (hsmall _ _ one_pos).and (hsmall _ _ (hh' (i + 1) (h4 i hi)))))
  have eC : ∀ᶠ C : ℝ in atTop, 0 < C ∧ (1 < C * |v.1| ∧ 2 * M < C * |v.1|) ∧
      ∀ i ∈ Finset.range 4, 4 < C * |(state g v i).2.2| ∧
        (gain g v i = 0 ∨ 3 < C * |gain g v i| ∧ 3 * M < C * |gain g v i|) := by
    refine (eventually_gt_atTop (0 : ℝ)).and (((hlarge _ 1 hx).and (hlarge _ (2 * M) hx)).and
      ((Finset.eventually_all _).2 fun i hi => (hlarge _ 4 (hh' i (h4 i hi).le)).and ?_))
    rcases eq_or_ne (gain g v i) 0 with e | e
    · exact Eventually.of_forall fun _ => Or.inl e
    · exact ((hlarge _ 3 (abs_pos.2 e)).and (hlarge _ (3 * M) (abs_pos.2 e))).mono
        fun _ h => Or.inr h
  obtain ⟨m, hm, hm₁, hm₂⟩ := em.exists
  obtain ⟨c, hc, hc₁, hc₂⟩ := ec.exists
  obtain ⟨C, hC, hC₁, hC₂⟩ := eC.exists
  have r4 : ∀ {i}, i < 4 → i ∈ Finset.range 4 := fun h => Finset.mem_range.2 h
  exact ⟨m, M, c, C,
    { low_pos := hm
      high_pos := by linarith [hM 0 (by simp), hh' 0 (by norm_num), abs_nonneg (gain g v 0)]
      start_pos := hc
      stop_pos := hC
      low_le := fun k hk => by simpa using hm₁ k (Finset.mem_range.2 (by omega))
      two_low := fun i hi => by linarith [(hm₂ i (r4 hi)).1]
      four_low := fun i hi => by linarith [(hm₂ i (r4 hi)).2]
      le_high := fun k hk => hM k (Finset.mem_range.2 (by omega))
      start_depth := hc₁
      start_gain := fun i hi => (hc₂ i (r4 hi)).1
      start_next := fun i hi => (hc₂ i (r4 hi)).2
      stop_depth := hC₁.1
      stop_high := hC₁.2
      stop_slope := fun i hi => (hC₂ i (r4 hi)).1
      stop_gain := fun i hi => (hC₂ i (r4 hi)).2 }⟩

/-- The scales are far enough apart for the bounds `m`, `M`, `c`, `C` and the bands of factor
`A`. -/
structure IsSeparated (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v : ℝ × ℝ × ℝ) (m M c C A : ℝ) : Prop where
  one_lt_ratio : 1 < P
  scale_pos : 0 < ξ
  band_lt : A < P ∧ A < P * c ∧ A < P * (c * m)
  width_anti : ∀ i j, i ≤ j → (stage g P ξ j).width ≤ (stage g P ξ i).width
  width_step : ∀ i, C * A * P * (stage g P ξ (i + 1)).width < (stage g P ξ i).width ∧
    M * C * A * P * (stage g P ξ (i + 1)).width < (stage g P ξ i).width
  window_lt : C * (stage g P ξ 3).width < c * (stage g P ξ 1).width
  zoned : ∀ i < 4, i % 2 = 1 → IsZoned (stage g P ξ i).width (stage g P ξ i).reach v.1
    (state g v i).2.2 (gain g v i)
  zone : ∀ k ≤ 4, ∀ s, 0 ≤ s → (k < 4 → (stage g P ξ k).width / (A * P) ≤ M * s) →
    (0 < k → m * s ≤ A * (stage g P ξ (k - 1)).width / P ∨ s ≤ C * (stage g P ξ k).width) →
    InZone g P ξ v k s
  cover : ∀ s, ∃ k ≤ 4, ∀ᶠ y in 𝓝 s, InZone g P ξ v k y
  window : ∀ i < 4, i % 2 = 1 →
    ∀ s ∈ Icc (c * (stage g P ξ i).width) (C * (stage g P ξ i).width),
      ∀ᶠ y in 𝓝 s, InZone g P ξ v i y
  not_above : ∀ i < 4, i % 2 = 1 → ∀ k < i, ∀ s, 0 ≤ s → s ≤ C * (stage g P ξ i).width →
    ¬InZone g P ξ v k s
  not_below : ∀ k, 3 ≤ k → ∀ s, c * (stage g P ξ 1).width ≤ s → ¬InZone g P ξ v k s

theorem eventually_isSeparated {m M : ℝ} (hv : v.1 ≠ 0)
    (hmoved : ∀ i < 4, moved i (state g v i) ≠ 0) (hb : LegBounds g v m M c C) (hA : 0 < A) :
    ∀ᶠ P in atTop, ∀ ξ, 0 < ξ → IsSeparated g P ξ v m M c C A := by
  have hx : 0 < |v.1| := abs_pos.2 hv
  have hm := hb.low_pos
  have hc := hb.start_pos
  have hC := hb.stop_pos
  have hlarge : ∀ K L : ℝ, 0 < K → ∀ᶠ e in atTop, L < e * K := fun K L hK =>
    (eventually_gt_atTop (L / K)).mono fun e he => (div_lt_iff₀ hK).1 he
  obtain ⟨C₁, hC₂, hAm, hAM⟩ : ∃ C₁ : ℝ, 2 ≤ C₁ ∧ A * |v.1| < C₁ * m ∧ A * M < C₁ * |v.1| :=
    ((eventually_ge_atTop (2 : ℝ)).and ((hlarge m _ hm).and (hlarge _ _ hx))).exists
  have hC₁ : 0 < C₁ := by linarith
  filter_upwards [eventually_ranges (g := g) v hv hmoved hC₁, eventually_gt_atTop (1 : ℝ),
    hlarge (c * |v.1|) 1 (mul_pos hc hx), eventually_gt_atTop (C * |v.1|), hlarge c A hc,
    eventually_gt_atTop (C * A), hlarge (c * m) A (mul_pos hc hm),
    eventually_gt_atTop (M * C * A), hlarge c C hc, eventually_gt_atTop A]
    with P hranges hP₁ hpcx hpCx hpA hpCA hpline hpMCA hpC hpA' ξ hξ
  obtain ⟨hzoned, hrange, hcore⟩ := hranges ξ hξ
  have hP₀ : 0 < P := zero_lt_one.trans hP₁
  set η : ℕ → ℝ := fun i => (stage g P ξ i).width with hη
  have hw : ∀ i, 0 < η i := fun i => width_pos hP₀ hξ i
  have hr : ∀ i, (stage g P ξ i).reach = P ^ 2 * η i := reach_eq hP₀
  have hstep : ∀ i, η i = P ^ 4 * η (i + 1) := fun i => by
    rw [show η i = P ^ 2 * (stage g P ξ (i + 1)).reach from width_eq hP₀ i, hr]
    ring
  have hfine : ∀ i, P * P * η (i + 1) ≤ η i := fun i => by
    rw [hstep i]
    exact mul_le_mul_of_nonneg_right
      ((pow_two P).ge.trans (pow_le_pow_right₀ hP₁.le (by norm_num))) (hw _).le
  have hdec : ∀ i j, i ≤ j → η j ≤ η i := fun i j hij => by
    induction hij with
    | refl => rfl
    | @step j _ ih =>
      refine le_trans ?_ ih
      rw [hstep j]
      exact le_mul_of_one_le_left (hw _).le (one_le_pow₀ hP₁.le)
  have hzone : ∀ k ≤ 4, ∀ s : ℝ, (k < 4 → η k / (C₁ * P) ≤ |s * v.1|) →
      (0 < k → |s * v.1| ≤ C₁ * η (k - 1) / P) → InZone g P ξ v k s := by
    intro k hk s hlow hup
    rcases hk.lt_or_eq with hk | rfl
    · obtain ⟨h₁, h₂, h₃⟩ := hrange k hk s (hlow hk) (by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl h0
        · refine Or.inr ((hup h0).trans_eq ?_)
          rw [show η (k - 1) = P ^ 4 * η k by rw [hstep (k - 1), show k - 1 + 1 = k by omega],
            hr k]
          field_simp)
      exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨h₁, h₂⟩ := hcore s (hup (by norm_num))
      exact ⟨h₁, h₂, fun j hj hj' => by omega⟩
  have hcont : Continuous fun y : ℝ => |y * v.1| := by fun_prop
  have hCx : ∀ j, C * |v.1| * (η (j + 1) * P) < η j := fun j => by
    refine (mul_lt_mul_of_pos_right hpCx (mul_pos (hw _) hP₀)).trans_le ?_
    calc P * (η (j + 1) * P) = P * P * η (j + 1) := by ring
      _ ≤ η j := hfine j
  refine
    { one_lt_ratio := hP₁
      scale_pos := hξ
      band_lt := ⟨hpA', hpA, hpline⟩
      width_anti := hdec
      width_step := fun i => ⟨?_, ?_⟩
      window_lt := ?_
      zoned := fun i hi ho => moved_eq_height (g := g) (v := v) ho ▸ hzoned i hi
      zone := fun k hk s hs hlo hup => hzone k hk s ?_ ?_
      cover := fun s => ?_
      window := fun i hi ho s hs => ?_
      not_above := fun i hi _ k hk s hs0 hs hz => ?_
      not_below := fun k hk s hs hz => ?_ }
  · calc C * A * P * η (i + 1) < P * P * η (i + 1) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpCA hP₀) (hw _)
      _ ≤ η i := hfine i
  · calc M * C * A * P * η (i + 1) < P * P * η (i + 1) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpMCA hP₀) (hw _)
      _ ≤ η i := hfine i
  · calc C * η 3 < P * c * η 3 := mul_lt_mul_of_pos_right hpC (hw 3)
      _ = c * (P * η 3) := by ring
      _ ≤ c * η 1 := mul_le_mul_of_nonneg_left (le_trans (le_trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hP₀.le hP₁.le) (hw 3).le) (hfine 2)) (hdec 1 2 (by norm_num))) hc.le
  · intro hk4
    have h := hlo hk4
    rw [div_le_iff₀ (mul_pos hA hP₀)] at h
    rw [abs_mul, abs_of_nonneg hs, div_le_iff₀ (mul_pos hC₁ hP₀)]
    have h₂ := mul_le_mul_of_nonneg_right hAM.le (mul_nonneg hs hP₀.le)
    linarith
  · intro hk0
    rw [abs_mul, abs_of_nonneg hs, le_div_iff₀ hP₀]
    rcases hup hk0 with h | h
    · rw [le_div_iff₀ hP₀] at h
      refine le_of_mul_le_mul_left ?_ hm
      have h₃ := mul_le_mul_of_nonneg_right h hx.le
      have h₄ := mul_le_mul_of_nonneg_left hAm.le (hw (k - 1)).le
      linarith [show η (k - 1) = (stage g P ξ (k - 1)).width from rfl]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      calc s * |v.1| * P ≤ C * η (j + 1) * |v.1| * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx.le) hP₀.le
        _ = C * |v.1| * (η (j + 1) * P) := by ring
        _ ≤ η j := (hCx j).le
        _ ≤ C₁ * η (j + 1 - 1) := le_mul_of_one_le_left (hw j).le (by linarith)
  · obtain ⟨k, hk, hlow, hup⟩ : ∃ k ≤ 4, (k < 4 → 2 * η k / P ≤ |s * v.1|) ∧
        (0 < k → |s * v.1| < 2 * η (k - 1) / P) := by
      rcases lt_or_ge |s * v.1| (2 * η 3 / P) with h | h₃
      · exact ⟨4, le_rfl, fun h => by omega, fun _ => h⟩
      rcases lt_or_ge |s * v.1| (2 * η 2 / P) with h | h₂
      · exact ⟨3, by norm_num, fun _ => h₃, fun _ => h⟩
      rcases lt_or_ge |s * v.1| (2 * η 1 / P) with h | h₁
      · exact ⟨2, by norm_num, fun _ => h₂, fun _ => h⟩
      rcases lt_or_ge |s * v.1| (2 * η 0 / P) with h | h₀
      · exact ⟨1, by norm_num, fun _ => h₁, fun _ => h⟩
      · exact ⟨0, by norm_num, fun _ => h₀, fun h => by omega⟩
    refine ⟨k, hk, ?_⟩
    have e₁ : ∀ᶠ y in 𝓝 s, k < 4 → η k / (C₁ * P) < |y * v.1| := by
      rcases hk.lt_or_eq with h | h
      · refine ((hcont.tendsto s).eventually (lt_mem_nhds (lt_of_lt_of_le ?_ (hlow h)))).mono
          fun _ hy _ => hy
        calc η k / (C₁ * P) ≤ η k / P := div_le_div_of_nonneg_left (hw k).le hP₀
              (le_mul_of_one_le_left hP₀.le (by linarith))
          _ < 2 * η k / P := div_lt_div_of_pos_right (by linarith [hw k]) hP₀
      · exact Eventually.of_forall fun _ h' => by omega
    have e₂ : ∀ᶠ y in 𝓝 s, 0 < k → |y * v.1| ≤ C₁ * η (k - 1) / P := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Eventually.of_forall fun _ h' => by omega
      · exact ((hcont.tendsto s).eventually (gt_mem_nhds (hup h))).mono fun _ hy _ => hy.le.trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (hw _).le) hP₀.le)
    exact (e₁.and e₂).mono fun y hy => hzone k hk y (fun h => (hy.1 h).le) hy.2
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hs0 : 0 ≤ s := (mul_pos hc (hw _)).le.trans hs.1
    have h₁ : η (j + 1) / (C₁ * P) < |s * v.1| := by
      rw [abs_mul, abs_of_nonneg hs0, div_lt_iff₀ (mul_pos hC₁ hP₀)]
      calc η (j + 1) = 1 * η (j + 1) := (one_mul _).symm
        _ < P * (c * |v.1|) * η (j + 1) := mul_lt_mul_of_pos_right hpcx (hw _)
        _ = c * η (j + 1) * |v.1| * P := by ring
        _ ≤ s * |v.1| * (C₁ * P) := mul_le_mul (mul_le_mul_of_nonneg_right hs.1 hx.le)
            (le_mul_of_one_le_left hP₀.le (by linarith)) hP₀.le (mul_nonneg hs0 hx.le)
    have h₂ : |s * v.1| < C₁ * η (j + 1 - 1) / P := by
      rw [abs_mul, abs_of_nonneg hs0, lt_div_iff₀ hP₀, Nat.add_sub_cancel]
      calc s * |v.1| * P ≤ C * η (j + 1) * |v.1| * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hx.le) hP₀.le
        _ = C * |v.1| * (η (j + 1) * P) := by ring
        _ < η j := hCx j
        _ ≤ C₁ * η j := le_mul_of_one_le_left (hw j).le (by linarith)
    exact (((hcont.tendsto s).eventually (lt_mem_nhds h₁)).and
      ((hcont.tendsto s).eventually (gt_mem_nhds h₂))).mono fun y hy =>
        hzone (j + 1) hi.le y (fun _ => hy.1.le) fun _ => hy.2.le
  · have h₁ := hz.far i hk hi
    rw [hr, abs_mul, abs_of_nonneg hs0] at h₁
    have h₂ : s * |v.1| ≤ C * |v.1| * η i := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hs hx.le
    have h₃ := mul_lt_mul_of_pos_right hpCx (hw i)
    have h₄ : P * η i ≤ P ^ 2 * η i :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hP₁.le two_ne_zero) (hw i).le
    linarith [mul_pos (pow_pos hP₀ 2) (hw i)]
  · have h₁ := hz.le_reach 2 (by omega)
    have hs0 : 0 ≤ s := (mul_pos hc (hw 1)).le.trans hs
    rw [hr, abs_mul, abs_of_nonneg hs0] at h₁
    have h₂ : c * η 1 * |v.1| ≤ P ^ 2 * η 2 := le_trans (mul_le_mul_of_nonneg_right hs hx.le) h₁
    rw [show η 1 = P ^ 4 * η 2 from hstep 1] at h₂
    have h₃ : P ^ 2 * (c * |v.1|) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos hP₀ 2) (hw 2))
      linarith
    linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hP₁.le two_ne_zero) (mul_pos hc hx).le]

/-- The times of the turns of the profiles, or times of the size of a width where none turns. -/
structure IsTurnTimes (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v : ℝ × ℝ × ℝ) (c C : ℝ) (t : ℕ → ℝ) :
    Prop where
  mem : ∀ i < 4, i % 2 = 1 →
    t i ∈ Ico (c * (stage g P ξ i).width) (C * (stage g P ξ i).width)
  turn : ∀ i, Turns g v i →
    t i * |gain g v i| ∈ Ioo (stage g P ξ i).width (3 * (stage g P ξ i).width) ∧
      deriv (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2
        (gain g v i)) (t i) = 0 ∧
      iteratedDeriv 2 (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2
        (gain g v i)) (t i) ≠ 0
  before : ∀ i < 4, i % 2 = 1 → ∀ s, 0 ≤ s → s < t i → 0 < (state g v (i + 1)).2.2 *
    deriv (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2
      (gain g v i)) s
  after : ∀ i < 4, i % 2 = 1 → ∀ s, (Turns g v i → t i < s) → 0 < (state g v i).2.2 *
    deriv (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2
      (gain g v i)) s

theorem mul_height_pos_of_not_turns (hh : ∀ k ≤ 4, (state g v k).2.2 ≠ 0) (hi : i < 4)
    (ho : i % 2 = 1) (h : ¬Turns g v i) :
    0 < (state g v i).2.2 * (state g v (i + 1)).2.2 :=
  lt_of_le_of_ne (not_lt.1 fun h' => h ⟨ho, hi, h'⟩)
    (mul_ne_zero (hh i hi.le) (hh (i + 1) hi)).symm

theorem mul_pos_trans {a b d : ℝ} (h : 0 < a * b) (h' : 0 < a * d) : 0 < b * d :=
  pos_of_mul_pos_right (lt_of_lt_of_eq (mul_pos h h') (by ring : _ = a * a * (b * d)))
    (mul_self_nonneg a)

variable {m M : ℝ}

theorem IsSeparated.exists_times (hs : IsSeparated g P ξ v m M c C A) (hv : v.1 ≠ 0)
    (hh : ∀ k ≤ 4, (state g v k).2.2 ≠ 0) (hb : LegBounds g v m M c C) :
    ∃ t, IsTurnTimes g P ξ v c C t := by
  classical
  have hw : ∀ i, 0 < (stage g P ξ i).width := fun i =>
    width_pos (zero_lt_one.trans hs.one_lt_ratio) hs.scale_pos i
  have hx : 0 < |v.1| := abs_pos.2 hv
  have hT : ∀ i, ∃ t₀ : ℝ, (Turns g v i →
      t₀ * |gain g v i| ∈ Ioo (stage g P ξ i).width (3 * (stage g P ξ i).width) ∧
      deriv (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2
        (gain g v i)) t₀ = 0 ∧
      iteratedDeriv 2 (profile (stage g P ξ i).width (stage g P ξ i).reach v.1
        (state g v i).2.2 (gain g v i)) t₀ ≠ 0 ∧
      (∀ s, 0 ≤ s → s < t₀ → 0 < (state g v (i + 1)).2.2 * deriv (profile
        (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2 (gain g v i)) s) ∧
      ∀ s, t₀ < s → 0 < (state g v i).2.2 * deriv (profile (stage g P ξ i).width
        (stage g P ξ i).reach v.1 (state g v i).2.2 (gain g v i)) s) ∧
      (¬Turns g v i → t₀ = (stage g P ξ i).width / |v.1|) := by
    intro i
    by_cases hi : Turns g v i
    · obtain ⟨ho, h4, hn⟩ := hi
      rw [height_state_succ_odd ho] at hn ⊢
      obtain ⟨t₀, h⟩ := exists_profile_turn (hs.zoned i h4 ho) hn
      exact ⟨t₀, fun _ => h, fun h' => absurd ⟨ho, h4, by rwa [height_state_succ_odd ho]⟩ h'⟩
    · exact ⟨_, fun h => absurd h hi, fun _ => rfl⟩
  choose t hturn hflat using hT
  have hdflat : ∀ i < 4, i % 2 = 1 → ¬Turns g v i → ∀ s, 0 < (state g v i).2.2 *
      deriv (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (state g v i).2.2
        (gain g v i)) s := fun i hi ho h s =>
    (hs.zoned i hi ho).mul_deriv_pos (height_state_succ_odd (g := g) (v := v) ho ▸
      mul_height_pos_of_not_turns hh hi ho h) s
  refine ⟨t, ⟨fun i hi ho => ?_, fun i hi => ⟨(hturn i hi).1, (hturn i hi).2.1,
    (hturn i hi).2.2.1⟩, fun i hi ho s hs0 hst => ?_, fun i hi ho s hst => ?_⟩⟩
  · by_cases h : Turns g v i
    · have hbb := abs_pos.2 h.gain_ne_zero
      obtain ⟨h₁, h₂⟩ := (hturn i h).1
      refine ⟨le_of_mul_le_mul_right (le_trans ?_ h₁.le) hbb, lt_of_mul_lt_mul_right
        (h₂.trans_le ?_) hbb.le⟩
      · rw [mul_right_comm]
        exact mul_le_of_le_one_left (hw i).le (hb.start_gain i hi)
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right ((hb.stop_gain i hi).resolve_left h.gain_ne_zero).1.le
          (hw i).le
    · rw [hflat i h]
      refine ⟨(le_div_iff₀ hx).2 ?_, (div_lt_iff₀ hx).2 ?_⟩
      · rw [mul_right_comm]
        exact mul_le_of_le_one_left (hw i).le hb.start_depth
      · rw [mul_right_comm]
        exact lt_mul_of_one_lt_left (hw i) hb.stop_depth
  · by_cases h : Turns g v i
    · exact (hturn i h).2.2.2.1 s hs0 hst
    · exact mul_pos_trans (mul_height_pos_of_not_turns hh hi ho h) (hdflat i hi ho h s)
  · by_cases h : Turns g v i
    · exact (hturn i h).2.2.2.2 s (hst h)
    · exact hdflat i hi ho h s

/-- The height is at most a line. -/
theorem IsSeparated.abs_height_le (hs : IsSeparated g P ξ v m M c C A)
    (hb : LegBounds g v m M c C) (h0 : 0 ≤ s) : |legHeight g P ξ v s| ≤ M * s := by
  have hP := zero_lt_one.trans hs.one_lt_ratio
  obtain ⟨k, hk, hn⟩ := hs.cover s
  have := mul_le_mul_of_nonneg_right (hb.le_high k hk) h0
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · rw [hn.self_of_nhds.height_even hP hs.scale_pos hk he, abs_mul, abs_of_nonneg h0]
    linarith [mul_nonneg h0 (abs_nonneg (gain g v k))]
  · rw [hn.self_of_nhds.height_odd hP hs.scale_pos (by omega) ho]
    refine (abs_profile_le _ _ _ _ _ _).trans ?_
    rwa [abs_of_nonneg h0]

/-- The height is at least a line, except behind a turn. -/
theorem IsTurnTimes.mul_le_height_or (ht : IsTurnTimes g P ξ v c C t)
    (hs : IsSeparated g P ξ v m M c C A) (hb : LegBounds g v m M c C) (h0 : 0 ≤ s) :
    m * s ≤ |legHeight g P ξ v s| ∨
      ∃ i, Turns g v i ∧ s ∈ Ioc (t i) (C * (stage g P ξ i).width) := by
  have hP := zero_lt_one.trans hs.one_lt_ratio
  obtain ⟨k, hk, hn⟩ := hs.cover s
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · left
    rw [hn.self_of_nhds.height_even hP hs.scale_pos hk he, abs_mul, abs_of_nonneg h0, mul_comm s]
    exact mul_le_mul_of_nonneg_right (hb.low_le k hk) h0
  · have hk4 : k < 4 := by omega
    rw [hn.self_of_nhds.height_odd hP hs.scale_pos hk4 ho]
    have e := height_state_succ_odd (g := g) (v := v) ho
    have hne : (state g v (k + 1)).2.2 ≠ 0 := fun h => by
      have := hb.low_le (k + 1) hk4
      rw [h, abs_zero] at this
      exact hb.low_pos.not_ge this
    rcases (hs.zoned k hk4 ho).mul_le_or (t₀ := t k) (by rwa [← e]) (hb.two_low k hk4)
      (by rw [← e]; exact hb.four_low k hk4) h0
      (fun hn' y hy hy' => by
        rw [← e]
        exact ht.before k hk4 ho y hy hy') with h | ⟨h₁, h₂, h₃⟩
    · exact Or.inl h
    · refine Or.inr ⟨k, ⟨ho, hk4, by rwa [e]⟩, h₂, le_of_mul_le_mul_left ?_
        (lt_of_lt_of_le hb.low_pos (hb.low_le k hk))⟩
      linarith [mul_lt_mul_of_pos_left (hb.stop_slope k hk4) (width_pos (g := g) hP hs.scale_pos k)]

/-- The height at a turn. -/
theorem IsTurnTimes.height_turn (ht : IsTurnTimes g P ξ v c C t)
    (hs : IsSeparated g P ξ v m M c C A) (hb : LegBounds g v m M c C) (hi : Turns g v i) :
    0 < (state g v (i + 1)).2.2 * legHeight g P ξ v (t i) ∧
      |legHeight g P ξ v (t i)| ∈
        Icc (c * (stage g P ξ i).width) (C * (stage g P ξ i).width) := by
  obtain ⟨ho, h4, hn⟩ := id hi
  have hP := zero_lt_one.trans hs.one_lt_ratio
  obtain ⟨hmem, -, -⟩ := ht.turn i hi
  have hw : 0 < (stage g P ξ i).width := width_pos hP hs.scale_pos i
  have hH := (hs.window i h4 ho _ (Ico_subset_Icc_self (ht.mem i h4 ho))).self_of_nhds.height_odd
    hP hs.scale_pos h4 ho
  have e := height_state_succ_odd (g := g) (v := v) ho
  have hne : (state g v (i + 1)).2.2 ≠ 0 := right_ne_zero_of_mul hn.ne
  have hle := (hs.zoned i h4 ho).le_mul_profile (s := t i)
    (fun y hy hy' => e ▸ ht.before i h4 ho y hy hy')
    (by rw [mul_comm]; exact hmem.1.le) hi.gain_ne_zero
  rw [← e, ← hH] at hle
  have hsq : 0 < (state g v (i + 1)).2.2 ^ 2 * (stage g P ξ i).width :=
    mul_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm) hw
  have hpos := pos_of_mul_pos_right (hsq.trans_le hle) (abs_nonneg _)
  have hbb := abs_pos.2 hi.gain_ne_zero
  refine ⟨hpos, le_of_mul_le_mul_left (a := |gain g v i|) ?_ hbb,
    le_of_mul_le_mul_right (a := |gain g v i|) ?_ hbb⟩
  · rw [← sq_abs, ← abs_of_pos hpos, abs_mul] at hle
    have h₁ : |(state g v (i + 1)).2.2| * (stage g P ξ i).width ≤
        |gain g v i| * |legHeight g P ξ v (t i)| := by
      refine le_of_mul_le_mul_left ?_ (abs_pos.2 hne)
      linarith
    refine le_trans ?_ h₁
    rw [← mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_right (hb.start_next i h4) hw.le
  · have h0 : 0 ≤ t i := (mul_pos hb.start_pos hw).le.trans (ht.mem i h4 ho).1
    calc |legHeight g P ξ v (t i)| * |gain g v i| ≤ M * t i * |gain g v i| :=
          mul_le_mul_of_nonneg_right (hs.abs_height_le hb h0) (abs_nonneg _)
      _ ≤ M * (3 * (stage g P ξ i).width) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hmem.2.le hb.high_pos.le
      _ = 3 * M * (stage g P ξ i).width := by ring
      _ ≤ C * |gain g v i| * (stage g P ξ i).width := mul_le_mul_of_nonneg_right
          ((hb.stop_gain i h4).resolve_left hi.gain_ne_zero).2.le hw.le
      _ = C * (stage g P ξ i).width * |gain g v i| := by ring

/-- The signs of the slope. -/
theorem IsTurnTimes.deriv_signs (ht : IsTurnTimes g P ξ v c C t)
    (hs : IsSeparated g P ξ v m M c C A) (hb : LegBounds g v m M c C)
    (hh : ∀ k ≤ 4, (state g v k).2.2 ≠ 0) :
    (∀ s, 0 ≤ s → s < t 3 → 0 < (state g v 4).2.2 * deriv (legHeight g P ξ v) s) ∧
      (∀ s, t 3 < s → s < t 1 → 0 < (state g v 2).2.2 * deriv (legHeight g P ξ v) s) ∧
      ∀ s, t 1 < s → 0 < (state g v 0).2.2 * deriv (legHeight g P ξ v) s := by
  have hP := zero_lt_one.trans hs.one_lt_ratio
  have hξ := hs.scale_pos
  have hnot : ∀ i k y, i < k → InZone g P ξ v k y → t i < y → ¬Turns g v i := by
    intro i k y hik hy hlt h
    have hwi := hy.le_width i hik
    rw [abs_mul] at hwi
    have := (ht.turn i h).1.1
    have := mul_le_mul_of_nonneg_right (hlt.le.trans (le_abs_self y)) (abs_nonneg (gain g v i))
    linarith
  have h1 := ht.mem 1 (by norm_num) rfl
  have h3 := ht.mem 3 (by norm_num) rfl
  have p1 := mul_pos hb.start_pos (width_pos (g := g) hP hξ 1)
  have p3 := mul_pos hb.start_pos (width_pos (g := g) hP hξ 3)
  have e10 : (state g v 1).2.2 = (state g v 0).2.2 := height_state_succ_even (i := 0) rfl
  have e32 : (state g v 3).2.2 = (state g v 2).2.2 := height_state_succ_even (i := 2) rfl
  refine ⟨fun s hs0 hst => ?_, fun s hs₃ hs₁ => ?_, fun s hst => ?_⟩
  · obtain ⟨k, hk, hn⟩ := hs.cover s
    obtain rfl | rfl | hk2 : k = 4 ∨ k = 3 ∨ k < 3 := by omega
    · rw [deriv_legHeight_even hn hP hξ le_rfl rfl]
      exact mul_self_pos.2 (hh 4 le_rfl)
    · rw [deriv_legHeight_odd hn hP hξ (by norm_num) rfl]
      exact ht.before 3 (by norm_num) rfl s hs0 hst
    · exact absurd hn.self_of_nhds
        (hs.not_above 3 (by norm_num) rfl k hk2 s hs0 (hst.le.trans h3.2.le))
  · obtain ⟨k, hk, hn⟩ := hs.cover s
    have hs0 : 0 ≤ s := p3.le.trans (h3.1.trans hs₃.le)
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · exact absurd hn.self_of_nhds
        (hs.not_above 1 (by norm_num) rfl 0 one_pos s hs0 (hs₁.le.trans h1.2.le))
    · rw [deriv_legHeight_odd hn hP hξ (by norm_num) rfl]
      exact ht.before 1 (by norm_num) rfl s hs0 hs₁
    · rw [deriv_legHeight_even hn hP hξ (by norm_num) rfl]
      exact mul_self_pos.2 (hh 2 (by norm_num))
    · rw [← e32, deriv_legHeight_odd hn hP hξ (by norm_num) rfl]
      exact ht.after 3 (by norm_num) rfl s fun _ => hs₃
    · rw [deriv_legHeight_even hn hP hξ le_rfl rfl, ← e32]
      exact mul_height_pos_of_not_turns hh (by norm_num) rfl
        (hnot 3 4 s (by norm_num) hn.self_of_nhds hs₃)
  · obtain ⟨k, hk, hn⟩ := hs.cover s
    obtain rfl | rfl | rfl | hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    · rw [deriv_legHeight_even hn hP hξ (by norm_num) rfl]
      exact mul_self_pos.2 (hh 0 (by norm_num))
    · rw [← e10, deriv_legHeight_odd hn hP hξ (by norm_num) rfl]
      exact ht.after 1 (by norm_num) rfl s fun _ => hst
    · rw [deriv_legHeight_even hn hP hξ (by norm_num) rfl, ← e10]
      exact mul_height_pos_of_not_turns hh (by norm_num) rfl
        (hnot 1 2 s (by norm_num) hn.self_of_nhds hst)
    · exact absurd hn.self_of_nhds (hs.not_below k hk3 s (h1.1.trans hst.le))

/-- Behind a turn every small height is met once. -/
theorem IsTurnTimes.existsUnique_pass (ht : IsTurnTimes g P ξ v c C t)
    (hs : IsSeparated g P ξ v m M c C A) (hb : LegBounds g v m M c C) (hi : Turns g v i) {z : ℝ}
    (hz : |z| ≤ A * (stage g P ξ i).width / P) :
    ∃! s, s ∈ Ioc (t i) (C * (stage g P ξ i).width) ∧ legHeight g P ξ v s = z := by
  obtain ⟨ho, h4, hn⟩ := id hi
  have hP := zero_lt_one.trans hs.one_lt_ratio
  have hξ := hs.scale_pos
  obtain ⟨hpos, hlow, -⟩ := ht.height_turn hs hb hi
  have htm := ht.mem i h4 ho
  have hw : 0 < (stage g P ξ i).width := width_pos hP hξ i
  set a := (state g v i).2.2
  have ha : a ≠ 0 := left_ne_zero_of_mul hn.ne
  have hsub : Icc (t i) (C * (stage g P ξ i).width) ⊆
      Icc (c * (stage g P ξ i).width) (C * (stage g P ξ i).width) := Icc_subset_Icc_left htm.1
  have hcont : Continuous fun s => a * legHeight g P ξ v s :=
    continuous_const.mul contDiff_legHeight.continuous
  have hmono : StrictMonoOn (fun s => a * legHeight g P ξ v s)
      (Icc (t i) (C * (stage g P ξ i).width)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    rw [deriv_const_mul _ (contDiff_legHeight.differentiable (by simp) y),
      deriv_legHeight_odd (hs.window i h4 ho y (hsub (Ioo_subset_Icc_self hy))) hP hξ h4 ho]
    exact ht.after i h4 ho y fun _ => hy.1
  have hz₁ : |a * z| < |a| * (c * (stage g P ξ i).width) := by
    rw [abs_mul]
    refine mul_lt_mul_of_pos_left (hz.trans_lt ?_) (abs_pos.2 ha)
    rw [div_lt_iff₀ hP]
    calc A * (stage g P ξ i).width < P * c * (stage g P ξ i).width :=
          mul_lt_mul_of_pos_right hs.band_lt.2.1 hw
      _ = c * (stage g P ξ i).width * P := by ring
  have hz₂ : |a * z| < |a| * (stage g P ξ i).width := by
    rw [abs_mul]
    refine mul_lt_mul_of_pos_left (hz.trans_lt ?_) (abs_pos.2 ha)
    rw [div_lt_iff₀ hP, mul_comm (stage g P ξ i).width]
    exact mul_lt_mul_of_pos_right hs.band_lt.1 hw
  have hlo : a * legHeight g P ξ v (t i) < a * z := by
    have hneg : a * legHeight g P ξ v (t i) < 0 := by
      by_contra hc'
      rw [not_lt] at hc'
      nlinarith [mul_nonneg hc' hpos.le, mul_self_nonneg (legHeight g P ξ v (t i)),
        mul_self_pos.2 (show legHeight g P ξ v (t i) ≠ 0 from right_ne_zero_of_mul hpos.ne')]
    have h₁ := mul_le_mul_of_nonneg_left hlow (abs_nonneg a)
    rw [← abs_mul, abs_of_neg hneg] at h₁
    linarith [neg_abs_le (a * z)]
  have hhi : a * z < a * legHeight g P ξ v (C * (stage g P ξ i).width) := by
    rw [(hs.window i h4 ho _ (hsub ⟨htm.2.le, le_rfl⟩)).self_of_nhds.height_odd hP hξ h4 ho,
      show (state g v i).2.2 = a from rfl]
    have h₁ := mul_le_mul_of_nonneg_left (abs_profile_sub_le (ρ := (stage g P ξ i).reach)
      (x := v.1) (a := a) (b := gain g v i) (s := C * (stage g P ξ i).width) hw) (abs_nonneg a)
    rw [← abs_mul] at h₁
    have h₂ : |a| * (stage g P ξ i).width * 4 ≤ |a| * (stage g P ξ i).width * (C * |a|) :=
      mul_le_mul_of_nonneg_left (hb.stop_slope i h4).le (mul_nonneg (abs_nonneg a) hw.le)
    have h₃ := abs_mul_abs_self a
    have h₄ : |a| * (stage g P ξ i).width * (C * |a|) = a * a * (C * (stage g P ξ i).width) := by
      rw [← h₃]
      ring
    have h₅ := (abs_le.1 h₁).1
    linarith [le_abs_self (a * z), mul_nonneg (abs_nonneg a) hw.le]
  obtain ⟨s₀, hs₀, e₀⟩ := intermediate_value_Ioo htm.2.le hcont.continuousOn ⟨hlo, hhi⟩
  refine ⟨s₀, ⟨Ioo_subset_Ioc_self hs₀, mul_left_cancel₀ ha e₀⟩, fun y hy => ?_⟩
  exact hmono.injOn (Ioc_subset_Icc_self hy.1) (Ioo_subset_Icc_self hs₀)
    ((congrArg _ hy.2).trans e₀.symm)

/-- The stages on both sides of a gap act linearly there. -/
theorem IsSeparated.inZone_gap (hs : IsSeparated g P ξ v m M c C A) (hA : 0 < A) (hk : k < 4)
    (h0 : 0 ≤ s) {u : ℝ} (hlo : m * s ≤ u) (hhi : u ≤ M * s)
    (hu : u ∈ Icc ((stage g P ξ k).width / (A * P)) (A * (stage g P ξ k).width / P)) :
    InZone g P ξ v k s ∧ InZone g P ξ v (k + 1) s := by
  have hP := zero_lt_one.trans hs.one_lt_ratio
  exact ⟨hs.zone k hk.le s h0 (fun _ => hu.1.trans hhi) fun _ => Or.inl ((hlo.trans hu.2).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs.width_anti _ _ (Nat.sub_le k 1)) hA.le) hP.le)),
    hs.zone (k + 1) hk s h0 (fun _ => (div_le_div_of_nonneg_right
      (hs.width_anti k (k + 1) k.le_succ) (mul_pos hA hP).le).trans (hu.1.trans hhi))
      fun _ => Or.inl (hlo.trans hu.2)⟩

/-- **With a large ratio a line in general position has its turns, rows and slabs.** -/
theorem exists_isPass (g : ℕ → ℝ × ℝ) (v : ℝ × ℝ × ℝ) (hv : v.1 ≠ 0)
    (hmoved : ∀ i < 4, moved i (state g v i) ≠ 0) (hh : ∀ k ≤ 4, (state g v k).2.2 ≠ 0) :
    ∃ c > 0, ∃ C > 0, ∀ A > 0, ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
      ∃ t : ℕ → ℝ, IsPass g P ξ v A c C t := by
  obtain ⟨m, M, c, C, hb⟩ := exists_legBounds (g := g) hv hh
  refine ⟨c, hb.start_pos, C, hb.stop_pos, fun A hA => ?_⟩
  filter_upwards [eventually_isSeparated hv hmoved hb hA] with P hP' ξ hξ
  have hs := hP' ξ hξ
  have hP := zero_lt_one.trans hs.one_lt_ratio
  have hw : ∀ i, 0 < (stage g P ξ i).width := width_pos hP hξ
  obtain ⟨t, ht⟩ := hs.exists_times hv hh hb
  obtain ⟨hd₀, hd₂, hd₁⟩ := ht.deriv_signs hs hb hh
  have htop : ∀ s, 0 < s → C * ξ ≤ M * s → staged g P ξ 1 (s • v) = s • v := by
    intro s hs0 h
    refine staged_of_reach hP hξ (fun j _ => ?_) 1
    rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hs0]
    have hle : (stage g P ξ j).reach ≤ ξ :=
      div_le_self hξ.le (one_le_pow₀ hs.one_lt_ratio.le)
    have h₁ := mul_le_mul_of_nonneg_right h (abs_nonneg v.1)
    have h₂ := mul_lt_mul_of_pos_right hb.stop_high hξ
    have h₃ : M * (2 * ξ) < M * (s * |v.1|) := by linarith
    linarith [lt_of_mul_lt_mul_left h₃ hb.high_pos.le]
  exact ⟨t,
    { one_lt_ratio := hs.one_lt_ratio
      scale_pos := hξ
      time_mem := ht.mem
      window_lt := hs.window_lt.trans_le (ht.mem 1 (by norm_num) rfl).1
      inZone_window := fun i hi ho s h => (hs.window i hi ho s h).self_of_nhds
      turn := fun i hi => by
        obtain ⟨ho, h4, -⟩ := id hi
        obtain ⟨hmem, hd, hdd⟩ := ht.turn i hi
        obtain ⟨hpos, hlow, hhigh⟩ := ht.height_turn hs hb hi
        have hev : legHeight g P ξ v =ᶠ[𝓝 (t i)] profile (stage g P ξ i).width
            (stage g P ξ i).reach v.1 (state g v i).2.2 (gain g v i) :=
          (hs.window i h4 ho _ (Ico_subset_Icc_self (ht.mem i h4 ho))).mono
            fun _ hy => hy.height_odd hP hξ h4 ho
        refine ⟨hmem, hev.deriv_eq.trans hd, by rwa [hev.iteratedDeriv_eq 2], hpos, ⟨hlow, hhigh⟩,
          lt_of_lt_of_le ?_ hlow, hhigh.trans_lt ?_⟩
        · rw [div_lt_iff₀ hP]
          linarith [mul_lt_mul_of_pos_right hs.band_lt.2.1 (hw i)]
        · rw [lt_div_iff₀ (mul_pos hA hP)]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          linarith [(hs.width_step j).1]
      deriv_before := hd₀
      deriv_between := hd₂
      deriv_after := hd₁
      deriv_ne := fun i hi ho h => by
        rw [deriv_legHeight_odd (hs.window i hi ho _ (Ico_subset_Icc_self (ht.mem i hi ho))) hP hξ
          hi ho]
        exact ht.after i hi ho (t i) fun h' => absurd h' h
      line_top := fun s h0 h => htop s h0 (h.trans (by
        rw [abs_mul, abs_of_pos h0, mul_comm M]
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        have h' := hb.le_high 0 (by norm_num)
        simp only [state] at h'
        linarith [abs_nonneg (gain g v 0)]))
      row_top := fun s h0 h => by
        rw [legHeight, htop s h0 (h.trans (hs.abs_height_le hb h0.le))]
        rfl
      line := fun k hk s h0 h => by
        have hlo : m * s ≤ |s * (state g v (k + 1)).2.2| := by
          rw [abs_mul, abs_of_pos h0, mul_comm s]
          exact mul_le_mul_of_nonneg_right (hb.low_le (k + 1) hk) h0.le
        have hhi : |s * (state g v (k + 1)).2.2| ≤ M * s := by
          rw [abs_mul, abs_of_pos h0, mul_comm M]
          exact mul_le_mul_of_nonneg_left
            (by linarith [hb.le_high (k + 1) hk, abs_nonneg (gain g v (k + 1))]) h0.le
        obtain ⟨h₀, h₁⟩ := hs.inZone_gap hA hk h0.le hlo hhi h
        refine ⟨h₀.linear h₁ hP hξ hk, h₁, fun i hik =>
          lt_of_mul_lt_mul_left (a := m) ((hlo.trans h.2).trans_lt ?_) hb.low_pos.le⟩
        rw [div_lt_iff₀ hP]
        have h₂ := mul_le_mul_of_nonneg_left (hs.width_anti i k hik) hA.le
        have h₃ := mul_lt_mul_of_pos_right hs.band_lt.2.2 (hw i)
        linarith
      row := fun k hk s h0 h => by
        rcases ht.mul_le_height_or hs hb h0.le with hlo | ⟨i, hi, hs'⟩
        · left
          obtain ⟨h₀, h₁⟩ := hs.inZone_gap hA hk h0.le hlo (hs.abs_height_le hb h0.le) h
          rw [legHeight, h₀.linear h₁ hP hξ hk]
          rfl
        · refine Or.inr ⟨i, ?_, hi, hs'⟩
          by_contra hik
          have h₁ : (stage g P ξ k).width / (A * P) ≤ M * (C * (stage g P ξ (k + 1)).width) :=
            (h.1.trans (hs.abs_height_le hb h0.le)).trans (mul_le_mul_of_nonneg_left
              (hs'.2.trans (mul_le_mul_of_nonneg_left (hs.width_anti (k + 1) i (by omega))
                hb.stop_pos.le)) hb.high_pos.le)
          rw [div_le_iff₀ (mul_pos hA hP)] at h₁
          linarith [(hs.width_step k).2]
      pass := fun i hi z hz => ht.existsUnique_pass hs hb hi hz
      slab := fun k hk s h0 hlo hup => by
        have hlow : k < 4 → (stage g P ξ k).width / (A * P) ≤ M * s :=
          fun h => (hlo h).trans (hs.abs_height_le hb h0.le)
        rcases ht.mul_le_height_or hs hb h0.le with hl | ⟨i, hi, hs'⟩
        · exact Or.inl (hs.zone k hk s h0.le hlow fun h => Or.inl (hl.trans (hup h)))
        · rcases lt_or_ge i k with hik | hik
          · exact Or.inr ⟨i, hik, hi, hs'⟩
          · exact Or.inl (hs.zone k hk s h0.le hlow fun _ => Or.inr
              (hs'.2.trans (mul_le_mul_of_nonneg_left (hs.width_anti k i hik) hb.stop_pos.le))) }⟩

end RibbonGraphB.ScreenShear

end
