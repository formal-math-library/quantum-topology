/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedLeg

/-!
# Where two staged lines meet on the screen

The four shears keep the distance on the screen of a point of a line to the origin comparable to
that along the line.  So two staged lines that are seen at one point are there in one zone: they
share the coordinate that the zone keeps, and the moved one is that of two profiles.  These meet
only if the order of the two lines is reversed by the stage, and then their depths compare as
the two lines do at a common value of the kept coordinate.

## Main results

* `RibbonGraphB.ScreenShear.eventually_screen_bounds`: distances on the screen.
* `RibbonGraphB.ScreenShear.eventually_line_injective`: one line is seen without double points.
* `RibbonGraphB.ScreenShear.eventually_meet`: two lines meet where their order is reversed.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace RibbonGraphB.ScreenShear

variable {g : ℕ → ℝ × ℝ} {P ξ : ℝ} {v v' : ℝ × ℝ × ℝ}

/-- A saturation is at most its argument. -/
theorem abs_smoothSaturation_le_abs (η x : ℝ) : |Real.smoothSaturation η x| ≤ |x| := by
  have h0 : Real.smoothSaturation η 0 = 0 := by
    have h := Real.smoothSaturation.neg η 0
    rw [neg_zero] at h
    linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (h0 ▸ Real.smoothSaturation.monotone η h)]
    exact Real.smoothSaturation.le_self η h
  · rw [abs_of_nonpos h, abs_of_nonpos (h0 ▸ Real.smoothSaturation.monotone η h),
      ← Real.smoothSaturation.neg]
    exact Real.smoothSaturation.le_self η (neg_nonneg.2 h)

/-- A profile is at most its steeper line. -/
theorem abs_profile_le (η ξ x a b s : ℝ) : |profile η ξ x a b s| ≤ (|a| + |b|) * |s| := by
  rw [profile, add_mul, ← abs_mul, ← abs_mul]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (fade_mem _ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (fade_mem _ _).2).trans
    (abs_smoothSaturation_le_abs _ _)

/-- Every point of a line is in the range of a zone or inside all of them. -/
theorem exists_zone (hP : 1 ≤ P) (x : ℝ) :
    (∃ i < 4, (stage g P ξ i).width / P ≤ x ∧ (i = 0 ∨ x ≤ P * (stage g P ξ i).reach)) ∨
      x ≤ (stage g P ξ 3).width / P := by
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have e : ∀ i, (stage g P ξ i).width / P = P * (stage g P ξ (i + 1)).reach := fun i => by
    rw [width_eq hP₀]
    field_simp
  by_cases h₀ : (stage g P ξ 0).width / P ≤ x
  · exact Or.inl ⟨0, by norm_num, h₀, Or.inl rfl⟩
  by_cases h₁ : (stage g P ξ 1).width / P ≤ x
  · exact Or.inl ⟨1, by norm_num, h₁, Or.inr (e 0 ▸ (not_le.1 h₀).le)⟩
  by_cases h₂ : (stage g P ξ 2).width / P ≤ x
  · exact Or.inl ⟨2, by norm_num, h₂, Or.inr (e 1 ▸ (not_le.1 h₁).le)⟩
  by_cases h₃ : (stage g P ξ 3).width / P ≤ x
  · exact Or.inl ⟨3, by norm_num, h₃, Or.inr (e 2 ▸ (not_le.1 h₂).le)⟩
  · exact Or.inr (not_le.1 h₃).le

theorem kept_screenPoint_of_snd {i : ℕ} {p : ℝ × ℝ × ℝ} {x o m : ℝ}
    (h : p.2 = (screenPoint i x o m).2) : kept i p = o ∧ moved i p = m := by
  unfold kept moved screenPoint at *
  generalize (i % 2 == 1) = b at h ⊢
  cases b <;> simp only [cond_false, cond_true] at h ⊢ <;> simp [h]

theorem abs_kept_le (i : ℕ) (p : ℝ × ℝ × ℝ) : |kept i p| ≤ ‖p.2‖ := by
  unfold kept
  cases i % 2 == 1
  · exact norm_snd_le p.2
  · exact norm_fst_le p.2

theorem norm_snd_le_add (i : ℕ) (p : ℝ × ℝ × ℝ) : ‖p.2‖ ≤ |kept i p| + |moved i p| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold kept moved
  cases i % 2 == 1 <;> simp [abs_nonneg, le_add_iff_nonneg_left, le_add_iff_nonneg_right]

/-- **Distances on the screen** along a staged line are comparable to those along the line. -/
theorem eventually_screen_bounds (hv : v.1 ≠ 0) (ha : ∀ i < 4, moved i (state g v i) ≠ 0)
    (ho : ∀ i < 4, kept i (state g v i) ≠ 0) :
    ∃ c > 0, ∃ K > 0, ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ → ∀ s : ℝ,
      c * |s| ≤ ‖(staged g P ξ 1 (s • v)).2‖ ∧ ‖(staged g P ξ 1 (s • v)).2‖ ≤ K * |s| := by
  set k := fun i => |kept i (state g v i)|
  set t := fun i => |moved i (state g v i)| + |gain g v i|
  have hk : ∀ i < 4, min (min (k 0) (k 1)) (min (k 2) (k 3)) ≤ k i := fun i hi => by
    interval_cases i <;> simp
  have ht : ∀ i < 4, k i + t i ≤ (k 0 + t 0) + (k 1 + t 1) + (k 2 + t 2) + (k 3 + t 3) + 1 :=
    fun i hi => by
      have : ∀ j, 0 ≤ k j + t j := fun j => by positivity
      interval_cases i <;> linarith [this 0, this 1, this 2, this 3]
  refine ⟨min (min (k 0) (k 1)) (min (k 2) (k 3)), ?_,
    (k 0 + t 0) + (k 1 + t 1) + (k 2 + t 2) + (k 3 + t 3) + 1, ?_,
    (eventually_zones (g := g) v hv ha (C := 1) one_pos).and
      (eventually_ge_atTop 1) |>.mono fun P hP ξ hξ s => ?_⟩
  · exact lt_min (lt_min (abs_pos.2 (ho 0 (by norm_num))) (abs_pos.2 (ho 1 (by norm_num))))
      (lt_min (abs_pos.2 (ho 2 (by norm_num))) (abs_pos.2 (ho 3 (by norm_num))))
  · positivity
  obtain ⟨⟨-, hzone, hcore⟩, hP₁⟩ := And.intro (hP.1 ξ hξ) hP.2
  rcases exists_zone (g := g) (ξ := ξ) hP₁ |s * v.1| with ⟨i, hi, hl, hu⟩ | h
  · have e := hzone i hi s (by simpa using hl) (by simpa using hu)
    obtain ⟨e₁, e₂⟩ := kept_screenPoint_of_snd (i := i) (congrArg Prod.snd e)
    have l₁ := abs_kept_le i (staged g P ξ 1 (s • v))
    have l₂ := norm_snd_le_add i (staged g P ξ 1 (s • v))
    rw [e₁, abs_mul] at l₁
    rw [e₁, e₂, abs_mul] at l₂
    have hp := abs_profile_le (stage g P ξ i).width (stage g P ξ i).reach v.1
      (moved i (state g v i)) (gain g v i) s
    refine ⟨le_trans ?_ l₁, l₂.trans ?_⟩
    · rw [mul_comm |s|]
      exact mul_le_mul_of_nonneg_right (hk i hi) (abs_nonneg s)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht i hi) (abs_nonneg s))
      simp only [k, t, add_mul] at hp ⊢
      linarith [mul_comm |s| |kept i (state g v i)|]
  · have e := hcore s (by simpa using h)
    obtain ⟨hm, hk'⟩ := moved_state_succ (g := g) (v := v) 3
    have l₁ := abs_kept_le 3 (s • state g v 4)
    have l₂ := norm_snd_le_add 3 (s • state g v 4)
    have s₁ : kept 3 (s • state g v 4) = s * kept 3 (state g v 3) := by
      rw [← hk']
      rfl
    have s₂ : moved 3 (s • state g v 4) = s * (moved 3 (state g v 3) + gain g v 3) := by
      rw [← hm]
      rfl
    rw [s₁, abs_mul] at l₁
    rw [s₁, s₂, abs_mul, abs_mul] at l₂
    rw [e]
    refine ⟨le_trans ?_ l₁, l₂.trans ?_⟩
    · rw [mul_comm |s|]
      exact mul_le_mul_of_nonneg_right (hk 3 (by norm_num)) (abs_nonneg s)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht 3 (by norm_num)) (abs_nonneg s))
      rw [← mul_add, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
      exact add_le_add le_rfl (abs_add_le _ _)

/-- **Two lines seen at one point are in one zone**, or both inside all of them. -/
theorem eventually_common_zone (hv : v.1 ≠ 0) (hv' : v'.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0) (ha' : ∀ i < 4, moved i (state g v' i) ≠ 0)
    (ho : ∀ i < 4, kept i (state g v i) ≠ 0) (ho' : ∀ i < 4, kept i (state g v' i) ≠ 0) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ → ∀ s s' : ℝ,
      (staged g P ξ 1 (s • v)).2 = (staged g P ξ 1 (s' • v')).2 →
      (∃ i < 4, s * kept i (state g v i) = s' * kept i (state g v' i) ∧
        IsZoned (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
          (gain g v i) ∧
        IsZoned (stage g P ξ i).width (stage g P ξ i).reach v'.1 (moved i (state g v' i))
          (gain g v' i) ∧
        profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
            (gain g v i) s =
          profile (stage g P ξ i).width (stage g P ξ i).reach v'.1 (moved i (state g v' i))
            (gain g v' i) s') ∨
        s * kept 3 (state g v 3) = s' * kept 3 (state g v' 3) ∧
          s * (moved 3 (state g v 3) + gain g v 3) =
            s' * (moved 3 (state g v' 3) + gain g v' 3) := by
  obtain ⟨c, hc, K, hK, hb⟩ := eventually_screen_bounds hv ha ho
  obtain ⟨c', hc', K', hK', hb'⟩ := eventually_screen_bounds hv' ha' ho'
  set C := max 1 (max (K / c' * (|v'.1| / |v.1|)) (K' / c * (|v.1| / |v'.1|)))
  have hC : 0 < C := lt_max_of_lt_left one_pos
  filter_upwards [hb, hb', eventually_zones (g := g) v hv ha hC,
    eventually_zones (g := g) v' hv' ha' hC, eventually_ge_atTop 1]
    with P b b' z z' hP ξ hξ s s' e
  obtain ⟨hz, hzone, hcore⟩ := z ξ hξ
  obtain ⟨hz', hzone', hcore'⟩ := z' ξ hξ
  -- the distances along the lines are comparable
  have hx : 0 < |v.1| := abs_pos.2 hv
  have hx' : 0 < |v'.1| := abs_pos.2 hv'
  have h₁ : |s' * v'.1| ≤ C * |s * v.1| := by
    have h := (b' ξ hξ s').1.trans (e ▸ (b ξ hξ s).2)
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity))
    rw [show K / c' * (|v'.1| / |v.1|) * (|s| * |v.1|) = K * |s| / c' * |v'.1| by field_simp]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hc').2 ?_) hx'.le
    rwa [mul_comm]
  have h₂ : |s * v.1| ≤ C * |s' * v'.1| := by
    have h := (b ξ hξ s).1.trans (e.symm ▸ (b' ξ hξ s').2)
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity))
    rw [show K' / c * (|v.1| / |v'.1|) * (|s'| * |v'.1|) = K' * |s'| / c * |v.1| by field_simp]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).2 ?_) hx.le
    rwa [mul_comm]
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  rcases exists_zone (g := g) (ξ := ξ) hP |s * v.1| with ⟨i, hi, hl, hu⟩ | hin
  · refine Or.inl ⟨i, hi, ?_⟩
    have hw := (width_pos (g := g) hP₀ hξ i).le
    have e₁ := hzone i hi s ((div_le_div_of_nonneg_left hw hP₀
      (le_mul_of_one_le_left hP₀.le hC₁)).trans hl) (hu.imp_right fun h => h.trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP₀.le hC₁)
          (reach_pos hP₀ hξ i).le))
    have e₂ := hzone' i hi s' (by
      rw [mul_comm C P, ← div_div, div_le_iff₀ hC, mul_comm]
      exact hl.trans h₂) (hu.imp_right fun h => by
        rw [mul_assoc]
        exact h₁.trans (mul_le_mul_of_nonneg_left h hC.le))
    obtain ⟨a₁, a₂⟩ := kept_screenPoint_of_snd (i := i) (congrArg Prod.snd e₁)
    obtain ⟨a₃, a₄⟩ := kept_screenPoint_of_snd (i := i) (congrArg Prod.snd e₂)
    have ek : kept i (staged g P ξ 1 (s • v)) = kept i (staged g P ξ 1 (s' • v')) := by
      simp only [kept, e]
    have em : moved i (staged g P ξ 1 (s • v)) = moved i (staged g P ξ 1 (s' • v')) := by
      simp only [moved, e]
    rw [a₁, a₃] at ek
    rw [a₂, a₄] at em
    exact ⟨ek, hz i hi, hz' i hi, em⟩
  · refine Or.inr ?_
    have hw := (width_pos (g := g) hP₀ hξ 3).le
    have e₁ := hcore s (hin.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hw hC₁) hP₀.le))
    have e₂ := hcore' s' (by
      rw [mul_div_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left hin hC.le))
    rw [e₁, e₂] at e
    obtain ⟨hm, hk⟩ := moved_state_succ (g := g) (v := v) 3
    obtain ⟨hm', hk'⟩ := moved_state_succ (g := g) (v := v') 3
    rw [← hk, ← hk', ← hm, ← hm']
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **One line is seen without double points.** -/
theorem eventually_line_injective (hv : v.1 ≠ 0) (ha : ∀ i < 4, moved i (state g v i) ≠ 0)
    (ho : ∀ i < 4, kept i (state g v i) ≠ 0) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
      Function.Injective fun s : ℝ => (staged g P ξ 1 (s • v)).2 := by
  filter_upwards [eventually_common_zone hv hv ha ha ho ho] with P hP ξ hξ s s' e
  rcases hP ξ hξ s s' e with ⟨i, hi, h, -⟩ | ⟨h, -⟩
  · exact mul_right_cancel₀ (ho i hi) h
  · exact mul_right_cancel₀ (ho 3 (by norm_num)) h

/-- The slopes before and after the stage `i`, for each unit of the kept coordinate. -/
def slopes (g : ℕ → ℝ × ℝ) (v : ℝ × ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  (moved i (state g v i) / |kept i (state g v i)|,
    (moved i (state g v i) + gain g v i) / |kept i (state g v i)|)

/-- **Two lines meet where their order is reversed**, and there one kept coordinate is shared,
one of the saturations is not linear and one of the lines is not yet beyond the fading. -/
theorem eventually_meet (hv : v.1 ≠ 0) (hv' : v'.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0) (ha' : ∀ i < 4, moved i (state g v' i) ≠ 0)
    (ho : ∀ i < 4, kept i (state g v i) ≠ 0) (ho' : ∀ i < 4, kept i (state g v' i) ≠ 0)
    (hne : ∀ i < 4, 0 < kept i (state g v i) * kept i (state g v' i) →
      (slopes g v i).1 ≠ (slopes g v' i).1 ∧ (slopes g v i).2 ≠ (slopes g v' i).2) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ → ∀ s s' : ℝ, 0 < s → 0 < s' →
      (staged g P ξ 1 (s • v)).2 = (staged g P ξ 1 (s' • v')).2 →
      ∃ i < 4, 0 < kept i (state g v i) * kept i (state g v' i) ∧
        s * kept i (state g v i) = s' * kept i (state g v' i) ∧
        ((slopes g v i).1 - (slopes g v' i).1) * ((slopes g v i).2 - (slopes g v' i).2) < 0 ∧
        ((stage g P ξ i).width < s * |gain g v i| ∨ (stage g P ξ i).width < s' * |gain g v' i|) ∧
        (s * |v.1| < 2 * (stage g P ξ i).reach ∨ s' * |v'.1| < 2 * (stage g P ξ i).reach) := by
  have hwide : ∀ᶠ P : ℝ in atTop, ∀ i ∈ Finset.range 4,
      0 < kept i (state g v i) * kept i (state g v' i) →
      4 * max (|v.1| / |kept i (state g v i)|) (|v'.1| / |kept i (state g v' i)|) <
        P ^ 2 * |(slopes g v i).1 - (slopes g v' i).1| :=
    (Finset.eventually_all _).2 fun i hi => by
      by_cases h : 0 < kept i (state g v i) * kept i (state g v' i)
      · filter_upwards [((tendsto_pow_atTop two_ne_zero).atTop_mul_const (abs_pos.2 (sub_ne_zero.2
          (hne i (Finset.mem_range.1 hi) h).1))).eventually_gt_atTop _] with P hP _ using hP
      · exact Eventually.of_forall fun P h' => absurd h' h
  filter_upwards [eventually_common_zone hv hv' ha ha' ho ho', hwide, eventually_gt_atTop 0,
    eventually_ge_atTop 1] with P hP hwide hP₀ hP₁ ξ hξ s s' hs hs' e
  have hsame : ∀ {i}, i < 4 → s * kept i (state g v i) = s' * kept i (state g v' i) →
      0 < kept i (state g v i) * kept i (state g v' i) ∧
        s * |kept i (state g v i)| = s' * |kept i (state g v' i)| := fun {i} hi h => by
    refine ⟨pos_of_mul_pos_right ?_ (mul_pos hs hs').le, ?_⟩
    · rw [show s * s' * (kept i (state g v i) * kept i (state g v' i)) =
        (s * kept i (state g v i)) * (s' * kept i (state g v' i)) by ring, ← h]
      exact mul_self_pos.2 (mul_ne_zero hs.ne' (ho i hi))
    · rw [← abs_of_pos hs, ← abs_of_pos hs', ← abs_mul, ← abs_mul, h]
  rcases hP ξ hξ s s' e with ⟨i, hi, hk, hz, hz', hm⟩ | ⟨hk, hm⟩
  · obtain ⟨hpos, habs⟩ := hsame hi hk
    obtain ⟨n₁, n₂⟩ := hne i hi hpos
    -- two straight lines have no common point
    have hlines : ∀ a a' : ℝ, a / |kept i (state g v i)| ≠ a' / |kept i (state g v' i)| →
        a * s ≠ a' * s' := fun a a' hd he => by
      refine hd ?_
      rw [div_eq_div_iff (abs_pos.2 (ho i hi)).ne' (abs_pos.2 (ho' i hi)).ne']
      refine mul_left_cancel₀ (mul_pos hs hs').ne' ?_
      linear_combination (s' * |kept i (state g v' i)|) * he - (s' * a') * habs
    have hfar : s * |v.1| < 2 * (stage g P ξ i).reach ∨
        s' * |v'.1| < 2 * (stage g P ξ i).reach := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      have hf : ∀ {u x a b : ℝ}, 0 < u → 2 * (stage g P ξ i).reach ≤ u * |x| →
          profile (stage g P ξ i).width (stage g P ξ i).reach x a b u = a * u :=
        fun {u x a b} hu h => by
          rw [profile, fade_eq_zero hz.reach_pos, zero_mul, add_zero]
          rwa [abs_mul, abs_of_pos hu, mul_comm |x|]
      rw [hf hs hcon.1, hf hs' hcon.2] at hm
      exact hlines _ _ n₁ hm
    have hnear : (stage g P ξ i).width < s * |gain g v i| ∨
        (stage g P ξ i).width < s' * |gain g v' i| := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      have hr : (stage g P ξ i).width ≤ (stage g P ξ i).reach := by
        rw [reach_eq hP₀]
        exact le_mul_of_one_le_left hz.width_pos.le (one_le_pow₀ hP₁)
      have hl : ∀ {u x a b : ℝ}, 0 < u → u * |b| ≤ (stage g P ξ i).width →
          IsZoned (stage g P ξ i).width (stage g P ξ i).reach x a b →
            profile (stage g P ξ i).width (stage g P ξ i).reach x a b u = (a + b) * u :=
        fun {u x a b} hu h hz => by
          rcases hz.saturated with rfl | hb
          · simp [profile, Real.smoothSaturation.of_abs_le hz.width_pos (x := 0)
              (by simp [hz.width_pos.le])]
          · rw [profile_of_le hz.reach_pos, Real.smoothSaturation.of_abs_le hz.width_pos]
            · ring
            · rwa [abs_mul, abs_of_pos hu, mul_comm |b|]
            · rw [abs_mul, abs_of_pos hu]
              refine le_of_mul_le_mul_right ?_ (abs_pos.2 (show b ≠ 0 by
                rintro rfl; simp at hb; linarith [abs_nonneg x, hz.width_pos,
                  mul_nonneg (mul_nonneg three_pos.le hz.width_pos.le) (abs_nonneg x)]))
              have h₁ := mul_le_mul_of_nonneg_left h (abs_nonneg x)
              have h₂ := mul_nonneg hz.width_pos.le (abs_nonneg x)
              linarith
      rw [hl hs hcon.1 hz, hl hs' hcon.2 hz'] at hm
      exact hlines _ _ n₂ hm
    refine ⟨i, hi, hpos, hk, lt_of_not_ge fun hge => ?_, hnear, hfar⟩
    have hp := mul_self_pos.2 (sub_ne_zero.2 n₁)
    have hgt : 0 < ((slopes g v i).1 - (slopes g v' i).1) *
        ((slopes g v i).2 - (slopes g v' i).2) :=
      hge.lt_of_ne' (mul_ne_zero (sub_ne_zero.2 n₁) (sub_ne_zero.2 n₂))
    have hw := hwide i (Finset.mem_range.2 hi) hpos
    have hreach := reach_eq (g := g) (ξ := ξ) hP₀ i
    have hwp := width_pos (g := g) hP₀ hξ i
    have key : ∀ d : ℝ, |d| = |(slopes g v i).1 - (slopes g v' i).1| → 0 < d →
        4 * (stage g P ξ i).width * max (abs (v.1 / |kept i (state g v i)|))
          (abs (v'.1 / |kept i (state g v' i)|)) < (stage g P ξ i).reach * d := fun d hd hd0 => by
      rw [hreach, abs_div, abs_div, abs_abs, abs_abs, ← abs_of_pos hd0, hd]
      linarith [mul_lt_mul_of_pos_left hw hwp]
    rcases lt_or_gt_of_ne n₁ with hlt | hlt
    · refine (profile_lt hz hz' (abs_pos.2 (ho i hi)) (abs_pos.2 (ho' i hi)) hs habs hlt
        (sub_neg.1 (neg_of_mul_pos_right hgt (sub_neg.2 hlt).le)) (key _ ?_ (sub_pos.2 hlt))).ne hm
      exact abs_sub_comm _ _
    · refine (profile_lt hz' hz (abs_pos.2 (ho' i hi)) (abs_pos.2 (ho i hi)) hs' habs.symm hlt
        (sub_pos.1 (pos_of_mul_pos_right hgt (sub_pos.2 hlt).le)) ?_).ne hm.symm
      rw [max_comm]
      exact key _ rfl (sub_pos.2 hlt)
  · obtain ⟨hpos, habs⟩ := hsame (i := 3) (by norm_num) hk
    refine absurd ?_ (hne 3 (by norm_num) hpos).2
    show _ / _ = _ / _
    rw [div_eq_div_iff (abs_pos.2 (ho 3 (by norm_num))).ne'
      (abs_pos.2 (ho' 3 (by norm_num))).ne']
    refine mul_left_cancel₀ (mul_pos hs hs').ne' ?_
    linear_combination (s' * |kept 3 (state g v' 3)|) * hm -
      (s' * (moved 3 (state g v' 3) + gain g v' 3)) * habs

end RibbonGraphB.ScreenShear

end
