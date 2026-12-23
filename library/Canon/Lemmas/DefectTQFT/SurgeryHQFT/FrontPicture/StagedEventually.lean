/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedSlabs

/-!
# The ratio of the shears for four staged lines

For four lines in general position one ratio of the shears serves every outer range: each line is
seen by its height, the passes behind turns are out of the way of the lines and of finer passes,
no line has a double point, and two lines meet only where their order is reversed, at an even
stage strictly between the levels of that stage.  So a germ of staged legs has only to choose a
first parameter that is small beside the innermost gap and last parameters beyond the edge.

## Main definitions

* `RibbonGraphB.ScreenShear.gapHeight`: the levels, the edge above all stages.
* `RibbonGraphB.ScreenShear.IsStagedRatio`: what a germ of staged legs asks of the ratio.

## Main results

* `RibbonGraphB.ScreenShear.exists_isStagedRatio`: every large ratio has it, for every range.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace RibbonGraphB.ScreenShear

/-- The levels: the edge above all stages, and one in each gap below a stage. -/
def gapHeight (g : ℕ → ℝ × ℝ) (P ξ edge : ℝ) : ℕ → ℝ
  | 0 => edge
  | n + 1 => (stage g P ξ n).width / P

/-- **A ratio of the shears that serves four lines.**  The edge is at the height `K * ξ`; a first
parameter is at most `small * (stage g P ξ 3).width / P`, and a last one `s` of the line `j` has
`K * ξ < s * |(state g (v j) 0).2.2|`. -/
structure IsStagedRatio (g : ℕ → ℝ × ℝ) (P ξ : ℝ) (v : Fin 4 → ℝ × ℝ × ℝ) (margin : ℝ)
    (low high : Fin 4 → ℝ) (small K : ℝ) (turnTime : Fin 4 → ℕ → ℝ) : Prop where
  pass : ∀ j, IsPass g P ξ (v j) margin (low j) (high j) (turnTime j)
  apart : ∀ j j', ∀ k < 4, ∀ i ≤ k, i % 2 = 1 →
    (stage g P ξ k).width / P *
        |(state g (v j) (k + 1)).2.1 / (state g (v j) (k + 1)).2.2| <
      low j' * (stage g P ξ i).width * |(state g (v j') i).2.1|
  nested : ∀ j j', high j * (stage g P ξ 3).width * |(state g (v j) 3).2.1| <
    low j' * (stage g P ξ 1).width * |(state g (v j') 1).2.1|
  range_le_edge : ξ ≤ K * ξ
  high_le_edge : ∀ j, high j * ξ ≤ K * ξ
  /-- A first parameter is before the windows of the turns. -/
  start_lt : ∀ j s, s ≤ small * (stage g P ξ 3).width / P → s < low j * (stage g P ξ 3).width
  /-- A parameter beyond the edge is behind the windows of the turns. -/
  lt_stop : ∀ j s, K * ξ < s * |(state g (v j) 0).2.2| → high j * (stage g P ξ 1).width ≤ s
  /-- Up to a first parameter the line is linear and low. -/
  core : ∀ j s, |s| ≤ small * (stage g P ξ 3).width / P →
    staged g P ξ 1 (s • v j) = s • state g (v j) 4 ∧
      |legHeight g P ξ (v j) s| < (stage g P ξ 3).width / P
  injective : ∀ j, Function.Injective fun s : ℝ => (staged g P ξ 1 (s • v j)).2
  /-- Two lines meet only where their order is reversed, at an even stage between its levels. -/
  meet : ∀ j j', j ≠ j' → ∀ s, 0 < s → ∀ s', 0 < s' →
    (staged g P ξ 1 (s • v j)).2 = (staged g P ξ 1 (s' • v j')).2 →
      ∃ i < 4, Diagram.Reversed g (v j) (v j') i ∧
        s * kept i (state g (v j) i) = s' * kept i (state g (v j') i) ∧
        (i % 2 = 0 → gapHeight g P ξ (K * ξ) (i + 1) < |(staged g P ξ 1 (s • v j)).2.2| ∧
          |(staged g P ξ 1 (s • v j)).2.2| < gapHeight g P ξ (K * ξ) i)

/-- A meeting at an even stage is strictly between the levels of that stage, in its zone. -/
theorem eventually_height_meet (g : ℕ → ℝ × ℝ) {v v' : ℝ × ℝ × ℝ} (hv : v.1 ≠ 0)
    (hv' : v'.1 ≠ 0) (hmoved : ∀ i < 4, moved i (state g v i) ≠ 0)
    (hkept : ∀ i < 4, kept i (state g v i) ≠ 0) (hkept' : ∀ i < 4, kept i (state g v' i) ≠ 0)
    {K : ℝ} (hK : 2 * |kept 0 (state g v 0)| ≤ K * |v.1|)
    (hK' : 2 * |kept 0 (state g v' 0)| ≤ K * |v'.1|) :
    ∀ᶠ P in atTop, ∀ ξ, 0 < ξ → ∀ i < 4, i % 2 = 0 → ∀ s s', 0 < s → 0 < s' →
      s * kept i (state g v i) = s' * kept i (state g v' i) →
      ((stage g P ξ i).width < s * |gain g v i| ∨ (stage g P ξ i).width < s' * |gain g v' i|) →
      (s * |v.1| < 2 * (stage g P ξ i).reach ∨ s' * |v'.1| < 2 * (stage g P ξ i).reach) →
      gapHeight g P ξ (K * ξ) (i + 1) < |(staged g P ξ 1 (s • v)).2.2| ∧
        |(staged g P ξ 1 (s • v)).2.2| < gapHeight g P ξ (K * ξ) i := by
  classical
  have hx := abs_pos.2 hv
  have hx' := abs_pos.2 hv'
  have hlarge : ∀ R L : ℝ, 0 < R → ∀ᶠ e in atTop, L < e * R := fun R L hR =>
    (eventually_gt_atTop (L / R)).mono fun e he => (div_lt_iff₀ hR).1 he
  have hsize : ∀ᶠ P : ℝ in atTop, ∀ i ∈ Finset.range 4,
      |gain g v i| < P * |kept i (state g v i)| ∧
      |gain g v' i| < P * |kept i (state g v' i)| ∧
      2 * |kept i (state g v i)| < P * |v.1| ∧ 2 * |kept i (state g v' i)| < P * |v'.1| ∧
      |kept i (state g v i)| * |gain g v i| < P * (|kept i (state g v i)| * |v.1|) ∧
      |kept i (state g v i)| * |gain g v' i| < P * (|kept i (state g v' i)| * |v.1|) ∧
      2 * |kept i (state g v' i)| * |v.1| < P * (|kept i (state g v i)| * |v'.1|) :=
    (Finset.eventually_all _).2 fun i hi => by
      have h := abs_pos.2 (hkept i (Finset.mem_range.1 hi))
      have h' := abs_pos.2 (hkept' i (Finset.mem_range.1 hi))
      exact (hlarge _ _ h).and ((hlarge _ _ h').and ((hlarge _ _ hx).and ((hlarge _ _ hx').and
        ((hlarge _ _ (mul_pos h hx)).and ((hlarge _ _ (mul_pos h' hx)).and
          (hlarge _ _ (mul_pos h hx')))))))
  filter_upwards [eventually_ranges (g := g) v hv hmoved one_pos, hsize,
    eventually_gt_atTop (2 : ℝ)] with P hran hsize hP₂ ξ hξ i hi hev s s' hs hs' hk hnear hfar
  obtain ⟨-, hrange, -⟩ := hran ξ hξ
  obtain ⟨b₁, b₂, f₁, f₂, l₁, l₂, u₂⟩ := hsize i (Finset.mem_range.2 hi)
  have hP : 0 < P := by linarith
  have hh : s * |kept i (state g v i)| = s' * |kept i (state g v' i)| := by
    rw [← abs_of_pos hs, ← abs_of_pos hs', ← abs_mul, ← abs_mul, hk]
  set η := (stage g P ξ i).width with hη
  set r := (stage g P ξ i).reach with hr'
  have hw : 0 < η := width_pos hP hξ i
  have hr : 0 < r := reach_pos hP hξ i
  have h₀ : 0 < |kept i (state g v i)| := abs_pos.2 (hkept i hi)
  have h₀' : 0 < |kept i (state g v' i)| := abs_pos.2 (hkept' i hi)
  -- the height and the depth along the line at the meeting
  have hlow : η / P < s * |kept i (state g v i)| ∧ η / (1 * P) ≤ |s * v.1| := by
    rw [one_mul, abs_mul, abs_of_pos hs]
    rcases hnear with h | h
    · refine ⟨(div_lt_iff₀ hP).2 ?_, (div_le_iff₀ hP).2 (le_of_mul_le_mul_left ?_ h₀)⟩
      · linarith [mul_lt_mul_of_pos_left b₁ hs]
      · linarith [mul_lt_mul_of_pos_left h h₀, mul_lt_mul_of_pos_left l₁ hs]
    · refine ⟨(div_lt_iff₀ hP).2 ?_, (div_le_iff₀ hP).2 (le_of_mul_le_mul_left ?_ h₀)⟩
      · rw [hh]
        linarith [mul_lt_mul_of_pos_left b₂ hs']
      · have e : |kept i (state g v i)| * (s * |v.1| * P) =
            s' * (P * (|kept i (state g v' i)| * |v.1|)) := by
          linear_combination (|v.1| * P) * hh
        linarith [mul_lt_mul_of_pos_left h h₀, mul_lt_mul_of_pos_left l₂ hs']
  have hup : i = 0 ∨ |s * v.1| ≤ 1 * P * r := by
    refine Or.inr ?_
    rw [one_mul, abs_mul, abs_of_pos hs]
    rcases hfar with h | h
    · linarith [mul_le_mul_of_nonneg_right hP₂.le hr.le]
    · refine le_of_mul_le_mul_left ?_ (mul_pos h₀ hx')
      have e : |kept i (state g v i)| * |v'.1| * (s * |v.1|) =
          |kept i (state g v' i)| * |v.1| * (s' * |v'.1|) := by
        linear_combination (|v'.1| * |v.1|) * hh
      linarith [mul_lt_mul_of_pos_left h (mul_pos h₀' hx), mul_lt_mul_of_pos_left u₂ hr]
  obtain ⟨z₁, z₂, z₃⟩ := hrange i hi s hlow.2 hup
  have hH : |(staged g P ξ 1 (s • v)).2.2| = s * |kept i (state g v i)| := by
    have := InZone.height_even (⟨z₁, z₂, z₃⟩ : InZone g P ξ v i s) hP hξ hi.le hev
    rw [legHeight] at this
    rw [this, abs_mul, abs_of_pos hs, kept]
    simp [hev]
  rw [hH]
  refine ⟨hlow.1, ?_⟩
  obtain rfl | ⟨m, rfl⟩ : i = 0 ∨ ∃ m, i = m + 1 :=
    (Nat.eq_zero_or_pos i).imp_right fun h => ⟨i - 1, by omega⟩
  · have hξ' : r = ξ := by simp [hr', stage]
    show s * |kept 0 (state g v 0)| < K * ξ
    rw [hξ'] at hfar
    rcases hfar with h | h
    · refine lt_of_mul_lt_mul_right (a := |v.1|) ?_ hx.le
      linarith [mul_lt_mul_of_pos_left h h₀, mul_le_mul_of_nonneg_right hK hξ.le]
    · rw [hh]
      refine lt_of_mul_lt_mul_right (a := |v'.1|) ?_ hx'.le
      linarith [mul_lt_mul_of_pos_left h h₀', mul_le_mul_of_nonneg_right hK' hξ.le]
  · have hmr : P * r = (stage g P ξ m).width / P := by
      rw [eq_div_iff hP.ne', hr', width_eq hP m]
      ring
    show s * |kept (m + 1) (state g v (m + 1))| < (stage g P ξ m).width / P
    rw [← hmr]
    rcases hfar with h | h
    · refine lt_of_mul_lt_mul_right (a := |v.1|) ?_ hx.le
      linarith [mul_lt_mul_of_pos_left h h₀, mul_lt_mul_of_pos_left f₁ hr]
    · rw [hh]
      refine lt_of_mul_lt_mul_right (a := |v'.1|) ?_ hx'.le
      linarith [mul_lt_mul_of_pos_left h h₀', mul_lt_mul_of_pos_left f₂ hr]

/-- **For four lines in general position every large ratio serves every range.** -/
theorem exists_isStagedRatio (g : ℕ → ℝ × ℝ) (v : Fin 4 → ℝ × ℝ × ℝ) (hv : ∀ j, (v j).1 ≠ 0)
    (hmoved : ∀ j, ∀ i < 4, moved i (state g (v j) i) ≠ 0)
    (hkept : ∀ j, ∀ i < 4, kept i (state g (v j) i) ≠ 0)
    (hh : ∀ j, ∀ k ≤ 4, (state g (v j) k).2.2 ≠ 0)
    (hne : ∀ j j', j ≠ j' → ∀ i < 4,
      0 < kept i (state g (v j) i) * kept i (state g (v j') i) →
        (slopes g (v j) i).1 ≠ (slopes g (v j') i).1 ∧
          (slopes g (v j) i).2 ≠ (slopes g (v j') i).2) :
    ∃ low high : Fin 4 → ℝ, ∃ small K : ℝ, (∀ j, 0 < low j) ∧ (∀ j, 0 < high j) ∧ 0 < small ∧
      0 < K ∧ ∀ margin : ℝ, 1 ≤ margin → ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
        ∃ turnTime : Fin 4 → ℕ → ℝ, IsStagedRatio g P ξ v margin low high small K turnTime := by
  classical
  choose low hlow high hhigh hpass using fun j =>
    exists_isPass g (v j) (hv j) (hmoved j) (hh j)
  have hy : ∀ j, ∀ i < 4, i % 2 = 1 → 0 < |(state g (v j) i).2.1| := fun j i hi ho => by
    refine abs_pos.2 ?_
    simpa [kept, ho] using hkept j i hi
  have hlarge : ∀ R L : ℝ, 0 < R → ∀ᶠ e in atTop, L < e * R := fun R L hR =>
    (eventually_gt_atTop (L / R)).mono fun e he => (div_lt_iff₀ hR).1 he
  have hsmall : ∀ R L : ℝ, 0 < L → ∀ᶠ e in 𝓝[>] (0 : ℝ), e * R < L := fun R L hL =>
    (((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds hL)
  obtain ⟨small, hs, hs₁, hs₄, hsl⟩ : ∃ small > 0, (∀ j, small * |(v j).1| < 1) ∧
      (∀ j, small * |(state g (v j) 4).2.2| < 1) ∧ ∀ j, small * 1 < low j := by
    obtain ⟨e, ⟨h₁, h₂, h₃⟩, he⟩ := (((eventually_all.2 fun j => hsmall |(v j).1| 1 one_pos).and
      ((eventually_all.2 fun j => hsmall |(state g (v j) 4).2.2| 1 one_pos).and
        (eventually_all.2 fun j => hsmall 1 _ (hlow j)))).and self_mem_nhdsWithin).exists
    exact ⟨e, he, h₁, h₂, h₃⟩
  obtain ⟨K, hK₁, hKh, hKx⟩ : ∃ K : ℝ, 1 < K ∧ (∀ j, high j < K) ∧
      ∀ j, 2 * |kept 0 (state g (v j) 0)| < K * |(v j).1| :=
    ((eventually_gt_atTop (1 : ℝ)).and ((eventually_all.2 fun j => eventually_gt_atTop (high j)).and
      (eventually_all.2 fun j => hlarge _ _ (abs_pos.2 (hv j))))).exists
  refine ⟨low, high, small, K, hlow, hhigh, hs, by linarith, fun margin hm => ?_⟩
  have hApart : ∀ᶠ P : ℝ in atTop, ∀ j j' : Fin 4, ∀ k ∈ Finset.range 4, ∀ i ∈ Finset.range 4,
      i % 2 = 1 → |(state g (v j) (k + 1)).2.1 / (state g (v j) (k + 1)).2.2| <
        P * (low j' * |(state g (v j') i).2.1|) :=
    eventually_all.2 fun j => eventually_all.2 fun j' => (Finset.eventually_all _).2 fun k _ =>
      (Finset.eventually_all _).2 fun i hi => eventually_imp_distrib_left.2 fun ho =>
        hlarge _ _ (mul_pos (hlow j') (hy j' i (Finset.mem_range.1 hi) ho))
  have hNest : ∀ᶠ P : ℝ in atTop, ∀ j j' : Fin 4, high j * |(state g (v j) 3).2.1| <
      P * (low j' * |(state g (v j') 1).2.1|) :=
    eventually_all.2 fun j => eventually_all.2 fun j' =>
      hlarge _ _ (mul_pos (hlow j') (hy j' 1 (by norm_num) rfl))
  have hStop : ∀ᶠ P : ℝ in atTop, ∀ j, high j * |(state g (v j) 0).2.2| < P * K :=
    eventually_all.2 fun j => hlarge _ _ (by linarith)
  have hMeet : ∀ᶠ P : ℝ in atTop, ∀ j j', j ≠ j' → ∀ ξ : ℝ, 0 < ξ → ∀ s, 0 < s → ∀ s', 0 < s' →
      (staged g P ξ 1 (s • v j)).2 = (staged g P ξ 1 (s' • v j')).2 →
        ∃ i < 4, Diagram.Reversed g (v j) (v j') i ∧
          s * kept i (state g (v j) i) = s' * kept i (state g (v j') i) ∧
          (i % 2 = 0 → gapHeight g P ξ (K * ξ) (i + 1) < |(staged g P ξ 1 (s • v j)).2.2| ∧
            |(staged g P ξ 1 (s • v j)).2.2| < gapHeight g P ξ (K * ξ) i) :=
    eventually_all.2 fun j => eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hjj => by
      filter_upwards [eventually_meet (hv j) (hv j') (hmoved j) (hmoved j') (hkept j) (hkept j')
          (hne j j' hjj),
        eventually_height_meet g (hv j) (hv j') (hmoved j) (hkept j) (hkept j') (hKx j).le
          (hKx j').le] with P h₁ h₂ ξ hξ s hs' s' hs'' e
      obtain ⟨i, hi, hp, hk, hrev, hnear, hfar⟩ := h₁ ξ hξ s s' hs' hs'' e
      exact ⟨i, hi, ⟨hp, hrev⟩, hk, fun hev => h₂ ξ hξ i hi hev s s' hs' hs'' hk hnear hfar⟩
  filter_upwards [eventually_all.2 fun j => hpass j margin (zero_lt_one.trans_le hm),
    eventually_all.2 fun j => eventually_ranges (g := g) (v j) (hv j) (hmoved j) one_pos,
    eventually_all.2 fun j => eventually_line_injective (hv j) (hmoved j) (hkept j),
    hApart, hNest, hStop, hMeet, eventually_gt_atTop (1 : ℝ)]
    with P hP hR hI hA hN hS hM hP₁ ξ hξ
  have hP₀ : 0 < P := zero_lt_one.trans hP₁
  choose t ht using fun j => hP j ξ hξ
  have hw : ∀ i, 0 < (stage g P ξ i).width := width_pos hP₀ hξ
  have hanti : ∀ i k, i ≤ k → (stage g P ξ k).width ≤ (stage g P ξ i).width := fun i k h =>
    div_le_div_of_nonneg_left hξ.le (pow_pos hP₀ _) (pow_le_pow_right₀ hP₁.le (by omega))
  refine ⟨t, {
    pass := ht
    apart := fun j j' k hk i hik ho => ?_
    nested := fun j j' => ?_
    range_le_edge := le_mul_of_one_le_left hξ.le hK₁.le
    high_le_edge := fun j => mul_le_mul_of_nonneg_right (hKh j).le hξ.le
    start_lt := fun j s hs₀ => ?_
    lt_stop := fun j s hs₀ => ?_
    core := fun j s hs₀ => ?_
    injective := fun j => hI j ξ hξ
    meet := fun j j' hjj s hs₀ s' hs₀' e => hM j j' hjj ξ hξ s hs₀ s' hs₀' e }⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hP₀]
    refine (mul_le_mul_of_nonneg_right (hanti i k hik) (abs_nonneg _)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left (hA j j' k (Finset.mem_range.2 hk) i
      (Finset.mem_range.2 (by omega)) ho) (hw i)).trans_eq ?_
    ring
  · have e : P * (stage g P ξ 3).width ≤ (stage g P ξ 1).width := by
      refine le_trans ?_ (hanti 1 2 (by norm_num))
      rw [width_eq hP₀ 2, reach_eq hP₀, ← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hP₁.le (by norm_num)) (hw _).le
    have h₁ := mul_lt_mul_of_pos_left (hN j j') (hw 3)
    have h₂ := mul_le_mul_of_nonneg_left e
      (mul_nonneg (hlow j').le (abs_nonneg (state g (v j') 1).2.1))
    linarith
  · refine hs₀.trans_lt ((div_le_self (mul_pos hs (hw 3)).le hP₁.le).trans_lt ?_)
    exact mul_lt_mul_of_pos_right (mul_one small ▸ hsl j) (hw 3)
  · have h0 : 0 < |(state g (v j) 0).2.2| := abs_pos.2 (hh j 0 (by norm_num))
    refine le_of_mul_le_mul_right (le_trans ?_ hs₀.le) h0
    have hle : (stage g P ξ 1).width * P ≤ ξ := by
      simp only [stage]
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hP₀ _)]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hP₁.le (by norm_num)) hξ.le
    have h₁ := mul_lt_mul_of_pos_right (hS j) (hw 1)
    have h₂ := mul_le_mul_of_nonneg_left hle (zero_le_one.trans hK₁.le)
    linarith
  · obtain ⟨-, -, hcore⟩ := hR j ξ hξ
    have hd : 0 ≤ (stage g P ξ 3).width / P := (div_pos (hw 3) hP₀).le
    have h₁ : |s * (v j).1| ≤ 1 * (stage g P ξ 3).width / P := by
      rw [one_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right hs₀ (abs_nonneg _)).trans ?_
      rw [mul_div_assoc, mul_right_comm]
      exact mul_le_of_le_one_left hd (hs₁ j).le
    obtain ⟨c₁, c₂⟩ := hcore s h₁
    have e := staged_core hP₀ hξ c₁ c₂
    refine ⟨e, ?_⟩
    rw [legHeight, e, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_right hs₀ (abs_nonneg _)).trans_lt ?_
    rw [mul_div_assoc, mul_right_comm]
    exact mul_lt_of_lt_one_left (div_pos (hw 3) hP₀) (hs₄ j)

/-- A higher edge serves as well. -/
theorem IsStagedRatio.mono_edge {g : ℕ → ℝ × ℝ} {P ξ : ℝ} {v : Fin 4 → ℝ × ℝ × ℝ} {margin : ℝ}
    {low high : Fin 4 → ℝ} {small K K' : ℝ} {turnTime : Fin 4 → ℕ → ℝ}
    (h : IsStagedRatio g P ξ v margin low high small K turnTime) (hξ : 0 ≤ ξ) (hK : K ≤ K') :
    IsStagedRatio g P ξ v margin low high small K' turnTime :=
  have hle : K * ξ ≤ K' * ξ := mul_le_mul_of_nonneg_right hK hξ
  { h with
    range_le_edge := h.range_le_edge.trans hle
    high_le_edge := fun j => (h.high_le_edge j).trans hle
    lt_stop := fun j s hs => h.lt_stop j s (hle.trans_lt hs)
    meet := fun j j' hj s hs s' hs' e => by
      obtain ⟨i, hi, h₁, h₂, h₃⟩ := h.meet j j' hj s hs s' hs' e
      refine ⟨i, hi, h₁, h₂, fun hev => ?_⟩
      cases i with
      | zero => exact ⟨(h₃ hev).1, (h₃ hev).2.trans_le hle⟩
      | succ m => exact h₃ hev }

end RibbonGraphB.ScreenShear

end
