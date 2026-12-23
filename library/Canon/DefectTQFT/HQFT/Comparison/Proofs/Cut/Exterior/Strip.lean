/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout

/-!
# A collapsed strip opened to a rectangle

A segment collapsed to a point is the apex of a triangle.  A piecewise linear map opens the
triangle to a rectangle of the same width, so that the halves of the slanted sides next to the
apex become the side of the rectangle at the apex.  Along an arc the times of the rectangle run
from those of the box of the arc at this side to the shifted times of the book at the other.

## Main definitions

* `FieldTheoryResults.CutExterior.openU`, `openV`, `closeS`, `closeY`: the opening and its inverse.
* `FieldTheoryResults.CutExterior.shiftTime`: the time moved off the ends.
* `FieldTheoryResults.CutExterior.mixTime`: the time in the rectangle of an arc.

## Main results

* `FieldTheoryResults.CutExterior.close_open`, `open_close`: the opening is a bijection.
* `FieldTheoryResults.CutExterior.exists_mixTime_eq`, `strictMono_mixTime`: so are the times.
-/

open Set

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The width of a strip about a hole. -/
def stripWidth : ℝ :=
  1 / 80

/-- A number brought between `-δ` and `δ`. -/
def clip (δ x : ℝ) : ℝ :=
  max (-δ) (min x δ)

theorem clip_of_abs_le {δ x : ℝ} (h : |x| ≤ δ) : clip δ x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [clip, min_eq_left h₂, max_eq_right h₁]

theorem clip_of_le {δ x : ℝ} (h₀ : 0 ≤ δ) (h : δ ≤ x) : clip δ x = δ := by
  rw [clip, min_eq_right h, max_eq_right (by linarith)]

theorem clip_of_le_neg {δ x : ℝ} (h₀ : 0 ≤ δ) (h : x ≤ -δ) : clip δ x = -δ := by
  rw [clip, min_eq_left (by linarith), max_eq_left h]

/-- The abscissa of an opened point. -/
def openU (s y : ℝ) : ℝ :=
  max (s - |y|) (2 * s - stripWidth)

/-- The ordinate of an opened point, as a part of the half height. -/
def openV (s y : ℝ) : ℝ :=
  (y + clip (stripWidth - s) y) / stripWidth

/-- The abscissa of a closed point. -/
def closeS (u v : ℝ) : ℝ :=
  min (u + stripWidth * |v| / 2) ((u + stripWidth) / 2)

/-- The ordinate of a closed point. -/
def closeY (u v : ℝ) : ℝ :=
  stripWidth * v - clip (stripWidth - u) (stripWidth * v) / 2

/-- The two linear pieces of the opening. -/
theorem open_eq {s y : ℝ} (hs : s ≤ stripWidth) :
    (|y| + s ≤ stripWidth ∧ openU s y = s - |y| ∧ openV s y = 2 * y / stripWidth) ∨
    (stripWidth ≤ |y| + s ∧ openU s y = 2 * s - stripWidth ∧
      ((0 ≤ y ∧ openV s y = (y + stripWidth - s) / stripWidth) ∨
        (y ≤ 0 ∧ openV s y = (y - stripWidth + s) / stripWidth))) := by
  rcases le_total (|y| + s) stripWidth with h | h
  · refine Or.inl ⟨h, max_eq_left (by linarith), ?_⟩
    rw [openV, clip_of_abs_le (by linarith)]
    ring
  · refine Or.inr ⟨h, max_eq_right (by linarith), ?_⟩
    rcases le_total 0 y with hy' | hy'
    · rw [abs_of_nonneg hy'] at h
      exact Or.inl ⟨hy', by rw [openV, clip_of_le (by linarith) (by linarith)]; ring⟩
    · rw [abs_of_nonpos hy'] at h
      exact Or.inr ⟨hy', by rw [openV, clip_of_le_neg (by linarith) (by linarith)]; ring⟩

/-- The two linear pieces of the closing. -/
theorem close_eq {u v : ℝ} (hu : u ∈ Icc 0 stripWidth) :
    (u + stripWidth * |v| ≤ stripWidth ∧ closeS u v = u + stripWidth * |v| / 2 ∧
      closeY u v = stripWidth * v / 2) ∨
    (stripWidth ≤ u + stripWidth * |v| ∧ closeS u v = (u + stripWidth) / 2 ∧
      ((0 ≤ v ∧ closeY u v = stripWidth * v - (stripWidth - u) / 2) ∨
        (v ≤ 0 ∧ closeY u v = stripWidth * v + (stripWidth - u) / 2))) := by
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  have e : |stripWidth * v| = stripWidth * |v| := by rw [abs_mul, abs_of_pos hw]
  rcases le_total (u + stripWidth * |v|) stripWidth with h | h
  · refine Or.inl ⟨h, min_eq_left (by linarith), ?_⟩
    rw [closeY, clip_of_abs_le (by linarith)]
    ring
  · refine Or.inr ⟨h, min_eq_right (by linarith), ?_⟩
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at h
      exact Or.inl ⟨hv, by rw [closeY, clip_of_le (by linarith [hu.2]) (by linarith)]⟩
    · rw [abs_of_nonpos hv] at h
      refine Or.inr ⟨hv, ?_⟩
      rw [closeY, clip_of_le_neg (by linarith [hu.2]) (by linarith)]
      ring

/-- **The rectangle goes back to the triangle, and closing is undone by opening.** -/
theorem open_close {u v : ℝ} (hu : u ∈ Icc 0 stripWidth) (hv : |v| ≤ 1) :
    |closeY u v| ≤ closeS u v ∧ closeS u v ≤ stripWidth ∧
      openU (closeS u v) (closeY u v) = u ∧ openV (closeS u v) (closeY u v) = v := by
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  have e : |stripWidth * v| = stripWidth * |v| := by rw [abs_mul, abs_of_pos hw]
  have hv' : stripWidth * |v| ≤ stripWidth := mul_le_of_le_one_right hw.le hv
  rcases close_eq (v := v) hu with ⟨h, hs, hy⟩ | ⟨h, hs, ⟨hv₀, hy⟩ | ⟨hv₀, hy⟩⟩ <;> rw [hs, hy]
  · have ey : |stripWidth * v / 2| = stripWidth * |v| / 2 := by rw [abs_div, e]; norm_num
    refine ⟨by linarith [hu.1, ey], by linarith [hu.1, abs_nonneg (stripWidth * v)], ?_, ?_⟩
    · rw [openU, ey, max_eq_left] <;> linarith
    · rw [openV, clip_of_abs_le (by rw [ey]; linarith)]
      field_simp
      ring
  · rw [abs_of_nonneg hv₀] at h hv'
    have hy₀ : 0 ≤ stripWidth * v - (stripWidth - u) / 2 := by linarith [hu.2]
    refine ⟨by rw [abs_of_nonneg hy₀]; linarith, by linarith [hu.2], ?_, ?_⟩
    · rw [openU, abs_of_nonneg hy₀, max_eq_right] <;> linarith
    · rw [openV, clip_of_le (by linarith [hu.2]) (by linarith)]
      field_simp
      ring
  · rw [abs_of_nonpos hv₀] at h hv'
    have hy₀ : stripWidth * v + (stripWidth - u) / 2 ≤ 0 := by linarith [hu.2]
    refine ⟨by rw [abs_of_nonpos hy₀]; linarith, by linarith [hu.2], ?_, ?_⟩
    · rw [openU, abs_of_nonpos hy₀, max_eq_right] <;> linarith
    · rw [openV, clip_of_le_neg (by linarith [hu.2]) (by linarith)]
      field_simp
      ring

/-- **The triangle goes to the rectangle, and opening is undone by closing.** -/
theorem close_open {s y : ℝ} (hy : |y| ≤ s) (hs : s ≤ stripWidth) :
    openU s y ∈ Icc 0 stripWidth ∧ |openV s y| ≤ 1 ∧
      closeS (openU s y) (openV s y) = s ∧ closeY (openU s y) (openV s y) = y := by
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  have h0 := abs_nonneg y
  rcases open_eq (y := y) hs with ⟨h, hu, hv⟩ | ⟨h, hu, ⟨hy₀, hv⟩ | ⟨hy₀, hv⟩⟩ <;> rw [hu, hv]
  · have hy2 : |y| * 2 ≤ stripWidth := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw, abs_mul]
      norm_num
      linarith
    · rw [closeS, abs_div, abs_of_pos hw, abs_mul, min_eq_left] <;> field_simp <;> norm_num <;>
        linarith
    · rw [closeY, mul_div_cancel₀ _ hw.ne', clip_of_abs_le (by rw [abs_mul]; norm_num; linarith)]
      ring
  · rw [abs_of_nonneg hy₀] at h hy
    have hnum : 0 ≤ y + stripWidth - s := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw, abs_of_nonneg hnum]
      linarith
    · rw [closeS, abs_div, abs_of_pos hw, abs_of_nonneg hnum, min_eq_right] <;> field_simp <;>
        linarith
    · rw [closeY, mul_div_cancel₀ _ hw.ne', clip_of_le (by linarith) (by linarith)]
      ring
  · rw [abs_of_nonpos hy₀] at h hy
    have hnum : y - stripWidth + s ≤ 0 := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw, abs_of_nonpos hnum]
      linarith
    · rw [closeS, abs_div, abs_of_pos hw, abs_of_nonpos hnum, min_eq_right] <;> field_simp <;>
        linarith
    · rw [closeY, mul_div_cancel₀ _ hw.ne', clip_of_le_neg (by linarith) (by linarith)]
      ring

/-- Inside the triangle the opened point is inside the rectangle or on its far side. -/
theorem open_pos {s y : ℝ} (hy : |y| < s) (hs : s ≤ stripWidth) :
    0 < openU s y ∧ |openV s y| < 1 := by
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hy
  refine ⟨lt_max_of_lt_left (by linarith), ?_⟩
  rw [openV, abs_div, abs_of_pos hw, div_lt_one hw, abs_lt]
  constructor <;> unfold clip
  · linarith [le_max_left (-(stripWidth - s)) (min y (stripWidth - s))]
  · have : max (-(stripWidth - s)) (min y (stripWidth - s)) ≤ stripWidth - s :=
      max_le (by linarith) (min_le_right _ _)
    linarith

/-- At the far side only the scale changes. -/
theorem open_width (y : ℝ) :
    openU stripWidth y = stripWidth ∧ openV stripWidth y = y / stripWidth := by
  refine ⟨?_, ?_⟩
  · rw [openU, max_eq_right] <;> linarith [abs_nonneg y]
  · rw [openV, sub_self, clip]
    norm_num

theorem continuous_openU : Continuous fun x : ℝ × ℝ => openU x.1 x.2 := by
  unfold openU
  fun_prop

theorem continuous_openV : Continuous fun x : ℝ × ℝ => openV x.1 x.2 := by
  unfold openV clip
  fun_prop

/-! ### Times -/

/-- One at the time `0`, falling to `0` at the time `1 / 4`. -/
def ease (T : ℝ) : ℝ :=
  max 0 (1 - 4 * T)

theorem ease_of_ge {T : ℝ} (h : 1 / 4 ≤ T) : ease T = 0 :=
  max_eq_left (by linarith)

theorem ease_of_le {T : ℝ} (h : T ≤ 1 / 4) : ease T = 1 - 4 * T :=
  max_eq_right (by linarith)

/-- The time of a run of `r` turns moved off both ends by `R / 8`. -/
def shiftTime (R : ℝ) (r : ℝ) (T : ℝ) : ℝ :=
  T + R / 8 * (ease T - ease (r - T))

theorem shiftTime_zero {R r : ℝ} (hr : 1 ≤ r) : shiftTime R r 0 = R / 8 := by
  rw [shiftTime, ease_of_le (by norm_num), sub_zero, ease_of_ge (by linarith)]
  ring

theorem shiftTime_end {R r : ℝ} (hr : 1 ≤ r) : shiftTime R r r = r - R / 8 := by
  rw [shiftTime, sub_self, ease_of_ge (by linarith), ease_of_le (by norm_num)]
  ring

theorem shiftTime_mid {R r T : ℝ} (h₁ : 1 / 4 ≤ T) (h₂ : T ≤ r - 1 / 4) :
    shiftTime R r T = T := by
  rw [shiftTime, ease_of_ge h₁, ease_of_ge (by linarith)]
  ring

theorem shiftTime_of_zero (r T : ℝ) : shiftTime 0 r T = T := by
  simp [shiftTime]

theorem strictMono_shiftTime {R r : ℝ} (hR : R ∈ Icc (0 : ℝ) 1) (hr : 1 ≤ r) :
    StrictMono (shiftTime R r) := by
  have hmono : ∀ a b : ℝ, a ≤ b → ease b ≤ ease a := fun a b h =>
    max_le_max le_rfl (by linarith)
  intro a b hab
  unfold shiftTime
  have hA : ease a - ease b ≤ 4 * (b - a) := by
    rcases le_total b (1 / 4) with h | h
    · rw [ease_of_le (hab.le.trans h), ease_of_le h]
      linarith
    · rw [ease_of_ge h]
      rcases le_total a (1 / 4) with h' | h'
      · rw [ease_of_le h']
        linarith
      · rw [ease_of_ge h']
        linarith
  have hB : ease (r - b) - ease (r - a) ≤ 4 * (b - a) := by
    rcases le_total (r - a) (1 / 4) with h | h
    · rw [ease_of_le (show r - b ≤ 1 / 4 by linarith), ease_of_le h]
      linarith
    · rw [ease_of_ge h]
      rcases le_total (r - b) (1 / 4) with h' | h'
      · rw [ease_of_le h']
        linarith
      · rw [ease_of_ge h']
        linarith
  have hA' := sub_nonneg.2 (hmono a b hab.le)
  have hB' := sub_nonneg.2 (hmono (r - b) (r - a) (by linarith))
  have hR' : R * ((ease a - ease b) + (ease (r - b) - ease (r - a))) <
      8 * (b - a) := by
    rcases le_total b (1 / 2) with h | h
    · have : ease (r - b) - ease (r - a) = 0 := by
        rw [ease_of_ge (by linarith), ease_of_ge (by linarith)]
        ring
      nlinarith [hR.1, hR.2]
    rcases le_total (1 / 2) a with h' | h'
    · have : ease a - ease b = 0 := by
        rw [ease_of_ge (by linarith), ease_of_ge (by linarith)]
        ring
      nlinarith [hR.1, hR.2]
    · have h₁ : ease a - ease b ≤ 4 * (1 / 2 - a) := by
        rcases le_total a (1 / 4) with h'' | h''
        · rw [ease_of_le h'', ease_of_ge (by linarith)]
          linarith
        · rw [ease_of_ge h'', ease_of_ge (by linarith)]
          linarith
      have h₂ : ease (r - b) - ease (r - a) ≤ 4 * (b - 1 / 2) := by
        rw [ease_of_ge (show 1 / 4 ≤ r - a by linarith)]
        rcases le_total (r - b) (1 / 4) with h'' | h''
        · rw [ease_of_le h'']
          linarith
        · rw [ease_of_ge h'']
          linarith
      nlinarith [hR.1, hR.2]
  nlinarith

theorem continuous_shiftTime : Continuous fun x : ℝ × ℝ × ℝ => shiftTime x.1 x.2.1 x.2.2 := by
  unfold shiftTime ease
  fun_prop

/-- The time, in turns, of the box of an arc of `r` turns at the ordinate `v`. -/
def arcTime (r : ℕ) (v : ℝ) : ℝ :=
  SurgeryHQFT.drawnAngle r ((v + 1) / 2) / (2 * Real.pi)

theorem arcTime_eq (r : ℕ) (v : ℝ) : arcTime r v =
    1 / 8 + 3 / 4 * ((v + 1) / 2) +
      ((r : ℝ) - 1) * Real.smoothTransition (3 * ((v + 1) / 2) - 1) := by
  rw [arcTime, SurgeryHQFT.drawnAngle]
  field_simp
  ring

theorem arcTime_neg_one (r : ℕ) : arcTime r (-1) = 1 / 8 := by
  rw [arcTime_eq, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

theorem arcTime_one (r : ℕ) : arcTime r 1 = r - 1 / 8 := by
  rw [arcTime_eq, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

theorem strictMono_arcTime {r : ℕ} (hr : 0 < r) : StrictMono (arcTime r) := by
  intro a b hab
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have := Real.smoothTransition.monotone
    (show 3 * ((a + 1) / 2) - 1 ≤ 3 * ((b + 1) / 2) - 1 by linarith)
  rw [arcTime_eq, arcTime_eq]
  nlinarith

/-- The time of a point of the rectangle of an arc of `r` turns, at the part `μ` of its width. -/
def mixTime (r : ℕ) (μ v : ℝ) : ℝ :=
  (1 - μ) * arcTime r v + μ * shiftTime 1 r ((r : ℝ) * ((v + 1) / 2))

theorem mixTime_ends {r : ℕ} (hr : 0 < r) (μ : ℝ) :
    mixTime r μ (-1) = 1 / 8 ∧ mixTime r μ 1 = r - 1 / 8 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  constructor
  · rw [mixTime, arcTime_neg_one, show (r : ℝ) * ((-1 + 1) / 2) = 0 by ring, shiftTime_zero hr']
    ring
  · rw [mixTime, arcTime_one, show (r : ℝ) * ((1 + 1) / 2) = r by ring, shiftTime_end hr']
    ring

theorem strictMono_mixTime {r : ℕ} (hr : 0 < r) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    StrictMono (mixTime r μ) := by
  intro a b hab
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := strictMono_arcTime hr hab
  have h₂ := strictMono_shiftTime (R := 1) ⟨zero_le_one, le_rfl⟩ hr'
    (show (r : ℝ) * ((a + 1) / 2) < r * ((b + 1) / 2) by nlinarith)
  rcases hμ.1.lt_or_eq with h | rfl
  · unfold mixTime
    nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) (sub_nonneg.2 h₁.le), mul_pos h (sub_pos.2 h₂)]
  · simpa [mixTime] using h₁

theorem continuous_mixTime (r : ℕ) : Continuous fun x : ℝ × ℝ => mixTime r x.1 x.2 := by
  unfold mixTime arcTime SurgeryHQFT.drawnAngle shiftTime ease
  fun_prop

theorem mixTime_mem {r : ℕ} (hr : 0 < r) {μ v : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hv : |v| ≤ 1) :
    mixTime r μ v ∈ Icc (1 / 8 : ℝ) (r - 1 / 8) := by
  have h := strictMono_mixTime hr hμ
  obtain ⟨e₁, e₂⟩ := mixTime_ends hr μ
  exact ⟨e₁ ▸ h.monotone (abs_le.1 hv).1, e₂ ▸ h.monotone (abs_le.1 hv).2⟩

theorem mixTime_mem_Ioo {r : ℕ} (hr : 0 < r) {μ v : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hv : |v| < 1) :
    mixTime r μ v ∈ Ioo (1 / 8 : ℝ) (r - 1 / 8) := by
  have h := strictMono_mixTime hr hμ
  obtain ⟨e₁, e₂⟩ := mixTime_ends hr μ
  exact ⟨e₁ ▸ h (abs_lt.1 hv).1, e₂ ▸ h (abs_lt.1 hv).2⟩

theorem exists_mixTime_eq {r : ℕ} (hr : 0 < r) (μ : ℝ) {T : ℝ}
    (hT : T ∈ Icc (1 / 8 : ℝ) (r - 1 / 8)) : ∃ v, |v| ≤ 1 ∧ mixTime r μ v = T := by
  obtain ⟨e₁, e₂⟩ := mixTime_ends hr μ
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    ((continuous_mixTime r).comp (by fun_prop : Continuous fun v : ℝ => (μ, v))).continuousOn
    (show T ∈ Icc (mixTime r μ (-1)) (mixTime r μ 1) by rwa [e₁, e₂])
  exact ⟨v, abs_le.2 hv, e⟩

end FieldTheoryResults.CutExterior

end
