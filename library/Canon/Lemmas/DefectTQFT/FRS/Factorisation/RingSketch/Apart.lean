/-
A picture of the ring stays apart from the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Picture
import Canon.Lemmas.DefectTQFT.FRS.Sketch.StageRules
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Curves

/-!
# Ribbons of a picture of the ring and of the ring column

Two ribbons of a picture of the ring and the same two of the ring column stay apart in the three
stages, and so do a ribbon with itself at two times.

## Main results

* `DefectTQFT.FRS.IsRingPicture.apart`: the ribbons stay apart.
* `DefectTQFT.FRS.IsRingPicture.steep`: the velocities do not become depthwise.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FRS

namespace IsRingPicture

variable {γ : Fin 8 → ℝ → ℝ × ℝ × ℝ} {κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 5 → ℝ → ℝ}
  {P₀ M z₀ : ℝ}

section Rules

variable {r r' : Fin 8} {s t : ℝ}

theorem ringPlace_order {p p' x x' : ℝ} (hp : p < p') (hx : x < x') :
    SameOrder p p' (ringPlace x) (ringPlace x') :=
  .inl ⟨hp, ringPlace_lt.2 hx⟩

theorem ringLevel_order {p p' y y' : ℝ} (hp : p < p') (hy : y < y') :
    SameOrder p p' (ringLevel y) (ringLevel y') :=
  .inl ⟨hp, ringLevel_lt.2 hy⟩

/-- The first ribbon is at the left in both. -/
theorem apart_side (hp : (γ r s).2.1 < (γ r' t).2.1) (hx : ringX r s < ringX r' t) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) :=
  .of_side (ringPlace_order hp hx)

/-- The first ribbon is lower in both. -/
theorem apart_level (hz : (γ r s).2.2 < (γ r' t).2.2)
    (hy : ringColumnHeight r s < ringColumnHeight r' t) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) :=
  .of_level (ringLevel_order hz hy)

/-- The first ribbon is behind in both. -/
theorem apart_front (hd : (γ r s).1 < (γ r' t).1) (hd' : ringD r s < ringD r' t) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) :=
  .of_front (.inl ⟨hd, hd'⟩)

theorem apart_off (hx : ringX r s ≠ ringX r' t)
    (h : (γ r s).1 ≠ (γ r' t).1 ∨ (γ r s).2.2 ≠ (γ r' t).2.2) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) :=
  .of_off (fun e => hx (ringPlace_inj.1 e)) h

theorem apart_lift (hd : ringD r s ≠ ringD r' t) (hz : (γ r s).2.2 ≠ (γ r' t).2.2) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) :=
  .of_lift hd hz

end Rules

/-- The transition at a fifth and at three fifths. -/
theorem smoothTransition_bounds :
    Real.smoothTransition (1 / 5) ≤ 1 / 20 ∧ 17 / 25 ≤ Real.smoothTransition (3 / 5) := by
  have e : ∀ x : ℝ, 0 < x → expNegInvGlue x = Real.exp (-x⁻¹) := fun x hx => by
    simp [expNegInvGlue, not_le.2 hx]
  constructor <;> rw [Real.smoothTransition, e _ (by norm_num), e _ (by norm_num)]
  · rw [div_le_iff₀ (by positivity)]
    have h : Real.exp (-(1 - 1 / 5 : ℝ)⁻¹) =
        Real.exp (-(1 / 5 : ℝ)⁻¹) * Real.exp (15 / 8) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 15 / 8 by norm_num)
    rw [h]
    nlinarith [Real.exp_pos (-(1 / 5 : ℝ)⁻¹), mul_le_mul h2 h2 (by norm_num)
      (Real.exp_pos _).le]
  · rw [le_div_iff₀ (by positivity)]
    have h : Real.exp (-(3 / 5 : ℝ)⁻¹) =
        Real.exp (-(1 - 3 / 5 : ℝ)⁻¹) * Real.exp (5 / 6) := by
      rw [← Real.exp_add]
      norm_num
    have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 6 by norm_num)
    rw [h]
    nlinarith [Real.exp_pos (-(1 - 3 / 5 : ℝ)⁻¹)]

/-- The middle leg below a level of its last move. -/
theorem middle_place_le {t : ℝ} (h : ringColumnHeight 3 t ≤ 71 / 5) : 19 / 10 ≤ ringX 3 t := by
  rcases middle_cases t with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, h'⟩
  · rw [e]; norm_num
  · linarith [e.1]
  · rw [e]; norm_num
  · have := monotone_smoothStep (show (14 : ℝ) < 15 by norm_num) h
    have e5 : smoothStep 14 15 (71 / 5) = Real.smoothTransition (1 / 5) := by
      rw [smoothStep]; norm_num
    rw [e]
    linarith [smoothTransition_bounds.1]
  · linarith

/-- The middle leg past the middle of its first move. -/
theorem middle_place_lt {t : ℝ} (h : 153 / 25 ≤ ringColumnHeight 3 t) : ringX 3 t < 5 / 2 := by
  rcases middle_cases t with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · linarith
  · rw [ringX, ringColumnTurn_of_ne (by decide), sub_zero]
    have := monotone_smoothStep (show (27 / 5 : ℝ) < 33 / 5 by norm_num) h
    have e5 : smoothStep (27 / 5) (33 / 5) (153 / 25) = Real.smoothTransition (3 / 5) := by
      rw [smoothStep]; norm_num
    simp only [ringIndex, RingRibbon.place,
      smoothStep_of_le (show (14 : ℝ) < 15 by norm_num)
        (show ringColumnHeight 3 t ≤ 14 by linarith [h'.2])]
    linarith [smoothTransition_bounds.2]
  · rw [e]; norm_num
  · rw [e]
    linarith [smoothStep_nonneg 14 15 (ringColumnHeight 3 t)]
  · rw [e]; norm_num

variable (h : IsRingPicture γ κ Q Z P₀ M z₀)
include h

/-- The heights of a straight ribbon increase. -/
theorem strictMonoOn_height {r : Fin 8} (h1 : r ≠ 1) (h3 : r ≠ 3) :
    StrictMonoOn (fun t => (γ r t).2.2) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun s hs => ?_
  · exact fun s hs =>
      (differentiableAt_of_deriv_ne_zero
        (h.rising r h1 h3 s hs).ne').continuousAt.continuousWithinAt
  · exact h.rising r h1 h3 s (interior_subset hs)

theorem box_lt (c : Fin 5) : Q c 0 < Q c 1 ∧ Z c 0 < Z c 1 :=
  ⟨(h.box c).strictMonoOn.1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one,
    (h.box c).strictMonoOn.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one⟩

/-- The levels of the ribbons. -/
theorem height_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (γ 0 s).2.2 ≤ Z 4 0 ∧ (γ 2 s).2.2 ∈ Icc (Z 0 1) (Z 2 0) ∧
      (γ 4 s).2.2 ∈ Icc (Z 0 1) (Z 3 0) ∧ (γ 5 s).2.2 ∈ Icc (Z 1 1) (Z 2 0) ∧
        Z 1 1 ≤ (γ 6 s).2.2 ∧ (γ 7 s).2.2 ∈ Icc (Z 1 1) (Z 3 0) ∧
          (γ 0 s).2.2 < Z 4 1 ∧ M < (γ 5 s).2.2 ∧ M < (γ 6 s).2.2 ∧ M < (γ 7 s).2.2 := by
  obtain ⟨e20, -, e40, e50, e60, e70, e21, e51, e41, e71⟩ := h.ring_ends
  have hlo : ∀ r : Fin 8, r ≠ 1 → r ≠ 3 → (γ r 0).2.2 ≤ (γ r s).2.2 := fun r h1 h3 =>
    (h.strictMonoOn_height h1 h3).monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  have hhi : ∀ r : Fin 8, r ≠ 1 → r ≠ 3 → (γ r s).2.2 ≤ (γ r 1).2.2 := fun r h1 h3 =>
    (h.strictMonoOn_height h1 h3).monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  obtain ⟨-, -, -, hM, -, -⟩ := h.levels
  have hk := (h.box_lt 1).2
  have a0 : (γ 0 s).2.2 ≤ Z 4 0 := h.line.2 ▸ hhi 0 (by decide) (by decide)
  have a5 : Z 1 1 ≤ (γ 5 s).2.2 := e50 ▸ hlo 5 (by decide) (by decide)
  have a6 : Z 1 1 ≤ (γ 6 s).2.2 := e60 ▸ hlo 6 (by decide) (by decide)
  have a7 : Z 1 1 ≤ (γ 7 s).2.2 := e70 ▸ hlo 7 (by decide) (by decide)
  exact ⟨a0, ⟨e20 ▸ hlo 2 (by decide) (by decide), e21 ▸ hhi 2 (by decide) (by decide)⟩,
    ⟨e40 ▸ hlo 4 (by decide) (by decide), e41 ▸ hhi 4 (by decide) (by decide)⟩,
    ⟨a5, e51 ▸ hhi 5 (by decide) (by decide)⟩, a6, ⟨a7, e71 ▸ hhi 7 (by decide) (by decide)⟩,
    a0.trans_lt (h.box_lt 4).2, by linarith, by linarith, by linarith⟩

theorem handle_lt_ring : Z 4 1 < Z 0 1 ∧ Z 4 1 < z₀ ∧ Z 4 1 < M := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := h.levels
  have hk := (h.box_lt 0).2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Above the handle the line of `V` is apart from the others. -/
theorem line_apart {r : Fin 8} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : ringX 0 s ≠ ringX r t) (hz : Z 4 1 ≤ (γ r t).2.2) :
    StageApart (γ 0 s) (ringColumnStrand 0 s) (γ r t) (ringColumnStrand r t) :=
  apart_off hx
    (.inr ((h.height_mem hs).2.2.2.2.2.2.1.trans_le hz).ne)

/-- The line of `V` and that of `V'`. -/
theorem apart_line_core {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 0 s) (ringColumnStrand 0 s) (γ 1 t) (ringColumnStrand 1 t) := by
  have hx := line_mem s
  rcases h.core_zone t ht with ⟨hy, hp, -, -⟩ | ⟨hz, -⟩
  · refine apart_side (by rw [h.line.1 s hs, hp]; norm_num) ?_
    rcases core_cases ht with ⟨e, -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h'⟩
    · show ringX 0 s < ringX 1 t
      linarith [hx.2]
    · linarith [h'.1]
    · linarith
  have hK := h.handle_lt_ring.2.1
  rcases lt_or_ge t (4 / 5) with h4 | h4
  · refine h.line_apart hs (fun e => ?_) (hK.trans (hz h4.le)).le
    rcases core_cases ht with ⟨e', -⟩ | ⟨e', -⟩ | ⟨e', -⟩
    · linarith [hx.2]
    · linarith [hx.2, e'.1]
    · have : smoothStep (13 / 20) (19 / 20) t < smoothStep (13 / 20) (19 / 20) (4 / 5) :=
        smoothStep_lt (c := 4 / 5) (by norm_num) (by norm_num) h4 le_rfl
      rw [show smoothStep (13 / 20 : ℝ) (19 / 20) (4 / 5) = 1 / 2 by
        rw [smoothStep, show ((4 / 5 : ℝ) - 13 / 20) / (19 / 20 - 13 / 20) = 1 / 2 by norm_num,
          Real.smoothTransition_half]] at this
      linarith [hx.2]
  · have hY : 71 / 4 ≤ ringColumnHeight 1 t := (ringColumnHeight_top (by linarith) ht.2).1
    refine apart_level ?_ ?_
    · refine (h.height_mem hs).2.2.2.2.2.2.1.trans_le ?_
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact h.core_end.1.ge
      · exact (h.core_end.2 t ⟨h4, h1⟩).le
    · rw [(ringColumnHeight_values s).1]
      linarith [hs.2]

/-- The line of `V` and the middle leg. -/
theorem apart_line_middle {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 0 s) (ringColumnStrand 0 s) (γ 3 t) (ringColumnStrand 3 t) := by
  have hz : (γ 0 s).2.2 < (γ 3 t).2.2 :=
    ((h.height_mem hs).2.2.2.2.2.2.1.trans h.handle_lt_ring.1).trans_le (h.middle_mem t ht).2.1
  have hd := (ringX_still s).2.2.2.2.2.2.2.2
  have hx := line_mem s
  rcases middle_cases t with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, d, -⟩ | ⟨e, -, hy⟩
  · exact h.line_apart hs (by linarith [hx.2]) (h.handle_lt_ring.1.le.trans
      (h.middle_mem t ht).2.1)
  · exact h.line_apart hs (by linarith [hx.2, e.1]) (h.handle_lt_ring.1.le.trans
      (h.middle_mem t ht).2.1)
  · exact h.line_apart hs (by linarith [hx.2]) (h.handle_lt_ring.1.le.trans
      (h.middle_mem t ht).2.1)
  · exact apart_lift (by linarith) hz.ne
  · by_cases h0 : ringX 0 s = 0
    · exact apart_level hz (by linarith [(line_cases s).2 h0])
    · exact h.line_apart hs (by rwa [e]) (h.handle_lt_ring.1.le.trans (h.middle_mem t ht).2.1)

/-- The line of `V` and the ring. -/
theorem apart_line_ring {r : Fin 8} (hr : r ∈ ([2, 4, 5, 6, 7] : List (Fin 8))) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 0 s) (ringColumnStrand 0 s) (γ r t) (ringColumnStrand r t) := by
  have hx := line_mem s
  obtain ⟨x2, x5, x6, x7, -⟩ := ringX_still t
  obtain ⟨-, a2, a4, -, -, -, -, a5, a6, a7⟩ := h.height_mem ht
  obtain ⟨k1, -, k3⟩ := h.handle_lt_ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    refine h.line_apart hs ?_ (by linarith [a2.1, a4.1]) <;>
      linarith [hx.2, (right_mem t).1]

/-- The line of `V'` and the left leg. -/
theorem apart_core_left {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 1 s) (ringColumnStrand 1 s) (γ 2 t) (ringColumnStrand 2 t) := by
  obtain ⟨x2, -, -, -, d2, -⟩ := ringX_still t
  have hp := (h.ring_places t ht).1.1
  rcases h.core_zone s hs with ⟨hy, hp1, -, -⟩ | ⟨-, hd | ⟨hp1, h9⟩⟩
  · refine (apart_side (by rw [hp1]; exact hp.2) ?_).symm
    rcases core_cases hs with ⟨e, -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h'⟩
    · linarith
    · linarith [h'.1]
    · linarith
  · have hne : (γ 1 s).1 ≠ (γ 2 t).1 := by rw [h.flat 2 (by decide) (by decide) t ht]; exact hd.ne'
    by_cases hx : ringX 1 s = ringX 2 t
    · refine (apart_front (by rw [h.flat 2 (by decide) (by decide) t ht]; exact hd) ?_).symm
      show ringD 2 t < ringD 1 s
      rcases core_cases hs with ⟨e, -⟩ | ⟨-, d, -⟩ | ⟨e, -⟩
      · linarith
      · linarith
      · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]
    · exact apart_off hx (.inl hne)
  · exact apart_side (hp1.trans_le hp.1) (by linarith [(core_left hs h9).1])

/-- The line of `V'` and the right leg. -/
theorem apart_core_right {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 1 s) (ringColumnStrand 1 s) (γ 4 t) (ringColumnStrand 4 t) := by
  have hp := (h.ring_places t ht).2.1
  have hd4 := h.flat 4 (by decide) (by decide) t ht
  have hx4 := right_mem t
  rcases h.core_zone s hs with ⟨hy, hp1, hz, hbehind⟩ | ⟨hz, hzone⟩
  · obtain ⟨e, d, -, -⟩ : ringX 1 s = 5 ∧ ringD 1 s = 1 / 2 ∧ True ∧ True := by
      rcases core_cases hs with ⟨e, d, -, -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h'⟩
      · exact ⟨e, d, trivial, trivial⟩
      · linarith [h'.1]
      · linarith
    rcases le_or_gt z₀ (γ 4 t).2.2 with h4 | h4
    · refine apart_side (by rw [hp1]; exact hp) ?_
      rcases right_cases t with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e', -⟩
      · linarith [h.right_high t ht h4]
      · linarith [h.right_high t ht h4, h'.2]
      · linarith
    by_cases hH : (γ 1 s).2.2 = (γ 4 t).2.2
    · have hb : (γ 1 s).1 < 1 / 2 := hbehind (by
        linarith [(h.height_mem ht).2.2.1.1, (h.box_lt 0).2]) (by linarith)
      by_cases hx : ringX 1 s = ringX 4 t
      · refine apart_front (by rw [hd4]; exact hb) ?_
        show ringD 1 s < ringD 4 t
        rcases right_cases t with ⟨e', -⟩ | ⟨-, d', -⟩ | ⟨e', -⟩
        · linarith
        · linarith
        · linarith
      · exact apart_off hx
          (.inl (by rw [hd4]; exact hb.ne))
    · by_cases hx : ringX 1 s = ringX 4 t
      · refine apart_lift ?_ hH
        show ringD 1 s ≠ ringD 4 t
        rcases right_cases t with ⟨e', -⟩ | ⟨-, d', -⟩ | ⟨e', -⟩
        · linarith
        · linarith
        · linarith
      · exact apart_off hx (.inr hH)
  rcases hzone with hd | ⟨hp1, h9⟩
  · by_cases hx : ringX 1 s = ringX 4 t
    · have h4 : s ≤ 4 / 5 := by
        rcases core_cases hs with ⟨-, -, -, h'⟩ | ⟨-, -, -, h'⟩ | ⟨e, -⟩
        · linarith
        · linarith
        · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s, hx4.1]
      have hY : ringColumnHeight 4 t < 23 / 5 := by
        rcases right_cases t with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e', -⟩
        · linarith
        · exact h'.2
        · linarith [(core_mem hs).2]
      have hH : (γ 4 t).2.2 < z₀ := lt_of_not_ge fun hn => by linarith [h.right_high t ht hn]
      rcases core_cases hs with ⟨e, d, -, -⟩ | ⟨-, -, h', -⟩ | ⟨e, -⟩
      · refine apart_lift ?_ (hH.trans (hz h4)).ne'
        show ringD 1 s ≠ ringD 4 t
        rcases right_cases t with ⟨e', -⟩ | ⟨-, d', -⟩ | ⟨e', -⟩
        · linarith
        · linarith
        · linarith
      · exact (apart_level (hH.trans (hz h4)) (by linarith [h'.1])).symm
      · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s, hx4.1]
    · exact apart_off hx
        (.inl (by rw [hd4]; exact hd.ne'))
  · exact apart_side (by linarith [h.left_bound.2])
      (by linarith [(core_left hs h9).1, hx4.1])

/-- The line of `V'` and the upper legs. -/
theorem apart_core_upper {r : Fin 8} (hr : r ∈ ([5, 6, 7] : List (Fin 8))) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 1 s) (ringColumnStrand 1 s) (γ r t) (ringColumnStrand r t) := by
  obtain ⟨-, x5, x6, x7, -⟩ := ringX_still t
  obtain ⟨-, -, -, -, -, -, -, a5, a6, a7⟩ := h.height_mem ht
  obtain ⟨-, -, -, -, y5, y6, y7⟩ := ringColumnHeight_values t
  have key : M < (γ r t).2.2 ∧ (4 : ℝ) ≤ ringX r t ∧ 10 ≤ ringColumnHeight r t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [ht.1]
  have hH := (h.core_top s hs).trans key.1
  by_cases hx : ringX 1 s = ringX r t
  · refine apart_level hH ?_
    rcases core_cases hs with ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ | ⟨e, -⟩
    · linarith
    · linarith [h'.2]
    · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]
  · exact apart_off hx (.inr hH.ne)

/-- Two ribbons of the ring. -/
theorem apart_ring {r r' : Fin 8} (hr : (r, r') ∈ ([(2, 4), (2, 5), (2, 6), (2, 7), (4, 5), (4, 6),
    (4, 7), (5, 6), (5, 7), (6, 7)] : List (Fin 8 × Fin 8))) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) := by
  obtain ⟨x2, -⟩ := ringX_still s
  obtain ⟨-, y5, y6, -⟩ := ringX_still s
  obtain ⟨-, x5, x6, x7, -⟩ := ringX_still t
  obtain ⟨⟨p2, p5⟩, p4, p7, p6⟩ := h.ring_places s hs
  obtain ⟨⟨q2, q5⟩, q4, q7, q6⟩ := h.ring_places t ht
  obtain ⟨-, -, -, -, -, -, -, b5, b6, b7⟩ := h.height_mem ht
  have hx4 := right_mem s
  have hx4' := right_mem t
  have hz := h.levels.2.2.1
  have low : ∀ y : ℝ, 10 ≤ y → (γ 4 s).2.2 < z₀ → ringColumnHeight 4 s < 23 / 5 →
      ∀ z, M < z → SameOrder (γ 4 s).2.2 z (ringLevel (ringColumnHeight 4 s)) (ringLevel y) :=
    fun y hy hH hY z hM => ringLevel_order (by linarith) (by linarith)
  obtain ⟨-, -, -, -, w5, w6, w7⟩ := ringColumnHeight_values t
  have cases4 : (ringX 4 s = 6) ∨ ((γ 4 s).2.2 < z₀ ∧ ringColumnHeight 4 s < 23 / 5) := by
    rcases lt_or_ge (ringColumnHeight 4 s) (23 / 5) with h' | h'
    · exact .inr ⟨lt_of_not_ge fun hn => by linarith [h.right_high s hs hn], h'⟩
    · rcases right_cases s with ⟨-, -, h''⟩ | ⟨-, -, h''⟩ | ⟨e, -⟩
      · linarith
      · linarith [h''.2]
      · exact .inl e
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact apart_side (by linarith [p2.2]) (by linarith [hx4'.1])
  · by_cases hH : (γ 2 s).2.2 = (γ 5 t).2.2
    · exact apart_side ((h.outer s hs).1 t ht hH) (by linarith)
    · exact apart_off (by linarith)
        (.inr hH)
  · exact apart_side (by linarith [p2.2]) (by linarith)
  · exact apart_side (by linarith [p2.2]) (by linarith)
  · rcases cases4 with e | ⟨hH, hY⟩
    · exact (apart_side (by linarith [q5.2]) (by linarith)).symm
    · exact .of_level (low _ (by linarith [ht.1]) hH hY _ b5)
  · rcases cases4 with e | ⟨hH, hY⟩
    · exact (apart_side (by linarith) (by linarith)).symm
    · exact .of_level (low _ (by linarith [ht.1]) hH hY _ b6)
  · rcases cases4 with e | ⟨hH, hY⟩
    · by_cases hH : (γ 4 s).2.2 = (γ 7 t).2.2
      · exact (apart_side ((h.outer s hs).2.1 t ht hH) (by linarith)).symm
      · exact apart_off (by linarith)
          (.inr hH)
    · exact .of_level (low _ (by linarith [ht.1]) hH hY _ b7)
  · exact apart_side (by linarith [p5.2]) (by linarith)
  · exact apart_side (by linarith [p5.2]) (by linarith)
  · exact apart_side (by linarith) (by linarith)

/-- The middle leg and the ring. -/
theorem apart_middle_ring {r : Fin 8} (hr : r ∈ ([2, 4, 5, 6, 7] : List (Fin 8))) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 3 s) (ringColumnStrand 3 s) (γ r t) (ringColumnStrand r t) := by
  obtain ⟨x2, x5, x6, x7, d2, -⟩ := ringX_still t
  obtain ⟨⟨q2, q5⟩, q4, q7, q6⟩ := h.ring_places t ht
  obtain ⟨-, -, -, -, -, -, -, b5, b6, -⟩ := h.height_mem ht
  obtain ⟨hp, -, -, hM⟩ := h.middle_mem s hs
  have hx := DefectTQFT.FRS.middle_mem s
  have hP := h.left_bound
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rcases h.middle_zone s hs with ⟨hp3, hy⟩ | hd | ⟨hp3, hy⟩
    · refine (apart_side (by rw [hp3]; exact q2.2) ?_).symm
      rw [x2, ringX, ringColumnTurn_of_ne (by decide), sub_zero]
      simp only [ringIndex, RingRibbon.place,
        smoothStep_of_le (show (14 : ℝ) < 15 by norm_num)
          (show ringColumnHeight 3 s ≤ 14 by linarith)]
      have := monotone_smoothStep (show (27 / 5 : ℝ) < 33 / 5 by norm_num) hy
      have e5 : smoothStep (27 / 5) (33 / 5) (147 / 25) = Real.smoothTransition (2 / 5) := by
        rw [smoothStep]; norm_num
      have : Real.smoothTransition (2 / 5) < 1 / 3 := by
        have h1 := smoothTransition_bounds.2
        have h2 : Real.smoothTransition (1 - 3 / 5) = 1 - Real.smoothTransition (3 / 5) :=
          Real.smoothTransition_one_sub _
        norm_num at h2 h1 ⊢
        linarith
      linarith
    · have hd2 : (γ 3 s).1 ≠ (γ 2 t).1 := by
        rw [h.flat 2 (by decide) (by decide) t ht]; exact hd.ne'
      by_cases e : ringX 3 s = ringX 2 t
      · refine (apart_front (by rw [h.flat 2 (by decide) (by decide) t ht]; exact hd) ?_).symm
        show ringD 2 t < ringD 3 s
        rcases middle_cases s with ⟨e', -⟩ | ⟨-, d, -⟩ | ⟨e', -⟩ | ⟨-, d, -⟩ | ⟨e', -⟩ <;> linarith
      · exact apart_off e (.inl hd2)
    · refine apart_side (hp3.trans_le q2.1) ?_
      rcases middle_cases s with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · linarith
      · rw [x2, ringX, ringColumnTurn_of_ne (by decide), sub_zero]
        simp only [ringIndex, RingRibbon.place,
          smoothStep_of_le (show (14 : ℝ) < 15 by norm_num)
            (show ringColumnHeight 3 s ≤ 14 by linarith [h'.2])]
        have := monotone_smoothStep (show (27 / 5 : ℝ) < 33 / 5 by norm_num) hy
        have e5 : smoothStep (27 / 5) (33 / 5) (6 : ℝ) = Real.smoothTransition (1 / 2) := by
          rw [smoothStep]; norm_num
        rw [Real.smoothTransition_half] at e5
        linarith
      · linarith
      · linarith [smoothStep_nonneg 14 15 (ringColumnHeight 3 s)]
      · linarith
  · exact apart_side (by linarith) (by linarith [hx.2, (right_mem t).1])
  · by_cases hH : (γ 3 s).2.2 = (γ 5 t).2.2
    · obtain ⟨hp3, -⟩ := hM (by linarith)
      exact apart_side (by linarith [q5.1, hP.1]) (by linarith [hx.2])
    · exact apart_off (by linarith [hx.2])
        (.inr hH)
  · by_cases hH : (γ 3 s).2.2 = (γ 6 t).2.2
    · obtain ⟨hp3, -⟩ := hM (by linarith)
      exact apart_side (by linarith) (by linarith [hx.2])
    · exact apart_off (by linarith [hx.2])
        (.inr hH)
  · exact apart_side (by linarith) (by linarith [hx.2])

end IsRingPicture

end DefectTQFT.FRS

end
