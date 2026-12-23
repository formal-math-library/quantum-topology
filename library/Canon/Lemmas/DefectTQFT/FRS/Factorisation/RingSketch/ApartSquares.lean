/-
The rectangles of a picture of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Apart

/-!
# Rectangles of a picture of the ring and of the ring column

The rectangles of a picture of the ring stay apart from one another in the comparison with the
ring column, and from its ribbons except at the legs.

## Main results

* `DefectTQFT.FRS.IsRingPicture.squares_apart`, `DefectTQFT.FRS.IsRingPicture.avoid`.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FRS

/-- The place of a point of a rectangle of the column, in the units of the sketch. -/
def squareX (c : Fin 5) (q : ℝ × ℝ) : ℝ :=
  (ringColumnRect c).1.1 + ((ringColumnRect c).1.2 - (ringColumnRect c).1.1) * q.1

/-- Its height. -/
def squareY (c : Fin 5) (q : ℝ × ℝ) : ℝ :=
  (ringColumnRect c).2.1 + ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) * q.2

/-- The bounds of the rectangles. -/
theorem square_bounds {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squareX 0 q ∈ Icc (13 / 5 : ℝ) (22 / 5) ∧ squareY 0 q ∈ Icc (1 : ℝ) 2 ∧
      squareX 1 q ∈ Icc (19 / 5 : ℝ) (57 / 10) ∧ squareY 1 q ∈ Icc (19 / 2 : ℝ) 10 ∧
      squareX 2 q ∈ Icc (14 / 5 : ℝ) (21 / 5) ∧ squareY 2 q ∈ Icc (11 : ℝ) (23 / 2) ∧
      squareX 3 q ∈ Icc (53 / 10 : ℝ) (31 / 5) ∧ squareY 3 q ∈ Icc (25 / 2 : ℝ) 13 ∧
      squareX 4 q ∈ Icc (1 : ℝ) (19 / 10) ∧ squareY 4 q ∈ Icc (69 / 4 : ℝ) (71 / 4) :=
  ⟨(ringColumnRect_mem 0 hq).1, (ringColumnRect_mem 0 hq).2, (ringColumnRect_mem 1 hq).1,
    (ringColumnRect_mem 1 hq).2, (ringColumnRect_mem 2 hq).1, (ringColumnRect_mem 2 hq).2,
    (ringColumnRect_mem 3 hq).1, (ringColumnRect_mem 3 hq).2, (ringColumnRect_mem 4 hq).1,
    (ringColumnRect_mem 4 hq).2⟩

namespace IsRingPicture

variable {γ : Fin 8 → ℝ → ℝ × ℝ × ℝ} {κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 5 → ℝ → ℝ}
  {P₀ M z₀ : ℝ} (h : IsRingPicture γ κ Q Z P₀ M z₀)
include h

/-- The places and heights in a rectangle. -/
theorem square_mem (c : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (κ c q).1 = 1 / 2 ∧ (κ c q).2.1 ∈ Icc (Q c 0) (Q c 1) ∧ (κ c q).2.2 ∈ Icc (Z c 0) (Z c 1) := by
  rw [(h.box c).eq]
  obtain ⟨⟨a, b⟩, a', b'⟩ := hq
  have hQ := (h.box c).strictMonoOn.1.monotoneOn
  have hZ := (h.box c).strictMonoOn.2.monotoneOn
  exact ⟨rfl, ⟨hQ (left_mem_Icc.2 zero_le_one) ⟨a, b⟩ a,
      hQ ⟨a, b⟩ (right_mem_Icc.2 zero_le_one) b⟩,
    hZ (left_mem_Icc.2 zero_le_one) ⟨a', b'⟩ a', hZ ⟨a', b'⟩ (right_mem_Icc.2 zero_le_one) b'⟩

/-- Two rectangles stay apart. -/
theorem squares_apart {c c' : Fin 5} (hne : c ≠ c') {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) :
    StageApart (κ c q) (ringColumnSquare c q) (κ c' q') (ringColumnSquare c' q') := by
  have key : ∀ {c c' : Fin 5} {q q' : ℝ × ℝ}, c < c' → q ∈ unitSquare → q' ∈ unitSquare →
      StageApart (κ c q) (ringColumnSquare c q) (κ c' q') (ringColumnSquare c' q') := by
    intro c c' q q' hlt hq hq'
    obtain ⟨-, ⟨p0, p1⟩, z0, z1⟩ := h.square_mem c hq
    obtain ⟨-, ⟨p0', p1'⟩, z0', z1'⟩ := h.square_mem c' hq'
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.levels
    obtain ⟨s1, -, -, -, s5, s6⟩ := h.sides
    obtain ⟨b0, b1, b2, b3, b4⟩ := h.box_lt 0, h.box_lt 1, h.box_lt 2, h.box_lt 3, h.box_lt 4
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3, x4, y4⟩ := square_bounds hq
    obtain ⟨-, -, x1', y1', x2', y2', x3', y3', x4', y4'⟩ := square_bounds hq'
    have hlevel : (κ c q).2.2 < (κ c' q').2.2 → squareY c q < squareY c' q' →
        StageApart (κ c q) (ringColumnSquare c q) (κ c' q') (ringColumnSquare c' q') :=
      fun a b => .of_level (ringLevel_order a b)
    have hoff : squareX c q ≠ squareX c' q' → (κ c q).2.2 ≠ (κ c' q').2.2 →
        StageApart (κ c q) (ringColumnSquare c q) (κ c' q') (ringColumnSquare c' q') :=
      fun a b => .of_off (fun e => a (ringPlace_inj.1 e)) (.inr b)
    have hcases : ∀ a b : Fin 5, a < b → b = 4 ∨ a = 2 ∧ b = 3 ∨ a = 0 ∧ b ≠ 0 ∧ b ≠ 4 ∨
        a = 1 ∧ (b = 2 ∨ b = 3) := by decide
    rcases hcases c c' hlt with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨rfl, rfl | rfl⟩
    · have hc := (by decide : ∀ a : Fin 5, a < 4 → a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) c hlt
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact hoff (by linarith [x4'.2, x0.1, x1.1, x2.1, x3.1]) (by linarith)
    · exact .of_side (ringPlace_order (by linarith)
        (show squareX 2 q < squareX 3 q' by linarith [x2.2, x3'.1]))
    · have hc := (by decide : ∀ b : Fin 5, b ≠ 0 ∧ b ≠ 4 → b = 1 ∨ b = 2 ∨ b = 3) c' hb
      rcases hc with rfl | rfl | rfl <;>
        exact hlevel (by linarith) (by linarith [y0.2, y1'.1, y2'.1, y3'.1])
    · exact hlevel (by linarith) (by linarith [y1.2, y2'.1])
    · exact hlevel (by linarith) (by linarith [y1.2, y3'.1])
  rcases lt_or_gt_of_ne hne with e | e
  exacts [key e hq hq', (key e hq' hq).symm]

section

variable {r : Fin 8} {c : Fin 5} {s : ℝ} {q : ℝ × ℝ}

omit h in
theorem square_side (hp : (γ r s).2.1 < (κ c q).2.1) (hx : ringX r s < squareX c q) :
    StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) :=
  .of_side (ringPlace_order hp hx)

omit h in
theorem square_side' (hp : (κ c q).2.1 < (γ r s).2.1) (hx : squareX c q < ringX r s) :
    StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) :=
  .of_side (ringPlace_order hp hx).symm

omit h in
theorem square_below (hz : (γ r s).2.2 < (κ c q).2.2)
    (hy : ringColumnHeight r s < squareY c q) :
    StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) :=
  .of_level (ringLevel_order hz hy)

omit h in
theorem square_above (hz : (κ c q).2.2 < (γ r s).2.2)
    (hy : squareY c q < ringColumnHeight r s) :
    StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) :=
  .of_level (ringLevel_order hz hy).symm

omit h in
theorem square_off (hx : ringX r s ≠ squareX c q)
    (hd : (γ r s).1 ≠ (κ c q).1 ∨ (γ r s).2.2 ≠ (κ c q).2.2) :
    StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) :=
  .of_off (fun e => hx (ringPlace_inj.1 e)) hd

omit h in
theorem square_lift (hd : 1 / 2 < ringD r s) (hz : (γ r s).2.2 ≠ (κ c q).2.2) :
    StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) :=
  .of_lift (show ringD r s ≠ 1 / 2 by linarith) hz

end

/-- The rectangle of the handle and the ribbons. -/
theorem avoid_handle {r : Fin 8} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (r = 0 ∧ s = 1 ∧ q.2 = 0) ∨ (r = 1 ∧ s = 1 ∧ q.2 = 1) ∨
      StageApart (γ r s) (ringColumnStrand r s) (κ 4 q) (ringColumnSquare 4 q) := by
  obtain ⟨-, ⟨p0, p1⟩, z0, z1⟩ := h.square_mem 4 hq
  obtain ⟨-, -, -, -, -, -, -, -, ⟨x0, x1⟩, y0, y1⟩ := square_bounds hq
  obtain ⟨w0, w2, w4, w5, w6, w7, -, -, -, -⟩ := h.height_mem hs
  obtain ⟨v0, v2, v3, v4, v5, v6, v7⟩ := ringColumnHeight_values s
  obtain ⟨k1, k2, -⟩ := h.handle_lt_ring
  obtain ⟨l1, -, -, -, -, -⟩ := h.levels
  obtain ⟨e2, e5, e6, e7, -⟩ := ringX_still s
  have hZ := (h.box 4).strictMonoOn.2
  by_cases h0 : r = 0
  · subst h0
    by_cases he : s = 1 ∧ q.2 = 0
    · exact .inl ⟨rfl, he.1, he.2⟩
    refine .inr (.inr (square_below ?_ ?_))
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · have hq0 : 0 < q.2 := lt_of_le_of_ne hq.2.1 fun e => he ⟨rfl, e.symm⟩
        rw [(h.box 4).eq]
        exact h.line.2.trans_lt (hZ (left_mem_Icc.2 zero_le_one) hq.2 hq0)
      · have := h.strictMonoOn_height (r := 0) (by decide) (by decide) hs
          (right_mem_Icc.2 zero_le_one) h1
        exact (this.trans_le h.line.2.le).trans_le z0
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · have hq0 : 0 < q.2 := lt_of_le_of_ne hq.2.1 fun e => he ⟨rfl, e.symm⟩
        simp only [squareY, ringColumnRect]
        linarith
      · linarith
  by_cases h1 : r = 1
  · subst h1
    rcases lt_or_ge s (4 / 5) with h4 | h4
    · refine .inr (.inr ?_)
      have hX : 19 / 10 < ringX 1 s := by
        rcases core_cases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · linarith
        · linarith [e.1]
        · have := monotone_smoothStep (show (13 / 20 : ℝ) < 19 / 20 by norm_num) h4.le
          rw [show smoothStep (13 / 20 : ℝ) (19 / 20) (4 / 5) = 1 / 2 by
            rw [smoothStep, show ((4 / 5 : ℝ) - 13 / 20) / (19 / 20 - 13 / 20) = 1 / 2 by norm_num,
              Real.smoothTransition_half]] at this
          linarith
      rcases h.core_zone s hs with ⟨-, hp, -, -⟩ | ⟨hz, -⟩
      · exact square_side' (by rw [hp]; linarith [h.sides.1]) (by linarith)
      · exact square_off (by linarith) (.inr (by linarith [hz h4.le]))
    by_cases he : s = 1 ∧ q.2 = 1
    · exact .inr (.inl ⟨rfl, he.1, he.2⟩)
    refine .inr (.inr (square_above ?_ ?_))
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hq1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 fun e => he ⟨rfl, e⟩
        rw [(h.box 4).eq, h.core_end.1]
        exact hZ hq.2 (right_mem_Icc.2 zero_le_one) hq1
      · exact z1.trans_lt (h.core_end.2 s ⟨h4, hlt⟩)
    · obtain ⟨hY, hYe⟩ := ringColumnHeight_top (show (13 / 20 : ℝ) ≤ s by linarith) hs.2
      rcases eq_or_lt_of_le hY with e | e
      · have hs1 := hYe e.symm
        have hq1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 fun e' => he ⟨hs1, e'⟩
        simp only [squareY, ringColumnRect]
        linarith
      · linarith
  refine .inr (.inr ?_)
  have hz : ∀ r', r' = r → Z 4 1 < (γ r' s).2.2 → (γ r' s).2.2 ≠ (κ 4 q).2.2 :=
    fun r' _ hh => by linarith
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact square_off (by linarith) (.inr (hz _ rfl (by linarith [w2.1])))
  · obtain ⟨-, hm, -, -⟩ := h.middle_mem s hs
    rcases middle_cases s with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, d, -⟩ | ⟨e, -⟩
    · exact square_off (by linarith) (.inr (hz _ rfl (by linarith)))
    · exact square_off (by linarith [e.1]) (.inr (hz _ rfl (by linarith)))
    · exact square_off (by linarith) (.inr (hz _ rfl (by linarith)))
    · exact square_lift d (hz _ rfl (by linarith))
    · exact square_off (by linarith) (.inr (hz _ rfl (by linarith)))
  · exact square_off (by linarith [(right_mem s).1]) (.inr (hz _ rfl (by linarith [w4.1])))
  · exact square_off (by linarith) (.inr (hz _ rfl (by linarith [w5.1, h.levels.2.2.2.1,
      h.levels.2.1, h.levels.2.2.1, (h.box_lt 1).2])))
  · exact square_off (by linarith) (.inr (hz _ rfl (by linarith [h.levels.2.2.2.1, h.levels.2.1,
      h.levels.2.2.1, (h.box_lt 1).2])))
  · exact square_off (by linarith) (.inr (hz _ rfl (by linarith [w7.1, h.levels.2.2.2.1,
      h.levels.2.1, h.levels.2.2.1, (h.box_lt 1).2])))

/-- The lower vertex and the ribbons. -/
theorem avoid_lowFan {r : Fin 8} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ((r = 2 ∨ r = 3 ∨ r = 4) ∧ s = 0 ∧ q.2 = 1) ∨
      StageApart (γ r s) (ringColumnStrand r s) (κ 0 q) (ringColumnSquare 0 q) := by
  obtain ⟨hd, ⟨p0, p1⟩, z0, z1⟩ := h.square_mem 0 hq
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, -⟩ := square_bounds hq
  obtain ⟨-, w2, w4, w5, w6, w7, w0, a5, a6, a7⟩ := h.height_mem hs
  obtain ⟨l1, l2, l3, -, -, -⟩ := h.levels
  obtain ⟨v0, v2, v3, v4, v5, v6, v7⟩ := ringColumnHeight_values s
  by_cases h234 : r = 2 ∨ r = 3 ∨ r = 4
  · by_cases he : s = 0 ∧ q.2 = 1
    · exact .inl ⟨h234, he⟩
    have hY : 2 + 9 * s ≤ ringColumnHeight r s := by
      rcases h234 with rfl | rfl | rfl <;> linarith [hs.1]
    have hZ : Z 0 1 ≤ (γ r s).2.2 ∧ (0 < s → Z 0 1 < (γ r s).2.2) := by
      obtain ⟨e2, -, e4, -⟩ := h.ring_ends
      rcases h234 with rfl | rfl | rfl
      · exact ⟨w2.1, fun hp => e2 ▸ h.strictMonoOn_height (by decide) (by decide)
          (left_mem_Icc.2 zero_le_one) hs hp⟩
      · exact ⟨(h.middle_mem s hs).2.1, (h.middle_mem s hs).2.2.1⟩
      · exact ⟨w4.1, fun hp => e4 ▸ h.strictMonoOn_height (by decide) (by decide)
          (left_mem_Icc.2 zero_le_one) hs hp⟩
    refine .inr (square_above ?_ ?_)
    · rcases eq_or_lt_of_le hs.1 with e | e
      · have hq1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 fun e' => he ⟨e.symm, e'⟩
        rw [(h.box 0).eq]
        exact lt_of_lt_of_le ((h.box 0).strictMonoOn.2 hq.2 (right_mem_Icc.2 zero_le_one) hq1) hZ.1
      · exact z1.trans_lt (hZ.2 e)
    · rcases eq_or_lt_of_le hs.1 with e | e
      · have hq1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 fun e' => he ⟨e.symm, e'⟩
        simp only [squareY, ringColumnRect, RingCoupon.rect]
        linarith
      · linarith
  refine .inr ?_
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact square_off (by linarith [(line_mem s).2]) (.inr (by linarith))
  · rcases h.core_zone s hs with ⟨hy, -, -, hb⟩ | ⟨hz, hzone⟩
    · have hX : ringX 1 s = 5 := by
        rcases core_cases hs with ⟨e, -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h'⟩
        · exact e
        · linarith [h'.1]
        · linarith
      refine square_off (by linarith) ?_
      by_cases hH : (γ 1 s).2.2 = (κ 0 q).2.2
      · exact .inl (by linarith [hb (by linarith) (by linarith)])
      · exact .inr hH
    rcases hzone with hd1 | ⟨hp, h9⟩
    · by_cases hX : ringX 1 s ∈ Icc (13 / 5 : ℝ) (22 / 5)
      · rcases core_cases hs with ⟨e, -⟩ | ⟨-, -, h', h4⟩ | ⟨e, -, -⟩
        · linarith [hX.2]
        · exact square_above (by linarith [hz (by linarith)]) (by linarith [h'.1])
        · linarith [hX.1, smoothStep_nonneg (13 / 20) (19 / 20) s]
      · exact square_off (fun e => hX (e ▸ ⟨x0, x1⟩)) (.inl (by linarith))
    · exact square_side (hp.trans_le (h.sides.2.1.trans p0)) (by linarith [(core_left hs h9).1])
  · exact absurd (.inl rfl) h234
  · exact absurd (.inr (.inl rfl)) h234
  · exact absurd (.inr (.inr rfl)) h234
  · exact square_above (by linarith) (by linarith [hs.1])
  · exact square_above (by linarith) (by linarith [hs.1])
  · exact square_above (by linarith) (by linarith [hs.1])

/-- The upper vertex and the ribbons. -/
theorem avoid_upFan {r : Fin 8} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ((r = 5 ∨ r = 6 ∨ r = 7) ∧ s = 0 ∧ q.2 = 1) ∨
      StageApart (γ r s) (ringColumnStrand r s) (κ 1 q) (ringColumnSquare 1 q) := by
  obtain ⟨-, ⟨p0, p1⟩, z0, z1⟩ := h.square_mem 1 hq
  obtain ⟨-, -, ⟨x0, x1⟩, ⟨y0, y1⟩, -⟩ := square_bounds hq
  obtain ⟨-, w2, w4, w5, w6, w7, w0, -, -, -⟩ := h.height_mem hs
  obtain ⟨-, -, l3, l4, -, -⟩ := h.levels
  obtain ⟨v0, v2, v3, v4, v5, v6, v7⟩ := ringColumnHeight_values s
  obtain ⟨e2, -, -, -, -⟩ := ringX_still s
  by_cases h567 : r = 5 ∨ r = 6 ∨ r = 7
  · by_cases he : s = 0 ∧ q.2 = 1
    · exact .inl ⟨h567, he⟩
    obtain ⟨-, -, -, e5, e6, e7, -⟩ := h.ring_ends
    have hr : r ≠ 1 ∧ r ≠ 3 ∧ (γ r 0).2.2 = Z 1 1 ∧ 10 + s ≤ ringColumnHeight r s := by
      rcases h567 with rfl | rfl | rfl
      · exact ⟨by decide, by decide, e5, by linarith⟩
      · exact ⟨by decide, by decide, e6, by linarith [hs.1]⟩
      · exact ⟨by decide, by decide, e7, by linarith [hs.1]⟩
    have hZ : Z 1 1 ≤ (γ r s).2.2 ∧ (0 < s → Z 1 1 < (γ r s).2.2) :=
      ⟨hr.2.2.1 ▸ (h.strictMonoOn_height hr.1 hr.2.1).monotoneOn (left_mem_Icc.2 zero_le_one) hs
        hs.1, fun hp => hr.2.2.1 ▸ h.strictMonoOn_height hr.1 hr.2.1
          (left_mem_Icc.2 zero_le_one) hs hp⟩
    refine .inr (square_above ?_ ?_)
    · rcases eq_or_lt_of_le hs.1 with e | e
      · have hq1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 fun e' => he ⟨e.symm, e'⟩
        rw [(h.box 1).eq]
        exact lt_of_lt_of_le ((h.box 1).strictMonoOn.2 hq.2 (right_mem_Icc.2 zero_le_one) hq1) hZ.1
      · exact z1.trans_lt (hZ.2 e)
    · rcases eq_or_lt_of_le hs.1 with e | e
      · have hq1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 fun e' => he ⟨e.symm, e'⟩
        simp only [squareY, ringColumnRect, RingCoupon.rect]
        linarith [hr.2.2.2]
      · linarith [hr.2.2.2]
  refine .inr ?_
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact square_off (by linarith [(line_mem s).2]) (.inr (by linarith [h.handle_lt_ring.2.2]))
  · have hH : (γ 1 s).2.2 < (κ 1 q).2.2 := (h.core_top s hs).trans_le (l4.trans z0)
    by_cases hX : 19 / 5 ≤ ringX 1 s
    · refine square_below hH ?_
      rcases core_cases hs with ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ | ⟨e, -, -⟩
      · linarith
      · linarith [h'.2]
      · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]
    · exact square_off (by linarith) (.inr hH.ne)
  · by_cases hH : (γ 2 s).2.2 = (κ 1 q).2.2
    · exact square_side (((h.outer s hs).2.2.1 ⟨hH ▸ z0, hH ▸ z1⟩).trans_le p0) (by linarith)
    · exact square_off (by linarith) (.inr hH)
  · have hx := (DefectTQFT.FRS.middle_mem s).2
    by_cases hH : (γ 3 s).2.2 = (κ 1 q).2.2
    · obtain ⟨hp, -⟩ := (h.middle_mem s hs).2.2.2 (by linarith)
      exact square_side (by linarith [h.left_bound.1, h.sides.2.2.1]) (by linarith)
    · exact square_off (by linarith) (.inr hH)
  · rcases lt_or_ge (ringColumnHeight 4 s) (23 / 5) with hy | hy
    · exact square_below (by linarith [lt_of_not_ge fun hn => not_lt.2 (h.right_high s hs hn) hy])
        (by linarith)
    · have hX : ringX 4 s = 6 := by
        rcases right_cases s with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e, -⟩
        · linarith
        · linarith [h'.2]
        · exact e
      by_cases hH : (γ 4 s).2.2 = (κ 1 q).2.2
      · exact square_side' (p1.trans_lt ((h.outer s hs).2.2.2 ⟨hH ▸ z0, hH ▸ z1⟩)) (by linarith)
      · exact square_off (by linarith) (.inr hH)
  · exact absurd (.inl rfl) h567
  · exact absurd (.inr (.inl rfl)) h567
  · exact absurd (.inr (.inr rfl)) h567

/-- The left edge and the ribbons. -/
theorem avoid_edgeLeft {r : Fin 8} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ((r = 2 ∨ r = 5) ∧ s = 1 ∧ q.2 = 0) ∨
      StageApart (γ r s) (ringColumnStrand r s) (κ 2 q) (ringColumnSquare 2 q) := by
  obtain ⟨-, ⟨p0, p1⟩, z0, z1⟩ := h.square_mem 2 hq
  obtain ⟨-, -, -, -, ⟨x0, x1⟩, ⟨y0, y1⟩, -⟩ := square_bounds hq
  obtain ⟨-, w2, w4, w5, w6, w7, w0, -, -, -⟩ := h.height_mem hs
  obtain ⟨-, -, l3, l4, l5, -⟩ := h.levels
  obtain ⟨v0, v2, v3, v4, v5, v6, v7⟩ := ringColumnHeight_values s
  obtain ⟨e2, -, e6, e7, -⟩ := ringX_still s
  obtain ⟨-, q4, q7, q6⟩ := h.ring_places s hs
  have hQ := h.sides.2.2.2.2.1
  have hk := (h.box_lt 1).2
  by_cases h25 : r = 2 ∨ r = 5
  · by_cases he : s = 1 ∧ q.2 = 0
    · exact .inl ⟨h25, he⟩
    obtain ⟨-, -, -, -, -, -, f2, f5, -⟩ := h.ring_ends
    have hr : r ≠ 1 ∧ r ≠ 3 ∧ (γ r 1).2.2 = Z 2 0 ∧ ringColumnHeight r s ≤ 10 + s := by
      rcases h25 with rfl | rfl
      · exact ⟨by decide, by decide, f2, by linarith [hs.2]⟩
      · exact ⟨by decide, by decide, f5, by linarith⟩
    have hZ : (γ r s).2.2 ≤ Z 2 0 ∧ (s < 1 → (γ r s).2.2 < Z 2 0) :=
      ⟨hr.2.2.1 ▸ (h.strictMonoOn_height hr.1 hr.2.1).monotoneOn hs (right_mem_Icc.2 zero_le_one)
        hs.2, fun hp => hr.2.2.1 ▸ h.strictMonoOn_height hr.1 hr.2.1 hs
          (right_mem_Icc.2 zero_le_one) hp⟩
    refine .inr (square_below ?_ ?_)
    · rcases eq_or_lt_of_le hs.2 with e | e
      · have hq1 : 0 < q.2 := lt_of_le_of_ne hq.2.1 fun e' => he ⟨e, e'.symm⟩
        rw [(h.box 2).eq]
        exact lt_of_le_of_lt hZ.1 ((h.box 2).strictMonoOn.2 (left_mem_Icc.2 zero_le_one) hq.2 hq1)
      · exact (hZ.2 e).trans_le z0
    · rcases eq_or_lt_of_le hs.2 with e | e
      · have hq1 : 0 < q.2 := lt_of_le_of_ne hq.2.1 fun e' => he ⟨e, e'.symm⟩
        simp only [squareY, ringColumnRect, RingCoupon.rect]
        linarith [hr.2.2.2]
      · linarith [hr.2.2.2]
  refine .inr ?_
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact square_off (by linarith [(line_mem s).2]) (.inr (by linarith [h.handle_lt_ring.2.2]))
  · have hH : (γ 1 s).2.2 < (κ 2 q).2.2 := (h.core_top s hs).trans_le (by linarith)
    by_cases hX : 14 / 5 ≤ ringX 1 s
    · refine square_below hH ?_
      rcases core_cases hs with ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ | ⟨e, -, -⟩
      · linarith
      · linarith [h'.2]
      · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]
    · exact square_off (by linarith) (.inr hH.ne)
  · exact absurd (.inl rfl) h25
  · by_cases hM : M ≤ (γ 3 s).2.2
    · obtain ⟨hp, hy⟩ := (h.middle_mem s hs).2.2.2 hM
      refine square_side (by linarith [h.left_bound.1, h.sides.2.2.2.1]) ?_
      rcases middle_cases s with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · linarith
      · linarith [h'.2]
      · linarith
      · linarith [smoothStep_nonneg 14 15 (ringColumnHeight 3 s)]
      · linarith
    · have hH : (γ 3 s).2.2 < (κ 2 q).2.2 := (not_le.1 hM).trans_le (by linarith)
      rcases middle_cases s with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact square_below hH (by linarith)
      · exact square_below hH (by linarith [h'.2])
      · exact square_off (by linarith) (.inr hH.ne)
      · exact square_off (by linarith [smoothStep_nonneg 14 15 (ringColumnHeight 3 s)])
          (.inr hH.ne)
      · exact square_off (by linarith) (.inr hH.ne)
  · rcases lt_or_ge (ringColumnHeight 4 s) (23 / 5) with hy | hy
    · exact square_below (by linarith [lt_of_not_ge fun hn => not_lt.2 (h.right_high s hs hn) hy])
        (by linarith)
    · refine square_side' (p1.trans_lt (by linarith)) ?_
      rcases right_cases s with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨e, -⟩
      · linarith
      · linarith [h'.2]
      · linarith
  · exact absurd (.inr rfl) h25
  · exact square_side' (p1.trans_lt (by linarith)) (by linarith)
  · exact square_side' (p1.trans_lt (by linarith)) (by linarith)

/-- The right edge and the ribbons. -/
theorem avoid_edgeRight {r : Fin 8} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ((r = 7 ∨ r = 4) ∧ s = 1 ∧ q.2 = 0) ∨
      StageApart (γ r s) (ringColumnStrand r s) (κ 3 q) (ringColumnSquare 3 q) := by
  obtain ⟨-, ⟨p0, -⟩, z0, -⟩ := h.square_mem 3 hq
  obtain ⟨-, -, -, -, -, -, ⟨x0, -⟩, ⟨y0, -⟩, -⟩ := square_bounds hq
  obtain ⟨v0, v2, v3, v4, v5, v6, v7⟩ := ringColumnHeight_values s
  obtain ⟨e2, e5, e6, -⟩ := ringX_still s
  obtain ⟨⟨q2, q5⟩, -, -, q6⟩ := h.ring_places s hs
  have hQ := h.sides.2.2.2.2.2
  by_cases h47 : r = 7 ∨ r = 4
  · by_cases he : s = 1 ∧ q.2 = 0
    · exact .inl ⟨h47, he⟩
    obtain ⟨-, -, -, -, -, -, -, -, f4, f7⟩ := h.ring_ends
    have hr : r ≠ 1 ∧ r ≠ 3 ∧ (γ r 1).2.2 = Z 3 0 ∧ ringColumnHeight r s ≤ 10 + 5 / 2 * s := by
      rcases h47 with rfl | rfl
      · exact ⟨by decide, by decide, f7, by linarith⟩
      · exact ⟨by decide, by decide, f4, by linarith [hs.2]⟩
    have hZ : (γ r s).2.2 ≤ Z 3 0 ∧ (s < 1 → (γ r s).2.2 < Z 3 0) :=
      ⟨hr.2.2.1 ▸ (h.strictMonoOn_height hr.1 hr.2.1).monotoneOn hs (right_mem_Icc.2 zero_le_one)
        hs.2, fun hp => hr.2.2.1 ▸ h.strictMonoOn_height hr.1 hr.2.1 hs
          (right_mem_Icc.2 zero_le_one) hp⟩
    refine .inr (square_below ?_ ?_)
    · rcases eq_or_lt_of_le hs.2 with e | e
      · have hq1 : 0 < q.2 := lt_of_le_of_ne hq.2.1 fun e' => he ⟨e, e'.symm⟩
        rw [(h.box 3).eq]
        exact lt_of_le_of_lt hZ.1 ((h.box 3).strictMonoOn.2 (left_mem_Icc.2 zero_le_one) hq.2 hq1)
      · exact (hZ.2 e).trans_le z0
    · rcases eq_or_lt_of_le hs.2 with e | e
      · have hq1 : 0 < q.2 := lt_of_le_of_ne hq.2.1 fun e' => he ⟨e, e'.symm⟩
        simp only [squareY, ringColumnRect, RingCoupon.rect]
        linarith [hr.2.2.2]
      · linarith [hr.2.2.2]
  refine .inr ?_
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact square_side (by linarith [h.line.1 s hs]) (by linarith [(line_mem s).2])
  · exact square_side (by linarith [h.core_antitone.2 s hs]) (by linarith [(core_mem hs).2])
  · exact square_side (by linarith [q2.2]) (by linarith)
  · exact square_side (by linarith [(h.middle_mem s hs).1])
      (by linarith [(DefectTQFT.FRS.middle_mem s).2])
  · exact absurd (.inr rfl) h47
  · exact square_side (by linarith [q5.2]) (by linarith)
  · exact square_side (by linarith) (by linarith)
  · exact absurd (.inl rfl) h47

/-- **The ribbons keep off the rectangles** except at the legs. -/
theorem avoid (r : Fin 8) (c : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (∃ e top, (r, e) ∈ ringColumnLegs c top ∧ s = level e ∧ q.2 = level top) ∨
      StageApart (γ r s) (ringColumnStrand r s) (κ c q) (ringColumnSquare c q) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by revert c; decide
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine (h.avoid_lowFan hs hq).imp_left fun ⟨hr, e, e'⟩ =>
      ⟨false, true, ?_, by simp [level, e], by simp [level, e']⟩
    rcases hr with rfl | rfl | rfl <;> decide
  · refine (h.avoid_upFan hs hq).imp_left fun ⟨hr, e, e'⟩ =>
      ⟨false, true, ?_, by simp [level, e], by simp [level, e']⟩
    rcases hr with rfl | rfl | rfl <;> decide
  · refine (h.avoid_edgeLeft hs hq).imp_left fun ⟨hr, e, e'⟩ =>
      ⟨true, false, ?_, by simp [level, e], by simp [level, e']⟩
    rcases hr with rfl | rfl <;> decide
  · refine (h.avoid_edgeRight hs hq).imp_left fun ⟨hr, e, e'⟩ =>
      ⟨true, false, ?_, by simp [level, e], by simp [level, e']⟩
    rcases hr with rfl | rfl <;> decide
  · rcases h.avoid_handle (r := r) hs hq with ⟨rfl, e, e'⟩ | ⟨rfl, e, e'⟩ | hap
    · exact .inl ⟨true, false, by decide, by simp [level, e], by simp [level, e']⟩
    · exact .inl ⟨true, true, by decide, by simp [level, e], by simp [level, e']⟩
    · exact .inr hap

end IsRingPicture

end DefectTQFT.FRS

end
