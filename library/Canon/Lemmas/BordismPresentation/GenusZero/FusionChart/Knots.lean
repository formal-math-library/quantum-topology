/-
Graphs for the chart of the outer piece of the fusion model.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation.Lower
import Mathlib.Tactic.IntervalCases

/-!
# Graphs for the outer piece of the fusion model

The lower half of the disc of radius `2` is cut by the graphs of its boundary, of the seams of the
standard pair of pants and of the arcs of its holes; the lower half of the disc of radius `4` by
those of the outer piece of the fusion model, with holes about `-1` and `2` of radius `2` and
`1/2`.

## Main results

* `BordismPresentation.GenusZero.moveAbscissa`: the abscissae along the five graphs.
* `BordismPresentation.GenusZero.fusion_layer_eq_iff`: their layers degenerate at corresponding
  abscissae.
-/

open Set

noncomputable section

namespace BordismPresentation.GenusZero

/-- The height of the upper arcs of the holes of the outer piece. -/
def outerHoleArc (X : ℝ) : ℝ :=
  √(max 0 (max (4 - (X + 1) ^ 2) (1 / 4 - (X - 2) ^ 2)))

/-- The height of the circle of radius `4`. -/
def bigArc (X : ℝ) : ℝ :=
  √(16 - X ^ 2)

/-- The seams from the lowest point of the outer circle, as a graph. -/
def spokeLine (X : ℝ) : ℝ :=
  max (-4 - 2 * X) (-4 + 7 / 4 * X)

/-- The bent seam, as a graph. -/
def bentLine (X : ℝ) : ℝ :=
  max (-2) (-2 + 3 / 2 * (X - 1))

/-- The five graphs of the lower half of the standard pair of pants with its holes filled. -/
def pantsGraph : ℕ → ℝ → ℝ
  | 0, x => -outerArc x
  | 1, x => min (-holeArc x) (3 / 2 * |x| - 2)
  | 2, x => max (min (-holeArc x) (3 / 2 * |x| - 2)) (-(1 / 2))
  | 3, x => -holeArc x
  | _, _ => 0

/-- The five graphs of the lower half of the fusion model's outer piece with its holes filled. -/
def pieceGraph : ℕ → ℝ → ℝ
  | 0, X => -bigArc X
  | 1, X => min (-outerHoleArc X) (spokeLine X)
  | 2, X => max (min (-outerHoleArc X) (spokeLine X)) (min (-outerHoleArc X) (bentLine X))
  | 3, X => -outerHoleArc X
  | _, _ => 0

/-- The positive part. -/
def ramp (v : ℝ) : ℝ :=
  max 0 v

/-- The abscissae along the five graphs: doubled on the outer circle, affine on each hole. -/
def moveAbscissa : ℕ → ℝ → ℝ
  | 0, x => 2 * x
  | 1, x => 2 * x + 2 * ramp (x + 3 / 2) - 3 * ramp (x + 1) + ramp x - ramp (x - 1) +
      2 * ramp (x - 3 / 2)
  | 2, x => 2 * x + 2 * ramp (x + 3 / 2) - 7 / 2 * ramp (x + 1 / 2) + 1 / 2 * ramp (x - 1 / 2) +
      2 * ramp (x - 3 / 2)
  | _, x => 2 * x + 2 * ramp (x + 3 / 2) - 7 / 2 * ramp (x + 1 / 2) + 1 / 2 * ramp (x - 1 / 2) +
      2 * ramp (x - 3 / 2)

theorem continuous_pantsGraph (i : ℕ) : Continuous (pantsGraph i) := by
  have := continuous_holeArc
  have := continuous_outerArc
  match i with
  | 0 => exact this.neg
  | 1 => show Continuous fun x => min (-holeArc x) (3 / 2 * |x| - 2); fun_prop
  | 2 =>
    show Continuous fun x => max (min (-holeArc x) (3 / 2 * |x| - 2)) (-(1 / 2))
    fun_prop
  | 3 => show Continuous fun x => -holeArc x; fun_prop
  | n + 4 => exact continuous_const

theorem continuous_pieceGraph (i : ℕ) : Continuous (pieceGraph i) := by
  have h1 : Continuous outerHoleArc := by unfold outerHoleArc; fun_prop
  have h2 : Continuous bigArc := by unfold bigArc; fun_prop
  have h3 : Continuous spokeLine := by unfold spokeLine; fun_prop
  have h4 : Continuous bentLine := by unfold bentLine; fun_prop
  match i with
  | 0 => exact h2.neg
  | 1 => show Continuous fun X => min (-outerHoleArc X) (spokeLine X); fun_prop
  | 2 =>
    show Continuous fun X =>
      max (min (-outerHoleArc X) (spokeLine X)) (min (-outerHoleArc X) (bentLine X))
    fun_prop
  | 3 => show Continuous fun X => -outerHoleArc X; fun_prop
  | n + 4 => exact continuous_const

theorem moveAbscissa_eq_of_one_le {x : ℝ} (hx : 1 ≤ |x|) :
    moveAbscissa 1 x = moveAbscissa 2 x := by
  simp only [moveAbscissa, ramp]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [max_eq_right (by linarith : 0 ≤ x + 1), max_eq_right h,
      max_eq_right (by linarith : 0 ≤ x + 1 / 2), max_eq_right (by linarith : 0 ≤ x - 1),
      max_eq_right (by linarith : 0 ≤ x - 1 / 2)]
    ring
  · rw [abs_of_nonpos h] at hx
    rw [max_eq_left (by linarith : x + 1 ≤ 0), max_eq_left h,
      max_eq_left (by linarith : x + 1 / 2 ≤ 0), max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - 1 / 2 ≤ 0)]
    ring

theorem moveAbscissa_spec (i : ℕ) :
    Continuous (moveAbscissa i) ∧ StrictMono (moveAbscissa i) ∧ moveAbscissa i (-2) = -4 ∧
      moveAbscissa i 2 = 4 := by
  have hc : Continuous ramp := by unfold ramp; fun_prop
  have hr : ∀ {x y : ℝ}, x ≤ y → ∀ a, ramp (x + a) ≤ ramp (y + a) ∧
      ramp (y + a) - ramp (x + a) ≤ y - x := by
    intro x y h a
    simp only [ramp]
    constructor
    · exact max_le_max_left 0 (by linarith)
    · rcases le_total 0 (x + a) with h1 | h1
      · rw [max_eq_right h1, max_eq_right (by linarith : 0 ≤ y + a)]; linarith
      · rw [max_eq_left h1]
        rcases le_total 0 (y + a) with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
  match i with
  | 0 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Continuous fun x : ℝ => 2 * x
      fun_prop
    · intro x y h; simp only [moveAbscissa]; linarith
    · simp only [moveAbscissa]; norm_num
    · simp only [moveAbscissa]; norm_num
  | 1 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Continuous fun x : ℝ => 2 * x + 2 * ramp (x + 3 / 2) - 3 * ramp (x + 1) + ramp x -
        ramp (x - 1) + 2 * ramp (x - 3 / 2)
      fun_prop
    · intro x y h
      simp only [moveAbscissa, ramp]
      rcases le_total 0 (x + 3 / 2) with a | a <;> rcases le_total 0 (y + 3 / 2) with a' | a' <;>
        rcases le_total 0 (x + 1) with b | b <;> rcases le_total 0 (y + 1) with b' | b' <;>
        simp only [max_eq_left, max_eq_right, a, a', b, b'] <;>
        first
        | linarith
        | (rcases le_total 0 x with c | c <;> rcases le_total 0 y with c' | c' <;>
            simp only [max_eq_left, max_eq_right, c, c'] <;>
            first
            | linarith
            | (have e := hr h.le (-(3 / 2))
               simp only [ramp, ← sub_eq_add_neg] at e
               rcases le_total 0 (x - 1) with d | d <;> rcases le_total 0 (y - 1) with d' | d' <;>
                 simp only [max_eq_left, max_eq_right, d, d'] <;> linarith [e.1, e.2]))
    · simp only [moveAbscissa, ramp]; norm_num
    · simp only [moveAbscissa, ramp]; norm_num
  | n + 2 =>
    have key : moveAbscissa (n + 2) = moveAbscissa 2 := by
      match n with
      | 0 => rfl
      | m + 1 => rfl
    rw [key]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Continuous fun x : ℝ => 2 * x + 2 * ramp (x + 3 / 2) - 7 / 2 * ramp (x + 1 / 2) +
        1 / 2 * ramp (x - 1 / 2) + 2 * ramp (x - 3 / 2)
      fun_prop
    · intro x y h
      simp only [moveAbscissa]
      have c := hr h.le (-(1 / 2))
      have d := hr h.le (-(3 / 2))
      have b := hr h.le (1 / 2)
      simp only [← sub_eq_add_neg] at c d
      by_cases hy : y + 3 / 2 ≤ 0
      · simp only [ramp] at b c d ⊢
        rw [max_eq_left hy, max_eq_left (by linarith : x + 3 / 2 ≤ 0),
          max_eq_left (by linarith : y + 1 / 2 ≤ 0), max_eq_left (by linarith : x + 1 / 2 ≤ 0)]
        linarith [c.1, d.1]
      · by_cases hx : x + 3 / 2 ≤ 0
        · simp only [ramp] at b c d ⊢
          rw [max_eq_left hx, max_eq_right (by linarith : 0 ≤ y + 3 / 2),
            max_eq_left (by linarith : x + 1 / 2 ≤ 0)] at *
          rcases le_total 0 (y + 1 / 2) with e | e
          · rw [max_eq_right e] at *; linarith [c.1, d.1]
          · rw [max_eq_left e] at *; linarith [c.1, d.1]
        · simp only [ramp] at b c d ⊢
          rw [max_eq_right (by linarith : 0 ≤ x + 3 / 2),
            max_eq_right (by linarith : 0 ≤ y + 3 / 2)]
          linarith [b.2, c.1, d.1]
    · simp only [moveAbscissa, ramp]; norm_num
    · simp only [moveAbscissa, ramp]; norm_num

theorem moveAbscissa_values :
    moveAbscissa 1 (-1) = -1 ∧ moveAbscissa 1 0 = 0 ∧ moveAbscissa 1 1 = 2 ∧
      moveAbscissa 2 (-1) = -1 ∧ moveAbscissa 2 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [moveAbscissa, ramp] <;> norm_num

theorem outerHoleArc_nonneg (X : ℝ) : 0 ≤ outerHoleArc X :=
  Real.sqrt_nonneg _

theorem outerHoleArc_le_iff {X y : ℝ} (hy : 0 ≤ y) :
    outerHoleArc X ≤ y ↔ 4 ≤ (X + 1) ^ 2 + y ^ 2 ∧ 1 / 4 ≤ (X - 2) ^ 2 + y ^ 2 := by
  rw [outerHoleArc, Real.sqrt_le_iff, and_iff_right hy, max_le_iff, max_le_iff,
    and_iff_right (sq_nonneg y)]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem le_bigArc_iff {X y : ℝ} (hy : 0 ≤ y) (hX : |X| ≤ 4) :
    y ≤ bigArc X ↔ X ^ 2 + y ^ 2 ≤ 16 := by
  rw [bigArc, Real.le_sqrt hy (by nlinarith [sq_abs X, abs_nonneg X])]
  constructor <;> intro h <;> linarith

theorem pantsGraph_le (i : ℕ) {x : ℝ} (hx : |x| ≤ 2) : pantsGraph i x ≤ pantsGraph (i + 1) x := by
  obtain ⟨h0, h1, h2⟩ := pantsKnot_le hx
  match i with
  | 0 => simpa [pantsKnot, pantsGraph] using h0
  | 1 => exact le_max_left _ _
  | 2 =>
    have := holeArc_le_half x
    exact max_le (min_le_left _ _) (show -(1 / 2) ≤ -holeArc x by linarith)
  | 3 => exact neg_nonpos.2 (holeArc_nonneg x)
  | n + 4 => exact le_rfl

theorem pieceGraph_le (i : ℕ) {X : ℝ} (hX : |X| ≤ 4) : pieceGraph i X ≤ pieceGraph (i + 1) X := by
  match i with
  | 0 =>
    have hhole : outerHoleArc X ≤ bigArc X := by
      rw [outerHoleArc_le_iff (show 0 ≤ bigArc X from Real.sqrt_nonneg _), bigArc,
        Real.sq_sqrt (by nlinarith [sq_abs X, abs_nonneg X])]
      constructor <;> nlinarith [abs_le.1 hX]
    refine le_min (neg_le_neg hhole) ?_
    have hb : 0 ≤ bigArc X := Real.sqrt_nonneg _
    rcases le_total X 0 with h | h
    · refine le_max_of_le_left ?_
      by_cases h' : -4 - 2 * X ≥ 0
      · show -bigArc X ≤ -4 - 2 * X; linarith
      · have : 4 + 2 * X ≤ bigArc X := by
          rw [le_bigArc_iff (by linarith) hX]; nlinarith
        show -bigArc X ≤ -4 - 2 * X
        linarith
    · refine le_max_of_le_right ?_
      by_cases h' : -4 + 7 / 4 * X ≥ 0
      · show -bigArc X ≤ -4 + 7 / 4 * X; linarith
      · have : 4 - 7 / 4 * X ≤ bigArc X := by
          rw [le_bigArc_iff (by linarith) hX]; nlinarith
        show -bigArc X ≤ -4 + 7 / 4 * X
        linarith
  | 1 => exact le_max_left _ _
  | 2 => exact max_le (min_le_left _ _) (min_le_left _ _)
  | 3 => exact neg_nonpos.2 (outerHoleArc_nonneg X)
  | n + 4 => exact le_rfl

/-- Outside the range of the seams the graphs below the holes coincide with the edge. -/
theorem piece_outside {X : ℝ} (h : X ≤ -1 ∨ 2 ≤ X) :
    pieceGraph 1 X = -outerHoleArc X ∧ pieceGraph 2 X = -outerHoleArc X := by
  have key : -outerHoleArc X ≤ spokeLine X := by
    rcases h with h | h
    · refine le_max_of_le_left ?_
      by_cases h' : -4 - 2 * X ≥ 0
      · linarith [outerHoleArc_nonneg X]
      · rw [not_le] at h'
        have : 4 + 2 * X ≤ outerHoleArc X := by
          rw [outerHoleArc, Real.le_sqrt (by linarith) (le_max_left _ _)]
          refine le_max_of_le_right (le_max_of_le_left ?_)
          nlinarith
        linarith
    · refine le_max_of_le_right ?_
      by_cases h' : -4 + 7 / 4 * X ≥ 0
      · linarith [outerHoleArc_nonneg X]
      · rw [not_le] at h'
        have : 4 - 7 / 4 * X ≤ outerHoleArc X := by
          rw [outerHoleArc, Real.le_sqrt (by linarith) (le_max_left _ _)]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          nlinarith
        linarith
  constructor
  · exact min_eq_left key
  · show max (min _ _) _ = _
    rw [min_eq_left key]
    exact max_eq_left (min_le_left _ _)

/-- Between the ends of the seams the graphs are the seams, strictly below the edge. -/
theorem piece_inside {X : ℝ} (h1 : -1 < X) (h2 : X < 2) :
    pieceGraph 1 X = spokeLine X ∧ pieceGraph 2 X = bentLine X ∧
      spokeLine X < bentLine X ∧ bentLine X < -outerHoleArc X := by
  have hline : spokeLine X < bentLine X := by
    refine max_lt (lt_max_of_lt_left (by linarith)) ?_
    by_cases h : X ≤ 1
    · exact lt_max_of_lt_left (by linarith)
    · exact lt_max_of_lt_right (by linarith [not_le.1 h])
  have hb : bentLine X < -outerHoleArc X := by
    have hneg : bentLine X < 0 := max_lt (by norm_num) (by linarith)
    rw [lt_neg, outerHoleArc, Real.sqrt_lt (le_max_left _ _) (by linarith)]
    refine max_lt (by nlinarith) (max_lt ?_ ?_)
    · by_cases h : X ≤ 1
      · rw [bentLine, max_eq_left (by linarith)]; nlinarith
      · rw [not_le] at h
        rw [bentLine, max_eq_right (by linarith)]; nlinarith
    · by_cases h : X ≤ 1
      · rw [bentLine, max_eq_left (by linarith)]; nlinarith
      · rw [not_le] at h
        rw [bentLine, max_eq_right (by linarith)]; nlinarith
  have e1 : pieceGraph 1 X = spokeLine X := min_eq_right (hline.trans hb).le
  have e2 : pieceGraph 2 X = bentLine X := by
    show max (min _ _) (min _ _) = _
    rw [min_eq_right (hline.trans hb).le, min_eq_right hb.le, max_eq_right hline.le]
  exact ⟨e1, e2, hline, hb⟩

theorem pants_inside {x : ℝ} (h : |x| < 1) :
    pantsGraph 1 x = 3 / 2 * |x| - 2 ∧ pantsGraph 2 x = -(1 / 2) ∧
      3 / 2 * |x| - 2 < -(1 / 2) ∧ -(1 / 2) < -holeArc x := by
  have hg : holeArc x < 1 / 2 :=
    lt_of_le_of_ne (holeArc_le_half x) fun e => h.ne (holeArc_eq_half_iff.1 e)
  have e1 : min (-holeArc x) (3 / 2 * |x| - 2) = 3 / 2 * |x| - 2 := min_eq_right (by linarith)
  refine ⟨e1, ?_, by linarith, by linarith⟩
  show max (min _ _) _ = _
  rw [e1]
  exact max_eq_right (by linarith)

theorem pants_outside {x : ℝ} (h : 1 ≤ |x|) :
    pantsGraph 1 x = -holeArc x ∧ pantsGraph 2 x = -holeArc x := by
  have key : -holeArc x ≤ 3 / 2 * |x| - 2 := by
    by_cases h' : 4 / 3 ≤ |x|
    · linarith [holeArc_nonneg x]
    · rw [not_le] at h'
      have : 2 - 3 / 2 * |x| ≤ holeArc x := by
        rw [holeArc, Real.le_sqrt (by linarith) (le_max_left _ _)]
        exact le_max_of_le_right (by nlinarith)
      linarith
  refine ⟨min_eq_left key, ?_⟩
  show max (min _ _) _ = _
  rw [min_eq_left key]
  exact max_eq_left (by linarith [holeArc_le_half x])

theorem pants_bottom_eq_iff {x : ℝ} (hx : |x| ≤ 2) :
    pantsGraph 0 x = pantsGraph 1 x ↔ x = 0 ∨ |x| = 2 := by
  constructor
  · intro h
    by_cases h1 : |x| < 1
    · rw [(pants_inside h1).1] at h
      have h' : outerArc x = 2 - 3 / 2 * |x| := by
        have : -outerArc x = 3 / 2 * |x| - 2 := h
        linarith
      have hs := outerArc_sq hx
      rw [h'] at hs
      have hz : |x| * (13 / 4 * |x| - 6) = 0 := by nlinarith [sq_abs x]
      rcases mul_eq_zero.1 hz with h0 | h0
      · exact Or.inl (abs_eq_zero.1 h0)
      · linarith
    · rw [not_lt] at h1
      rw [(pants_outside h1).1] at h
      have he : outerArc x = holeArc x := neg_injective h
      right
      by_contra hne
      have hlt : |x| < 2 := lt_of_le_of_ne hx hne
      have hs := outerArc_sq hx
      have hp : 0 < outerArc x := Real.sqrt_pos.2 (by nlinarith [sq_abs x, abs_nonneg x])
      rcases le_total (1 / 4 - (|x| - 1) ^ 2) 0 with h4 | h4
      · rw [holeArc, max_eq_left h4, Real.sqrt_zero] at he
        linarith
      · rw [he, holeArc, max_eq_right h4, Real.sq_sqrt h4] at hs
        nlinarith [sq_abs x]
  · rintro (rfl | h)
    · rw [(pants_inside (by norm_num)).1]
      show -outerArc 0 = _
      rw [outerArc_zero]; norm_num
    · rw [(pants_outside (by linarith)).1]
      show -outerArc x = _
      rw [outerArc_two h, holeArc_two h]

theorem piece_bottom_eq_iff {X : ℝ} (hX : |X| ≤ 4) :
    pieceGraph 0 X = pieceGraph 1 X ↔ X = 0 ∨ |X| = 4 := by
  have hs : bigArc X ^ 2 = 16 - X ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs X, abs_nonneg X])
  have h0 : pieceGraph 0 X = -bigArc X := rfl
  by_cases hin : -1 < X ∧ X < 2
  · rw [(piece_inside hin.1 hin.2).1, h0]
    constructor
    · intro h
      rcases max_choice (-4 - 2 * X) (-4 + 7 / 4 * X) with e | e <;>
        rw [spokeLine, e] at h
      · have h' : bigArc X = 4 + 2 * X := by linarith
        rw [h'] at hs
        have hz : X * (5 * X + 16) = 0 := by nlinarith
        rcases mul_eq_zero.1 hz with z | z
        · exact Or.inl z
        · linarith
      · have h' : bigArc X = 4 - 7 / 4 * X := by linarith
        rw [h'] at hs
        have hz : X * (65 / 16 * X - 14) = 0 := by nlinarith
        rcases mul_eq_zero.1 hz with z | z
        · exact Or.inl z
        · linarith
    · rintro (rfl | h)
      · rw [bigArc, show (16 : ℝ) - 0 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          spokeLine]
        norm_num
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 h with e | e <;> linarith [hin.1, hin.2]
  · have hout : X ≤ -1 ∨ 2 ≤ X := by
      rcases not_and_or.1 hin with h | h
      · exact Or.inl (not_lt.1 h)
      · exact Or.inr (not_lt.1 h)
    rw [(piece_outside hout).1, h0, neg_inj]
    constructor
    · intro he
      right
      by_contra hne
      have hlt : |X| < 4 := lt_of_le_of_ne hX hne
      have hp : 0 < bigArc X := Real.sqrt_pos.2 (by nlinarith [sq_abs X, abs_nonneg X])
      have hm : 0 ≤ max (4 - (X + 1) ^ 2) (1 / 4 - (X - 2) ^ 2) := by
        by_contra hc
        rw [he, outerHoleArc, max_eq_left (not_le.1 hc).le, Real.sqrt_zero] at hp
        exact lt_irrefl _ hp
      rw [he, outerHoleArc, max_eq_right hm, Real.sq_sqrt hm] at hs
      rcases max_choice (4 - (X + 1) ^ 2) (1 / 4 - (X - 2) ^ 2) with e | e <;> rw [e] at hs <;>
        nlinarith [abs_le.1 hX]
    · rintro (h | h)
      · subst h; rcases hout with h | h <;> linarith
      · rw [bigArc, ← sq_abs X, h, outerHoleArc]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 h with e | e <;> subst e <;> norm_num

theorem moveAbscissa_sides {x : ℝ} :
    (|x| < 1 → ∀ i, i = 1 ∨ i = 2 → -1 < moveAbscissa i x ∧ moveAbscissa i x < 2) ∧
      (1 ≤ |x| → ∀ i, i = 1 ∨ i = 2 → moveAbscissa i x ≤ -1 ∨ 2 ≤ moveAbscissa i x) := by
  obtain ⟨v1, -, v3, v4, v5⟩ := moveAbscissa_values
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · obtain ⟨l, r⟩ := abs_lt.1 h
    have m := (moveAbscissa_spec i).2.1
    have a := m l
    have b := m r
    rcases hi with rfl | rfl
    · rw [v1] at a; rw [v3] at b; exact ⟨a, b⟩
    · rw [v4] at a; rw [v5] at b; exact ⟨a, b⟩
  · have m := (moveAbscissa_spec i).2.1.monotone
    rcases le_abs.1 h with h' | h'
    · right
      have a := m h'
      rcases hi with rfl | rfl
      · rwa [v3] at a
      · rwa [v5] at a
    · left
      have a := m (show x ≤ -1 by linarith)
      rcases hi with rfl | rfl
      · rwa [v1] at a
      · rwa [v4] at a

theorem holeArc_eq_zero_iff {x : ℝ} (hx : |x| ≤ 2) :
    holeArc x = 0 ↔ outerHoleArc (moveAbscissa 3 x) = 0 := by
  rw [holeArc, outerHoleArc, Real.sqrt_eq_zero (le_max_left _ _),
    Real.sqrt_eq_zero (le_max_left _ _), max_eq_left_iff, max_eq_left_iff, max_le_iff]
  obtain ⟨l, r⟩ := abs_le.1 hx
  simp only [moveAbscissa, ramp]
  by_cases h1 : x ≤ -(3 / 2)
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith : x + 3 / 2 ≤ 0),
      max_eq_left (by linarith : x + 1 / 2 ≤ 0), max_eq_left (by linarith : x - 1 / 2 ≤ 0),
      max_eq_left (by linarith : x - 3 / 2 ≤ 0)]
    exact ⟨fun _ => ⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith⟩
  rw [not_le] at h1
  rw [max_eq_right (by linarith : 0 ≤ x + 3 / 2)]
  by_cases h2 : x < -(1 / 2)
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith : x + 1 / 2 ≤ 0),
      max_eq_left (by linarith : x - 1 / 2 ≤ 0), max_eq_left (by linarith : x - 3 / 2 ≤ 0)]
    exact ⟨fun h => absurd h (by nlinarith), fun h => absurd h.1 (by nlinarith)⟩
  rw [not_lt] at h2
  rw [max_eq_right (by linarith : 0 ≤ x + 1 / 2)]
  by_cases h3 : x ≤ 1 / 2
  · rw [max_eq_left (by linarith : x - 1 / 2 ≤ 0), max_eq_left (by linarith : x - 3 / 2 ≤ 0)]
    refine ⟨fun _ => ⟨by nlinarith, by nlinarith⟩, fun _ => ?_⟩
    have : |x| ≤ 1 / 2 := abs_le.2 ⟨h2, h3⟩
    nlinarith [abs_nonneg x]
  rw [not_le] at h3
  rw [max_eq_right (by linarith : 0 ≤ x - 1 / 2), abs_of_nonneg (by linarith)]
  by_cases h4 : x < 3 / 2
  · rw [max_eq_left (by linarith : x - 3 / 2 ≤ 0)]
    exact ⟨fun h => absurd h (by nlinarith), fun h => absurd h.2 (by nlinarith)⟩
  · rw [not_lt] at h4
    rw [max_eq_right (by linarith : 0 ≤ x - 3 / 2)]
    exact ⟨fun _ => ⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith⟩

/-- The layers of the two halves degenerate at corresponding abscissae, which then do not depend
on the height. -/
theorem fusion_layer_eq_iff {i : ℕ} (hi : i < 4) {x : ℝ} (hx : |x| ≤ 2) :
    (∀ t ∈ Icc (0 : ℝ) 1, (pantsGraph i x = pantsGraph (i + 1) x ↔
      pieceGraph i ((1 - t) * moveAbscissa i x + t * moveAbscissa (i + 1) x) =
        pieceGraph (i + 1) ((1 - t) * moveAbscissa i x + t * moveAbscissa (i + 1) x))) ∧
      (pantsGraph i x = pantsGraph (i + 1) x → moveAbscissa i x = moveAbscissa (i + 1) x) := by
  obtain ⟨-, v2, -, -, -⟩ := moveAbscissa_values
  have hbound : ∀ j, |moveAbscissa j x| ≤ 4 := fun j => by
    obtain ⟨-, m, l, r⟩ := moveAbscissa_spec j
    exact abs_le.2 ⟨l ▸ m.monotone (abs_le.1 hx).1, r ▸ m.monotone (abs_le.1 hx).2⟩
  interval_cases i
  · -- the bottom layer
    have hdeg : x = 0 ∨ |x| = 2 → moveAbscissa 0 x = moveAbscissa 1 x ∧
        (moveAbscissa 0 x = 0 ∨ |moveAbscissa 0 x| = 4) := by
      obtain ⟨-, -, l0, r0⟩ := moveAbscissa_spec 0
      obtain ⟨-, -, l1, r1⟩ := moveAbscissa_spec 1
      rintro (rfl | h)
      · exact ⟨by rw [v2]; simp [moveAbscissa], Or.inl (by simp [moveAbscissa])⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 h with e | e <;> subst e
        · exact ⟨r0.trans r1.symm, Or.inr (by rw [r0]; norm_num)⟩
        · exact ⟨l0.trans l1.symm, Or.inr (by rw [l0]; norm_num)⟩
    refine ⟨fun t ht => ?_, fun h => (hdeg ((pants_bottom_eq_iff hx).1 h)).1⟩
    have hV : |(1 - t) * moveAbscissa 0 x + t * moveAbscissa 1 x| ≤ 4 := by
      obtain ⟨a, b⟩ := abs_le.1 (hbound 0)
      obtain ⟨c, d⟩ := abs_le.1 (hbound 1)
      exact abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    rw [pants_bottom_eq_iff hx, piece_bottom_eq_iff hV]
    constructor
    · intro h
      obtain ⟨e, e'⟩ := hdeg h
      rw [← e, show (1 - t) * moveAbscissa 0 x + t * moveAbscissa 0 x = moveAbscissa 0 x by ring]
      exact e'
    · intro h
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨h0, h2⟩ := hc
      have hx2 : -2 < x ∧ x < 2 := abs_lt.1 (lt_of_le_of_ne hx h2)
      have mono : ∀ {y z : ℝ}, y < z →
          (1 - t) * moveAbscissa 0 y + t * moveAbscissa 1 y <
            (1 - t) * moveAbscissa 0 z + t * moveAbscissa 1 z := by
        intro y z hyz
        have a := (moveAbscissa_spec 0).2.1 hyz
        have b := (moveAbscissa_spec 1).2.1 hyz
        rcases eq_or_lt_of_le ht.1 with e | e
        · subst e; linarith
        · nlinarith [ht.2]
      have z0 : (1 - t) * moveAbscissa 0 0 + t * moveAbscissa 1 0 = 0 := by
        rw [v2]; simp [moveAbscissa]
      obtain ⟨-, -, l0, r0⟩ := moveAbscissa_spec 0
      obtain ⟨-, -, l1, r1⟩ := moveAbscissa_spec 1
      have zl := mono hx2.1
      have zr := mono hx2.2
      rw [l0, l1] at zl
      rw [r0, r1] at zr
      rcases h with h | h
      · rcases lt_or_gt_of_ne h0 with s | s <;> have := mono s <;> linarith
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 h with e | e <;> linarith
  · -- the layer of the triangle
    refine ⟨fun t ht => ?_, fun h => ?_⟩
    · by_cases h : |x| < 1
      · obtain ⟨p1, p2, p3, -⟩ := pants_inside h
        obtain ⟨a, b⟩ := moveAbscissa_sides.1 h 1 (Or.inl rfl)
        obtain ⟨c, d⟩ := moveAbscissa_sides.1 h 2 (Or.inr rfl)
        have hlow : ∀ {p q l : ℝ}, l < p → l < q → l < (1 - t) * p + t * q := by
          intro p q l hp hq
          rcases eq_or_lt_of_le ht.1 with e | e
          · subst e; linarith
          · nlinarith [ht.2, mul_pos e (sub_pos.2 hq),
              mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hp).le]
        have hup := hlow (neg_lt_neg b) (neg_lt_neg d)
        obtain ⟨q1, q2, q3, -⟩ := piece_inside
          (X := (1 - t) * moveAbscissa 1 x + t * moveAbscissa 2 x) (hlow a c) (by linarith)
        exact iff_of_false (by rw [p1, p2]; exact p3.ne) (by rw [q1, q2]; exact q3.ne)
      · rw [not_lt] at h
        obtain ⟨p1, p2⟩ := pants_outside h
        rw [← moveAbscissa_eq_of_one_le h, show (1 - t) * moveAbscissa 1 x + t * moveAbscissa 1 x =
          moveAbscissa 1 x by ring]
        obtain ⟨q1, q2⟩ := piece_outside (moveAbscissa_sides.2 h 1 (Or.inl rfl))
        exact iff_of_true (by rw [p1, p2]) (by rw [q1, q2])
    · by_contra hne
      have hlt : |x| < 1 := by
        by_contra hc
        exact hne (moveAbscissa_eq_of_one_le (not_lt.1 hc))
      obtain ⟨p1, p2, p3, -⟩ := pants_inside hlt
      rw [p1, p2] at h
      exact p3.ne h
  · -- the layer under the edge
    have e : moveAbscissa 3 x = moveAbscissa 2 x := rfl
    refine ⟨fun t _ => ?_, fun _ => e.symm⟩
    rw [e, show (1 - t) * moveAbscissa 2 x + t * moveAbscissa 2 x = moveAbscissa 2 x by ring]
    by_cases h : |x| < 1
    · obtain ⟨p1, p2, -, p4⟩ := pants_inside h
      obtain ⟨a, b⟩ := moveAbscissa_sides.1 h 2 (Or.inr rfl)
      obtain ⟨q1, q2, -, q4⟩ := piece_inside a b
      exact iff_of_false (by rw [p2]; exact p4.ne) (by rw [q2]; exact q4.ne)
    · obtain ⟨p1, p2⟩ := pants_outside (not_lt.1 h)
      obtain ⟨q1, q2⟩ := piece_outside (moveAbscissa_sides.2 (not_lt.1 h) 2 (Or.inr rfl))
      exact iff_of_true p2 q2
  · -- the layer of the holes
    have e : moveAbscissa 4 x = moveAbscissa 3 x := rfl
    refine ⟨fun t _ => ?_, fun _ => e.symm⟩
    rw [e, show (1 - t) * moveAbscissa 3 x + t * moveAbscissa 3 x = moveAbscissa 3 x by ring]
    show -holeArc x = 0 ↔ -outerHoleArc (moveAbscissa 3 x) = 0
    rw [neg_eq_zero, neg_eq_zero, holeArc_eq_zero_iff hx]

end BordismPresentation.GenusZero
