/-
The arcs and discs of a strip in coordinates.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripLoops
import Mathlib.Tactic.FinCases

/-!
# The pieces of a strip in coordinates

Every arc of a strip is an interval on an axis or on a level and every disc a rectangle, so what
meets what is read off inequalities: the lower arcs other than the one in the disc before the
crossing avoid its boundary or lie on one side, the discs of the short upper arcs form a chain and
their boundaries meet no upper arc.

## Main results

* `FloerAnalysis.BDC.StripModel.lowerArc_gapDisc`: the lower arcs and the disc of the gap.
* `FloerAnalysis.BDC.StripModel.upperArc_upperDisc`: the short upper arcs and their discs.
* `FloerAnalysis.BDC.StripModel.upperDisc_subset_inside`: the chain of discs.
* `FloerAnalysis.BDC.StripModel.notMem_upperSet_of_mem_upperRim`: the boundaries of the discs
  miss the upper arcs.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis.BDC.StripModel

variable {e : ℤˣ} {n : ℕ} {z : ℂ}

/-- A segment on a line. -/
theorem segment_line (p d : ℂ) {a b : ℝ} (hab : a ≤ b) :
    segment ℝ (p + a • d) (p + b • d) = (fun t : ℝ => p + t • d) '' Icc a b := by
  rw [← segment_eq_Icc hab]
  have h : (fun t : ℝ => p + t • d) = AffineMap.lineMap p (p + d) := funext fun t => by
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  rw [h, image_segment]
  simp [AffineMap.lineMap_apply_module', add_comm]

theorem mem_segment_re {a b : ℝ} (hab : a ≤ b) :
    z ∈ segment ℝ (⟨a, 0⟩ : ℂ) ⟨b, 0⟩ ↔ z.im = 0 ∧ z.re ∈ Icc a b := by
  have h := segment_line 0 1 hab
  rw [show (0 : ℂ) + a • (1 : ℂ) = ⟨a, 0⟩ from Complex.ext (by simp) (by simp),
    show (0 : ℂ) + b • (1 : ℂ) = ⟨b, 0⟩ from Complex.ext (by simp) (by simp)] at h
  rw [h]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · rintro ⟨h0, ht⟩
    exact ⟨z.re, ht, Complex.ext (by simp) (by simp [h0])⟩

theorem mem_segment_im {a b : ℝ} (hab : a ≤ b) :
    z ∈ segment ℝ (⟨0, a⟩ : ℂ) ⟨0, b⟩ ↔ z.re = 0 ∧ z.im ∈ Icc a b := by
  have h := segment_line 0 Complex.I hab
  rw [show (0 : ℂ) + a • Complex.I = ⟨0, a⟩ from Complex.ext (by simp) (by simp),
    show (0 : ℂ) + b • Complex.I = ⟨0, b⟩ from Complex.ext (by simp) (by simp)] at h
  rw [h]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · rintro ⟨h0, ht⟩
    exact ⟨z.im, ht, Complex.ext (by simp [h0]) (by simp)⟩

theorem mem_segment_level (e : ℤˣ) (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    z ∈ segment ℝ (point e a r) (point e b r) ↔ along e z = r ∧ across e z ∈ Icc a b := by
  have hp : ∀ t : ℝ, point e 0 r + t • point e 1 0 = point e t r := fun t => by
    apply Complex.ext <;> simp [point] <;> ring
  have h := segment_line (point e 0 r) (point e 1 0) hab
  simp only [hp] at h
  rw [h]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · rintro ⟨h0, ht⟩
    exact ⟨across e z, ht, by rw [← h0]; exact point_across_along e z⟩

theorem mem_lowerArc_cross :
    z ∈ lowerArc e (.cross : LowerRole n) ↔ z.re = 0 ∧ z.im ∈ Icc (-1) (1 / 2) :=
  mem_segment_im (by norm_num)

theorem mem_lowerArc_gap :
    z ∈ lowerArc e (.gap : LowerRole n) ↔ z.im = 0 ∧ z.re ∈ Icc (-1) (-(1 / 2)) :=
  mem_segment_re (by norm_num)

theorem mem_lowerArc_leg {i : Fin 4} :
    z ∈ lowerArc e (.leg i : LowerRole n) ↔ ![z.im = 0 ∧ z.re ∈ Icc 2 8,
      z.re = 0 ∧ z.im ∈ Icc 2 8, z.im = 0 ∧ z.re ∈ Icc (-8) (-2),
      z.re = 0 ∧ z.im ∈ Icc (-8) (-2)] i := by
  match i with
  | 0 =>
    rw [lowerArc, show lowerEnd e (.leg 0 : LowerRole n) false = ⟨2, 0⟩ from
      Complex.ext (by simp [lowerEnd]) (by simp [lowerEnd]),
      show lowerEnd e (.leg 0 : LowerRole n) true = ⟨8, 0⟩ from
      Complex.ext (by simp [lowerEnd]) (by simp [lowerEnd])]
    exact mem_segment_re (by norm_num)
  | 1 =>
    rw [lowerArc, show lowerEnd e (.leg 1 : LowerRole n) false = ⟨0, 2⟩ from
      Complex.ext (by simp [lowerEnd]) (by simp [lowerEnd]),
      show lowerEnd e (.leg 1 : LowerRole n) true = ⟨0, 8⟩ from
      Complex.ext (by simp [lowerEnd]) (by simp [lowerEnd])]
    exact mem_segment_im (by norm_num)
  | 2 =>
    rw [lowerArc, show lowerEnd e (.leg 2 : LowerRole n) false = ⟨-2, 0⟩ from
      Complex.ext (by simp [lowerEnd]) (by simp [lowerEnd]),
      show lowerEnd e (.leg 2 : LowerRole n) true = ⟨-8, 0⟩ from
      Complex.ext (by simp [lowerEnd]) (by simp [lowerEnd]), segment_symm]
    exact mem_segment_re (by norm_num)
  | 3 =>
    rw [lowerArc, show lowerEnd e (.leg 3 : LowerRole n) false = ⟨0, -2⟩ from
      Complex.ext (by simp [lowerEnd, pow_succ]) (by simp [lowerEnd, pow_succ]),
      show lowerEnd e (.leg 3 : LowerRole n) true = ⟨0, -8⟩ from
      Complex.ext (by simp [lowerEnd, pow_succ]) (by simp [lowerEnd, pow_succ]), segment_symm]
    exact mem_segment_im (by norm_num)

theorem mem_lowerArc_hit {j : Fin n} {side : Bool} :
    z ∈ lowerArc e (.hit j side) ↔
      along e z = level j ∧ sideSign side * across e z ∈ Icc 4 8 := by
  cases side
  · rw [lowerArc, lowerEnd, lowerEnd, segment_symm, mem_segment_level e _ (by norm_num [sideSign])]
    simp only [sideSign, cond_false, cond_true, neg_mul, one_mul, mem_Icc]
    constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩
  · rw [lowerArc, lowerEnd, lowerEnd, mem_segment_level e _ (by norm_num [sideSign])]
    simp [sideSign]

theorem mem_upperArc_west :
    z ∈ upperArc e (.west : UpperRole n) ↔ z.im = 0 ∧ z.re ∈ Icc (-2) (-1) := by
  rw [upperArc, segment_symm]
  exact mem_segment_re (by norm_num)

theorem mem_upperArc_east :
    z ∈ upperArc e (.east : UpperRole n) ↔ z.im = 0 ∧ z.re ∈ Icc (-(1 / 2)) 2 :=
  mem_segment_re (by norm_num)

theorem mem_upperArc_south :
    z ∈ upperArc e (.south : UpperRole n) ↔ z.re = 0 ∧ z.im ∈ Icc (-2) (-1) := by
  rw [upperArc, segment_symm]
  exact mem_segment_im (by norm_num)

theorem mem_upperArc_north :
    z ∈ upperArc e (.north : UpperRole n) ↔ z.re = 0 ∧ z.im ∈ Icc (1 / 2) 2 :=
  mem_segment_im (by norm_num)

theorem mem_upperArc_mid {j : Fin n} :
    z ∈ upperArc e (.mid j) ↔ along e z = level j ∧ across e z ∈ Icc (-4) 4 :=
  mem_segment_level e _ (by norm_num)

theorem mem_stem_leg {i : Fin 4} :
    z ∈ stem e (.leg i : OuterRole n) ↔ ![z.im = 0 ∧ z.re ∈ Icc 8 10,
      z.re = 0 ∧ z.im ∈ Icc 8 10, z.im = 0 ∧ z.re ∈ Icc (-10) (-8),
      z.re = 0 ∧ z.im ∈ Icc (-10) (-8)] i := by
  match i with
  | 0 =>
    rw [stem, show stemEnd e (.leg 0 : OuterRole n) false = ⟨8, 0⟩ from
      Complex.ext (by simp [stemEnd]) (by simp [stemEnd]),
      show stemEnd e (.leg 0 : OuterRole n) true = ⟨10, 0⟩ from
      Complex.ext (by simp [stemEnd]) (by simp [stemEnd])]
    exact mem_segment_re (by norm_num)
  | 1 =>
    rw [stem, show stemEnd e (.leg 1 : OuterRole n) false = ⟨0, 8⟩ from
      Complex.ext (by simp [stemEnd]) (by simp [stemEnd]),
      show stemEnd e (.leg 1 : OuterRole n) true = ⟨0, 10⟩ from
      Complex.ext (by simp [stemEnd]) (by simp [stemEnd])]
    exact mem_segment_im (by norm_num)
  | 2 =>
    rw [stem, show stemEnd e (.leg 2 : OuterRole n) false = ⟨-8, 0⟩ from
      Complex.ext (by simp [stemEnd]) (by simp [stemEnd]),
      show stemEnd e (.leg 2 : OuterRole n) true = ⟨-10, 0⟩ from
      Complex.ext (by simp [stemEnd]) (by simp [stemEnd]), segment_symm]
    exact mem_segment_re (by norm_num)
  | 3 =>
    rw [stem, show stemEnd e (.leg 3 : OuterRole n) false = ⟨0, -8⟩ from
      Complex.ext (by simp [stemEnd, pow_succ]) (by simp [stemEnd, pow_succ]),
      show stemEnd e (.leg 3 : OuterRole n) true = ⟨0, -10⟩ from
      Complex.ext (by simp [stemEnd, pow_succ]) (by simp [stemEnd, pow_succ]), segment_symm]
    exact mem_segment_im (by norm_num)

theorem mem_stem_hit {j : Fin n} {side : Bool} :
    z ∈ stem e (.hit j side) ↔ along e z = level j ∧ sideSign side * across e z ∈ Icc 8 10 := by
  cases side
  · rw [stem, stemEnd, stemEnd, segment_symm, mem_segment_level e _ (by norm_num [sideSign])]
    simp only [sideSign, cond_false, cond_true, neg_mul, one_mul, mem_Icc]
    constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩
  · rw [stem, stemEnd, stemEnd, mem_segment_level e _ (by norm_num [sideSign])]
    simp [sideSign]

theorem mem_rectangle {q : ℝ × ℝ × ℝ × ℝ} :
    z ∈ rectangle q ↔ z.re ∈ Icc q.1 q.2.1 ∧ z.im ∈ Icc q.2.2.1 q.2.2.2 :=
  Iff.rfl

theorem mem_openRectangle {q : ℝ × ℝ × ℝ × ℝ} :
    z ∈ openRectangle q ↔ z.re ∈ Ioo q.1 q.2.1 ∧ z.im ∈ Ioo q.2.2.1 q.2.2.2 :=
  Iff.rfl

/-- The boundary of a rectangle. -/
theorem mem_rectangle_diff {q : ℝ × ℝ × ℝ × ℝ} :
    z ∈ rectangle q \ openRectangle q ↔
      (z.re ∈ Icc q.1 q.2.1 ∧ z.im ∈ Icc q.2.2.1 q.2.2.2) ∧
        (z.re = q.1 ∨ z.re = q.2.1 ∨ z.im = q.2.2.1 ∨ z.im = q.2.2.2) := by
  rw [mem_sdiff, mem_rectangle, mem_openRectangle]
  simp only [mem_Icc, mem_Ioo]
  refine and_congr_right fun h => ⟨fun hn => ?_, fun hs hn => ?_⟩
  · by_contra hc
    simp only [not_or] at hc
    exact hn ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm hc.1), lt_of_le_of_ne h.1.2 hc.2.1⟩,
      lt_of_le_of_ne h.2.1 (Ne.symm hc.2.2.1), lt_of_le_of_ne h.2.2 hc.2.2.2⟩
  · rcases hs with h | h | h | h <;> linarith [hn.1.1, hn.1.2, hn.2.1, hn.2.2]

theorem openRectangle_subset_rectangle {q : ℝ × ℝ × ℝ × ℝ} :
    openRectangle q ⊆ rectangle q :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

theorem bendMap_re_mem_Icc :
    (bendMap z).re ∈ Icc (-1) 1 ↔ z.re ∈ Icc (bendLeft z.im) (bendRight z.im) := by
  have h : 0 < bendRight z.im - bendLeft z.im := sub_pos.2 (bendLeft_lt_bendRight _)
  show (2 * z.re - bendLeft z.im - bendRight z.im) / (bendRight z.im - bendLeft z.im) ∈ Icc (-1) 1 ↔ _
  rw [mem_Icc, le_div_iff₀ h, div_le_iff₀ h, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem bendMap_re_mem_Ioo :
    (bendMap z).re ∈ Ioo (-1) 1 ↔ z.re ∈ Ioo (bendLeft z.im) (bendRight z.im) := by
  have h : 0 < bendRight z.im - bendLeft z.im := sub_pos.2 (bendLeft_lt_bendRight _)
  show (2 * z.re - bendLeft z.im - bendRight z.im) / (bendRight z.im - bendLeft z.im) ∈ Ioo (-1) 1 ↔ _
  rw [mem_Ioo, lt_div_iff₀ h, div_lt_iff₀ h, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem bendMap_im (z : ℂ) : (bendMap z).im = z.im := rfl

theorem stripMap_re (z : ℂ) : (stripMap e z).re = across e z := rfl

theorem stripMap_im (z : ℂ) : (stripMap e z).im = along e z := rfl

theorem bend_le {y : ℝ} : -(19 / 20) ≤ bendLeft y ∧ bendRight y ≤ 23 / 10 := by
  have h := ramp_mem_Icc ((y - 2 / 5) * 50)
  have h' := ramp_mem_Icc ((y - 11 / 25) * 25)
  simp only [bendLeft, bendRight]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

theorem bend_of_le {y : ℝ} (hy : y ≤ 2 / 5) :
    bendLeft y = -(3 / 4) ∧ bendRight y = 23 / 10 := by
  simp only [bendLeft, bendRight, ramp]
  rw [max_eq_left (min_le_of_right_le (by linarith)),
    max_eq_left (min_le_of_right_le (by linarith))]
  constructor <;> ring

theorem bend_of_mem_Icc {y : ℝ} (h1 : 21 / 50 ≤ y) (h2 : y ≤ 11 / 25) :
    bendLeft y = 1 / 20 ∧ bendRight y = 3 / 20 := by
  simp only [bendLeft, bendRight, ramp]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one,
    max_eq_left (min_le_of_right_le (by linarith))]
  constructor <;> ring

theorem bend_of_mid {y : ℝ} (h1 : 2 / 5 ≤ y) (h2 : y ≤ 21 / 50) :
    bendLeft y = -(3 / 4) + 40 * (y - 2 / 5) ∧
      bendRight y = 23 / 10 - 43 / 20 * ((y - 2 / 5) * 50) := by
  simp only [bendLeft, bendRight, ramp]
  rw [min_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_left (min_le_of_right_le (by linarith))]
  constructor <;> ring

theorem bend_of_down {y : ℝ} (h1 : 11 / 25 ≤ y) (h2 : y ≤ 12 / 25) :
    bendLeft y = 1 / 20 - 5 * (y - 11 / 25) ∧ bendRight y = 3 / 20 := by
  simp only [bendLeft, bendRight, ramp]
  rw [min_eq_left (show (1 : ℝ) ≤ (y - 2 / 5) * 50 by linarith), max_eq_right zero_le_one,
    min_eq_right (by linarith), max_eq_right (by linarith)]
  constructor <;> ring

theorem bend_of_ge {y : ℝ} (hy : 12 / 25 ≤ y) :
    bendLeft y = -(3 / 20) ∧ bendRight y = 3 / 20 := by
  simp only [bendLeft, bendRight, ramp]
  rw [min_eq_left (show (1 : ℝ) ≤ (y - 2 / 5) * 50 by linarith), max_eq_right zero_le_one,
    min_eq_left (show (1 : ℝ) ≤ (y - 11 / 25) * 25 by linarith), max_eq_right zero_le_one]
  constructor <;> ring

theorem mem_upperDisc_west :
    z ∈ upperDisc e (.west : UpperRole n) ↔
      z.re ∈ Icc (-(12 / 5)) (12 / 5) ∧ z.im ∈ Icc (-(12 / 5)) (12 / 5) :=
  Iff.rfl

theorem mem_upperDisc_east :
    z ∈ upperDisc e (.east : UpperRole n) ↔
      z.re ∈ Icc (-(7 / 10)) (11 / 5) ∧ z.im ∈ Icc (-(2 / 5)) (7 / 20) :=
  Iff.rfl

theorem mem_upperDisc_north :
    z ∈ upperDisc e (.north : UpperRole n) ↔
      z.re ∈ Icc (bendLeft z.im) (bendRight z.im) ∧ z.im ∈ Icc (-(9 / 20)) (11 / 5) := by
  rw [upperDisc, mem_preimage, mem_rectangle]
  simp only [discMap, discSides, bendMap_im, bendMap_re_mem_Icc]

theorem mem_upperDisc_mid {j : Fin n} :
    z ∈ upperDisc e (.mid j) ↔ across e z ∈ Icc (-boxWidth n j) (boxWidth n j) ∧
      along e z ∈ Icc (-(20 + (j : ℝ))) (level j + 2) :=
  Iff.rfl

theorem upperDisc_south : upperDisc e (.south : UpperRole n) = ∅ := by
  ext z
  simp only [upperDisc, mem_preimage, mem_rectangle, discSides, mem_Icc, mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨h1, h2⟩, -⟩
  linarith

theorem mem_upperInside_west :
    z ∈ upperInside e (.west : UpperRole n) ↔
      z.re ∈ Ioo (-(12 / 5)) (12 / 5) ∧ z.im ∈ Ioo (-(12 / 5)) (12 / 5) :=
  Iff.rfl

theorem mem_upperInside_east :
    z ∈ upperInside e (.east : UpperRole n) ↔
      z.re ∈ Ioo (-(7 / 10)) (11 / 5) ∧ z.im ∈ Ioo (-(2 / 5)) (7 / 20) :=
  Iff.rfl

theorem mem_upperInside_north :
    z ∈ upperInside e (.north : UpperRole n) ↔
      z.re ∈ Ioo (bendLeft z.im) (bendRight z.im) ∧ z.im ∈ Ioo (-(9 / 20)) (11 / 5) := by
  rw [upperInside, mem_preimage, mem_openRectangle]
  simp only [discMap, discSides, bendMap_im, bendMap_re_mem_Ioo]

theorem mem_upperInside_mid {j : Fin n} :
    z ∈ upperInside e (.mid j) ↔ across e z ∈ Ioo (-boxWidth n j) (boxWidth n j) ∧
      along e z ∈ Ioo (-(20 + (j : ℝ))) (level j + 2) :=
  Iff.rfl

theorem mem_gapDisc :
    z ∈ gapDisc ↔ z.re ∈ Icc (-(6 / 5)) (83 / 10) ∧ z.im ∈ Icc (-(6 / 5)) (7 / 10) :=
  Iff.rfl

theorem mem_gapRim :
    z ∈ gapRim ↔ (z.re ∈ Icc (-(6 / 5)) (83 / 10) ∧ z.im ∈ Icc (-(6 / 5)) (7 / 10)) ∧
      (z.re = -(6 / 5) ∨ z.re = 83 / 10 ∨ z.im = -(6 / 5) ∨ z.im = 7 / 10) :=
  mem_rectangle_diff

theorem mem_upperSet :
    z ∈ upperSet e n ↔ (∃ r : UpperRole n, z ∈ upperArc e r) ∨
      ∃ r : OuterRole n, z ∈ stem e r := by
  simp [upperSet]

theorem le_level (j : ℕ) : 40 ≤ level j :=
  le_add_of_nonneg_right (by positivity)

theorem level_add_le {i j : ℕ} (h : i < j) : level i + 10 ≤ level j := by
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  simp only [level]
  linarith

theorem boxWidth_lt {i j : ℕ} (h : i < j) : boxWidth n i < boxWidth n j := by
  simp only [boxWidth]
  gcongr

/-- The coordinates of the strip in terms of the real and the imaginary part. -/
theorem across_along_cases (e : ℤˣ) (z : ℂ) :
    (across e z = z.re + z.im ∧ along e z = -z.re + z.im) ∨
      (across e z = z.re - z.im ∧ along e z = -z.re - z.im) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · left
    simp [across, along]
  · right
    simp [across, along, sub_eq_add_neg]

/-- A point a little inside the strip has the strip as a neighbourhood. -/
theorem strip_mem_nhds (h1 : |across e z| < 10) (h2 : -(30 + (n : ℝ)) < along e z) :
    strip e n ∈ nhds z := by
  have hc : Continuous (across e) ∧ Continuous (along e) :=
    ⟨Complex.continuous_re.add (continuous_const.mul Complex.continuous_im),
      Complex.continuous_re.neg.add (continuous_const.mul Complex.continuous_im)⟩
  filter_upwards [(hc.1.abs.isOpen_preimage _ isOpen_Iio).mem_nhds h1,
    (hc.2.isOpen_preimage _ isOpen_Ioi).mem_nhds h2] with w hw hw'
  exact ⟨le_of_lt hw, le_of_lt hw'⟩

theorem mem_strip_of_small (h1 : |z.re| + |z.im| ≤ 10) : z ∈ strip e n := by
  have := (n.cast_nonneg : (0 : ℝ) ≤ n)
  obtain ⟨ha, hb⟩ := abs_le.1 (le_refl |z.re|)
  obtain ⟨hc, hd⟩ := abs_le.1 (le_refl |z.im|)
  show |across e z| ≤ 10 ∧ _
  rcases across_along_cases e z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

theorem lowerArc_subset_strip (r : LowerRole n) : lowerArc e r ⊆ strip e n := by
  intro z hz
  cases r with
  | cross =>
    obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
    exact mem_strip_of_small (by
      rw [h0, abs_zero]; have : |z.im| ≤ 1 := abs_le.2 ⟨h1, by linarith⟩; linarith)
  | gap =>
    obtain ⟨h0, h1, h2⟩ := mem_lowerArc_gap.1 hz
    exact mem_strip_of_small (by
      rw [h0, abs_zero]; have : |z.re| ≤ 1 := abs_le.2 ⟨h1, by linarith⟩; linarith)
  | leg i =>
    have h := mem_lowerArc_leg.1 hz
    fin_cases i <;> obtain ⟨h0, h1, h2⟩ := h <;> refine mem_strip_of_small ?_ <;>
      rw [h0, abs_zero] <;> norm_num <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  | hit j side =>
    obtain ⟨h0, h1, h2⟩ := mem_lowerArc_hit.1 hz
    refine ⟨abs_le.2 ?_, by rw [h0]; linarith [le_level j, (n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
    cases side <;> simp only [sideSign, cond_false, cond_true, neg_mul, one_mul] at h1 h2 <;>
      constructor <;> linarith

theorem gapDisc_subset_strip : gapDisc ⊆ strip e n := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_gapDisc.1 hz
  refine mem_strip_of_small ?_
  have : |z.re| ≤ 83 / 10 := abs_le.2 ⟨by linarith, h2⟩
  have : |z.im| ≤ 6 / 5 := abs_le.2 ⟨h3, by linarith⟩
  linarith

theorem upperDisc_subset_strip (r : UpperRole n) : upperDisc e r ⊆ strip e n := by
  intro z hz
  cases r with
  | west =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_west.1 hz
    have : |z.re| ≤ 12 / 5 := abs_le.2 ⟨h1, h2⟩
    have : |z.im| ≤ 12 / 5 := abs_le.2 ⟨h3, h4⟩
    exact mem_strip_of_small (by linarith)
  | east =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_east.1 hz
    have : |z.re| ≤ 11 / 5 := abs_le.2 ⟨by linarith, h2⟩
    have : |z.im| ≤ 2 / 5 := abs_le.2 ⟨h3, by linarith⟩
    exact mem_strip_of_small (by linarith)
  | south => exact absurd hz (by simp [upperDisc_south])
  | north =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_north.1 hz
    have hb := bend_le (y := z.im)
    have : |z.re| ≤ 23 / 10 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have : |z.im| ≤ 11 / 5 := abs_le.2 ⟨by linarith, h4⟩
    exact mem_strip_of_small (by linarith)
  | mid j =>
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := mem_upperDisc_mid.1 hz
    have hw := boxWidth_mem_Ico j.2
    have hj : (j : ℝ) ≤ n := by exact_mod_cast j.2.le
    exact ⟨abs_le.2 ⟨by linarith [hw.2], by linarith [hw.2]⟩, by linarith⟩

/-- Each lower arc of a strip avoids the disc of the gap or lies inside it. -/
theorem lowerArc_gapDisc (r : LowerRole n) :
    Disjoint (lowerArc e r) gapDisc ∨ lowerArc e r ⊆ openRectangle gapSides := by
  cases r with
  | cross =>
    refine Or.inr fun z hz => ?_
    obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
    exact ⟨⟨by rw [h0]; norm_num [gapSides], by rw [h0]; norm_num [gapSides]⟩,
      by simp only [gapSides]; linarith, by simp only [gapSides]; linarith⟩
  | gap =>
    refine Or.inr fun z hz => ?_
    obtain ⟨h0, h1, h2⟩ := mem_lowerArc_gap.1 hz
    exact ⟨⟨by simp only [gapSides]; linarith, by simp only [gapSides]; linarith⟩,
      by rw [h0]; norm_num [gapSides], by rw [h0]; norm_num [gapSides]⟩
  | leg i =>
    fin_cases i
    · refine Or.inr fun z hz => ?_
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_leg.1 hz
      exact ⟨⟨by simp only [gapSides]; linarith, by simp only [gapSides]; linarith⟩,
        by rw [h0]; norm_num [gapSides], by rw [h0]; norm_num [gapSides]⟩
    all_goals
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_leg.1 hz
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_gapDisc.1 hz'
      linarith
  | hit j side =>
    refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
    obtain ⟨h0, -⟩ := mem_lowerArc_hit.1 hz
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_gapDisc.1 hz'
    have := le_level (j : ℕ)
    rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith

theorem disjoint_lowerArc_gapRim (r : LowerRole n) : Disjoint (lowerArc e r) gapRim := by
  rcases lowerArc_gapDisc (e := e) r with h | h
  · exact h.mono_right sdiff_subset
  · exact disjoint_left.2 fun z hz hz' => hz'.2 (h hz)

theorem disjoint_leg_three_gapDisc :
    Disjoint (lowerArc e (.leg 3 : LowerRole n)) gapDisc := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨h0, h1, h2⟩ := mem_lowerArc_leg.1 hz
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_gapDisc.1 hz'
  linarith

/-- No stem meets the disc of a short upper arc. -/
theorem disjoint_stem_upperDisc (r : OuterRole n) (r' : UpperRole n) :
    Disjoint (stem e r) (upperDisc e r') := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have hac := across_along_cases e z
  cases r with
  | leg i =>
    have h := mem_stem_leg.1 hz
    cases r' with
    | west =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_west.1 hz'
      fin_cases i <;> obtain ⟨h0, h1, h2⟩ := h <;> linarith
    | east =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_east.1 hz'
      fin_cases i <;> obtain ⟨h0, h1, h2⟩ := h <;> linarith
    | south => simp [upperDisc_south] at hz'
    | north =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_north.1 hz'
      have hb := bend_le (y := z.im)
      fin_cases i <;> obtain ⟨h0, h1, h2⟩ := h <;> linarith [hb.1, hb.2]
    | mid j =>
      obtain ⟨⟨g1, g2⟩, -⟩ := mem_upperDisc_mid.1 hz'
      have hw := boxWidth_mem_Ico j.2
      fin_cases i <;> obtain ⟨h0, h1, h2⟩ := h <;>
        rcases hac with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at g1 g2 <;> linarith [hw.2]
  | hit j side =>
    obtain ⟨h0, h1, h2⟩ := mem_stem_hit.1 hz
    have hj := le_level (j : ℕ)
    cases r' with
    | west =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_west.1 hz'
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | east =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_east.1 hz'
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | south => simp [upperDisc_south] at hz'
    | north =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_north.1 hz'
      have hb := bend_le (y := z.im)
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith [hb.1, hb.2]
    | mid k =>
      obtain ⟨⟨g1, g2⟩, -⟩ := mem_upperDisc_mid.1 hz'
      have hw := boxWidth_mem_Ico k.2
      cases side <;> simp only [sideSign, cond_false, cond_true, neg_mul, one_mul] at h1 h2 <;>
        linarith [hw.2]

/-- The place of a short upper arc in the chain of discs. -/
def rank : UpperRole n → ℕ
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 0
  | .mid j => 3 + j

theorem rank_injective {r r' : UpperRole n} (hr : r ≠ .south) (hr' : r' ≠ .south)
    (h : rank r = rank r') : r = r' := by
  cases r <;> cases r' <;> simp_all [rank, Fin.ext_iff] <;> omega

/-- A disc lies inside each later one. -/
theorem upperDisc_subset_inside {r r' : UpperRole n} (hr : r ≠ .south) (hr' : r' ≠ .south)
    (h : rank r < rank r') : upperDisc e r ⊆ upperInside e r' := by
  have hEN : upperDisc e (.east : UpperRole n) ⊆ upperInside e (.north : UpperRole n) := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_east.1 hz
    obtain ⟨e1, e2⟩ := bend_of_le (y := z.im) (by linarith)
    exact mem_upperInside_north.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hNW : upperDisc e (.north : UpperRole n) ⊆ upperInside e (.west : UpperRole n) := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_north.1 hz
    have hb := bend_le (y := z.im)
    exact mem_upperInside_west.2
      ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, by linarith, by linarith⟩
  have hWM : ∀ j : Fin n, upperDisc e (.west : UpperRole n) ⊆ upperInside e (.mid j) := by
    intro j z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_west.1 hz
    have hw := (boxWidth_mem_Ico j.2).1
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have := le_level (j : ℕ)
    refine mem_upperInside_mid.2 ?_
    rcases across_along_cases e z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hMM : ∀ i j : Fin n, i < j → upperDisc e (.mid i) ⊆ upperInside e (.mid j) := by
    intro i j hij z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_upperDisc_mid.1 hz
    have hw : boxWidth n i < boxWidth n j := boxWidth_lt hij
    have hl := level_add_le (show (i : ℕ) < j from hij)
    have hc : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 hij
    exact mem_upperInside_mid.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hin : ∀ r : UpperRole n, upperInside e r ⊆ upperDisc e r := fun r =>
    preimage_mono openRectangle_subset_rectangle
  cases r with
  | south => exact absurd rfl hr
  | east =>
    cases r' with
    | south => exact absurd rfl hr'
    | east => exact absurd h (lt_irrefl _)
    | north => exact hEN
    | west => exact (hEN.trans (hin _)).trans hNW
    | mid j => exact ((hEN.trans (hin _)).trans (hNW.trans (hin _))).trans (hWM j)
  | north =>
    cases r' with
    | south => exact absurd rfl hr'
    | east => simp [rank] at h
    | north => exact absurd h (lt_irrefl _)
    | west => exact hNW
    | mid j => exact (hNW.trans (hin _)).trans (hWM j)
  | west =>
    cases r' with
    | south => exact absurd rfl hr'
    | east => simp [rank] at h
    | north => simp [rank] at h
    | west => exact absurd h (lt_irrefl _)
    | mid j => exact hWM j
  | mid i =>
    cases r' with
    | south => exact absurd rfl hr'
    | mid j => exact hMM i j (by simpa [rank] using h)
    | _ => simp only [rank] at h; omega

/-- A short upper arc avoids each disc or lies inside it. -/
theorem upperArc_upperDisc (r r' : UpperRole n) :
    Disjoint (upperArc e r) (upperDisc e r') ∨ upperArc e r ⊆ upperInside e r' := by
  cases r' with
  | south => exact Or.inl (by simp [upperDisc_south])
  | west =>
    cases r with
    | mid j =>
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨h0, -⟩ := mem_upperArc_mid.1 hz
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_west.1 hz'
      have := le_level (j : ℕ)
      rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | _ =>
      refine Or.inr fun z hz => ?_
      rw [mem_upperInside_west]
      simp only [mem_upperArc_west, mem_upperArc_east, mem_upperArc_south, mem_upperArc_north,
        mem_Icc] at hz
      obtain ⟨h0, h1, h2⟩ := hz
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | east =>
    cases r with
    | east =>
      refine Or.inr fun z hz => ?_
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_east.1 hz
      exact mem_upperInside_east.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | mid j =>
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨h0, -⟩ := mem_upperArc_mid.1 hz
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_east.1 hz'
      have := le_level (j : ℕ)
      rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | _ =>
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_east.1 hz'
      simp only [mem_upperArc_west, mem_upperArc_south, mem_upperArc_north, mem_Icc] at hz
      obtain ⟨h0, h1, h2⟩ := hz
      linarith
  | north =>
    cases r with
    | east =>
      refine Or.inr fun z hz => ?_
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_east.1 hz
      obtain ⟨e1, e2⟩ := bend_of_le (y := z.im) (by linarith)
      exact mem_upperInside_north.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | north =>
      refine Or.inr fun z hz => ?_
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_north.1 hz
      obtain ⟨e1, e2⟩ := bend_of_ge (y := z.im) (by linarith)
      exact mem_upperInside_north.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | mid j =>
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨h0, -⟩ := mem_upperArc_mid.1 hz
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_north.1 hz'
      have := le_level (j : ℕ)
      have hb := bend_le (y := z.im)
      rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;>
        linarith [hb.1, hb.2]
    | west =>
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_west.1 hz
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_north.1 hz'
      linarith [(bend_le (y := z.im)).1]
    | south =>
      refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_south.1 hz
      obtain ⟨-, g3, g4⟩ := mem_upperDisc_north.1 hz'
      linarith
  | mid j =>
    cases r with
    | mid k =>
      rcases le_or_gt (k : ℕ) j with hkj | hkj
      · refine Or.inr fun z hz => ?_
        obtain ⟨h0, h1, h2⟩ := mem_upperArc_mid.1 hz
        have hw := (boxWidth_mem_Ico j.2).1
        have hl : level k ≤ level j := by
          have : ((k : ℕ) : ℝ) ≤ (j : ℕ) := Nat.cast_le.2 hkj
          simp only [level]
          linarith
        have := le_level (k : ℕ)
        have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        exact mem_upperInside_mid.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · refine Or.inl (disjoint_left.2 fun z hz hz' => ?_)
        obtain ⟨h0, -⟩ := mem_upperArc_mid.1 hz
        obtain ⟨-, -, g4⟩ := mem_upperDisc_mid.1 hz'
        linarith [level_add_le hkj]
    | _ =>
      refine Or.inr fun z hz => ?_
      simp only [mem_upperArc_west, mem_upperArc_east, mem_upperArc_south, mem_upperArc_north,
        mem_Icc] at hz
      obtain ⟨h0, h1, h2⟩ := hz
      have hw := (boxWidth_mem_Ico j.2).1
      have := le_level (j : ℕ)
      have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      refine mem_upperInside_mid.2 ?_
      rcases across_along_cases e z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem upperArc_subset_inside {r : UpperRole n} (hr : r ≠ .south) :
    upperArc e r ⊆ upperInside e r := by
  refine (upperArc_upperDisc r r).resolve_left fun h => ?_
  cases r with
  | west =>
    exact disjoint_left.1 h (mem_upperArc_west.2 ⟨rfl, by norm_num⟩ : (⟨-1, 0⟩ : ℂ) ∈ _)
      (mem_upperDisc_west.2 (by norm_num))
  | east =>
    exact disjoint_left.1 h (mem_upperArc_east.2 ⟨rfl, by norm_num⟩ : (⟨1, 0⟩ : ℂ) ∈ _)
      (mem_upperDisc_east.2 (by norm_num))
  | south => exact hr rfl
  | north =>
    refine disjoint_left.1 h (mem_upperArc_north.2 ⟨rfl, by norm_num⟩ : (⟨0, 1⟩ : ℂ) ∈ _)
      (mem_upperDisc_north.2 ⟨?_, by norm_num⟩)
    obtain ⟨e1, e2⟩ := bend_of_ge (y := (1 : ℝ)) (by norm_num)
    show (0 : ℝ) ∈ Icc _ _
    rw [e1, e2]
    norm_num
  | mid j =>
    have hw := (boxWidth_mem_Ico j.2).1
    have := le_level (j : ℕ)
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    refine disjoint_left.1 h
      (mem_upperArc_mid.2 (by simp) : point e 0 (level j) ∈ upperArc e (.mid j))
      (mem_upperDisc_mid.2 ?_)
    simp only [across_point, along_point, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- An arc inside a disc has its own disc inside it. -/
theorem rank_lt_of_subset {r r' : UpperRole n} (hr : r ≠ .south) (hr' : r' ≠ .south) (hne : r ≠ r')
    (h : upperArc e r ⊆ upperInside e r') : rank r < rank r' := by
  by_contra hlt
  have hlt' : rank r' < rank r :=
    lt_of_le_of_ne (not_lt.1 hlt) fun he => hne (rank_injective hr hr' he.symm)
  cases r with
  | south => exact hr rfl
  | east => simp [rank] at hlt'
  | north =>
    cases r' <;> simp [rank] at hlt' <;> try omega
    · have := mem_upperInside_east.1
        (h (mem_upperArc_north.2 ⟨rfl, by norm_num⟩ : (⟨0, 1⟩ : ℂ) ∈ _))
      norm_num at this
    · exact hr' rfl
  | west =>
    cases r' <;> simp [rank] at hlt' <;> try omega
    · have := mem_upperInside_east.1
        (h (mem_upperArc_west.2 ⟨rfl, by norm_num⟩ : (⟨-1, 0⟩ : ℂ) ∈ _))
      norm_num at this
    · exact hr' rfl
    · have := (mem_upperInside_north.1
        (h (mem_upperArc_west.2 ⟨rfl, by norm_num⟩ : (⟨-1, 0⟩ : ℂ) ∈ _))).1.1
      linarith [(bend_le (y := (0 : ℝ))).1]
  | mid j =>
    have hz : point e 0 (level j) ∈ upperInside e r' := h (mem_upperArc_mid.2 (by simp))
    have hl := le_level (j : ℕ)
    have hcases := across_along_cases e (point e 0 (level j))
    simp only [across_point, along_point] at hcases
    cases r' with
    | south => exact hr' rfl
    | west =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperInside_west.1 hz
      rcases hcases with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | east =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperInside_east.1 hz
      rcases hcases with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | north =>
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperInside_north.1 hz
      have hb := bend_le (y := (point e 0 (level j)).im)
      rcases hcases with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith [hb.1, hb.2]
    | mid k =>
      have hk : (k : ℕ) < j := by simpa [rank] using hlt'
      have := (mem_upperInside_mid.1 hz).2.2
      rw [along_point] at this
      linarith [level_add_le hk]

/-- The boundary of the disc of a short upper arc meets no upper arc of the strip. -/
theorem notMem_upperSet_of_mem_upperRim {r : UpperRole n} (hz : z ∈ upperRim e r) :
    z ∉ upperSet e n := by
  rintro (h : z ∈ (⋃ r : UpperRole n, upperArc e r) ∪ ⋃ r : OuterRole n, stem e r)
  rcases h with h | h <;> obtain ⟨r', hr'⟩ := mem_iUnion.1 h
  · rcases upperArc_upperDisc r' r with h' | h'
    · exact disjoint_left.1 h' hr' hz.1
    · exact hz.2 (h' hr')
  · exact disjoint_left.1 (disjoint_stem_upperDisc r' r) hr' hz.1

end FloerAnalysis.BDC.StripModel
