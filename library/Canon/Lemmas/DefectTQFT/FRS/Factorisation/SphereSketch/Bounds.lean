/-
Where the ribbons of the drawing of the two-point sphere run.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Lines

/-!
# Bounds for the ribbons of the drawing of the two-point sphere

The columns of different poles keep apart, the middle ribbon keeps between the columns of its
pole, and the lift of the middle slice takes the heights of the columns and vanishes on the other
ribbons.

## Main results

* `DefectTQFT.FRS.SphereSketch.columnPlace_ne`: columns of one side never meet.
* `DefectTQFT.FRS.SphereSketch.lift_column`: the lift on the columns.
* `DefectTQFT.FRS.SphereSketch.lift_middle`: the lift on the middle ribbons.
-/

open Set Real

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

theorem shear_mem {η : ℝ} (h : |η| ≤ 2) : shear η ∈ Icc (-(401 / 100) - scale) (3 * scale) := by
  have hε : scale = 1 / 100 := rfl
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt η (-(1 / 2)) with hn | hn
  · rw [shear_of_neg_le hn, hε]
    constructor <;> linarith
  rcases le_or_gt (1 / 2) η with hp | hp
  · rw [shear_of_le hp, hε]
    constructor <;> linarith
  obtain ⟨a0, a1⟩ := outer_mem η
  obtain ⟨b0, b1⟩ := outer_mem (-η)
  rw [shear, bend, odd, hε]
  rcases le_total η 0 with hs | hs
  · rw [outer_of_le (show η ≤ 1 / 4 by linarith)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b1 (show 0 ≤ -η by linarith),
      mul_le_mul_of_nonneg_left b1 (sq_nonneg η)]
  · rw [outer_of_le (show -η ≤ 1 / 4 by linarith)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1 hs,
      mul_le_mul_of_nonneg_left a1 (sq_nonneg η)]

theorem height_le_two {g : ℝ} (h : -1 ≤ g) : height g ≤ 2 := by
  rcases le_or_gt g 0 with h0 | h0
  · rw [height_of_le (by linarith)]
    linarith
  · linarith [height_lt_one h0]

theorem abs_level_le (above : Bool) (g : ℝ) : |level above g| ≤ 2 := by
  have h : (1 - rise g) * 2 + rise g * height g ∈ Icc (0 : ℝ) 2 := by
    obtain ⟨h0, h1⟩ := rise_mem g
    have := height_nonneg g
    refine ⟨by nlinarith, ?_⟩
    rcases le_or_gt g (-1) with hg | hg
    · rw [rise_of_le hg]
      linarith
    · nlinarith [height_le_two hg.le]
  cases above <;> simp only [level, side, Bool.false_eq_true, if_false, if_true, neg_one_mul,
    one_mul, abs_neg, abs_of_nonneg h.1] <;> exact h.2

theorem level_nonneg (g : ℝ) : 0 ≤ level true g := by
  obtain ⟨h0, h1⟩ := rise_mem g
  have := height_nonneg g
  simp only [level, side, if_true, one_mul]
  nlinarith

theorem level_false (g : ℝ) : level false g = -level true g := by
  simp [level, side]

theorem level_pos {g : ℝ} (h : g < 1) : 0 < level true g := by
  obtain ⟨h0, h1⟩ := rise_mem g
  have := height_pos h
  simp only [level, side, if_true, one_mul]
  rcases h1.eq_or_lt with e | e
  · rw [e]
    linarith
  · nlinarith

theorem gap_le {g : ℝ} (h : g ≤ 1) : gap g ≤ 3 := by
  rcases le_or_gt g (1 / 2) with h2 | h2
  · rw [gap_of_le h2]
    norm_num
  · have h1 := height_lt_one (show 0 < g by linarith)
    have := height_nonneg g
    obtain ⟨a0, a1⟩ := outer_mem (height g)
    obtain ⟨b0, b1⟩ := outer_mem (-height g)
    rw [gap, odd]
    nlinarith

/-- Up to the end of a column its place is at most the lower slot. -/
theorem standPlace_le (b above : Bool) {g : ℝ} (h : g ≤ 1) :
    standPlace b above g ≤ 6 * scale := by
  have hε : scale = 1 / 100 := rfl
  obtain ⟨h0, h1⟩ := rise_mem g
  rcases le_or_gt g (-1) with hg | hg
  · rw [standPlace_of_le b above hg, stand, hε]
    cases b <;> cases above <;> norm_num
  have habs : |side above * height g| ≤ 2 := by
    cases above <;> simp [side, abs_of_nonneg (height_nonneg g), height_le_two hg.le]
  obtain ⟨-, s2⟩ := shear_mem habs
  rw [standPlace]
  have ha : (stand b + if above then 0 else 2 * scale) ≤ 6 * scale := by
    rw [stand, hε]
    cases b <;> cases above <;> norm_num
  have hb : (if above then scale * g else 3 * scale * g) + shear (side above * height g) ≤
      6 * scale := by
    rw [hε] at s2 ⊢
    cases above <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hb h0]

theorem le_standPlace (b above : Bool) (g : ℝ) :
    min (stand b) (-(51 / 10)) ≤ standPlace b above g := by
  have hε : scale = 1 / 100 := rfl
  obtain ⟨h0, h1⟩ := rise_mem g
  rcases le_or_gt g (-1) with hg | hg
  · rw [standPlace_of_le b above hg, hε]
    cases above <;> norm_num
  rcases le_or_gt 1 g with h1g | h1g
  · rw [standPlace_of_ge b above (by linarith), height_of_ge h1g, mul_zero, shear_zero, add_zero]
    refine (min_le_right _ _).trans ?_
    rw [hε]
    cases above <;> norm_num <;> linarith
  have habs : |side above * height g| ≤ 2 := by
    cases above <;> simp [side, abs_of_nonneg (height_nonneg g), height_le_two hg.le]
  obtain ⟨s1, -⟩ := shear_mem habs
  rw [standPlace]
  have ha : min (stand b) (-(51 / 10)) ≤ stand b + if above then 0 else 2 * scale := by
    refine (min_le_left _ _).trans ?_
    rw [hε]
    cases above <;> norm_num
  have hb : min (stand b) (-(51 / 10)) ≤
      (if above then scale * g else 3 * scale * g) + shear (side above * height g) := by
    refine (min_le_right _ _).trans ?_
    rw [hε] at s1 ⊢
    cases above <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hb h0]

theorem bottomPlace_mem (b above : Bool) : bottomPlace b above ∈ Icc (-8 : ℝ) (-4) := by
  have hε : scale = 1 / 100 := rfl
  cases b <;> cases above <;> norm_num [bottomPlace, hε]

theorem columnPlace_mem (b above : Bool) {Z : ℝ} (h : segment b Z ≤ 1) :
    columnPlace b above Z ∈ Icc (-8 : ℝ) (6 * scale) := by
  obtain ⟨a1, a2⟩ := bottomPlace_mem b above
  have hl := le_standPlace b above (segment b Z)
  have hu := standPlace_le b above h
  have hm : -8 ≤ min (stand b) (-(51 / 10)) := le_min (by cases b <;> norm_num [stand]) (by norm_num)
  have hε := scale_pos
  have h0 : 0 ≤ sorted Z := smoothTransition.nonneg _
  have h1 : sorted Z ≤ 1 := smoothTransition.le_one _
  constructor <;> rw [columnPlace] <;>
    nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left (hm.trans hl) h0,
      mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hu h0]

/-- Below the south pole the columns of the north pole stand still. -/
theorem columnPlace_north_of_le (above : Bool) {Z : ℝ} (h₁ : -(12 / 5) ≤ Z) (h₂ : Z ≤ 49 / 50) :
    columnPlace true above Z = -8 + if above then 0 else 2 * scale := by
  rw [columnPlace_of_ge _ _ h₁, standPlace_of_le _ _ (segment_le_iff.2 (by
    simp only [poleLevel, scale, if_true]; linarith))]
  rfl

/-- **Columns of one side never meet.** -/
theorem columnPlace_ne (above : Bool) {Z : ℝ} (hs : segment false Z ≤ 1) :
    columnPlace true above Z < columnPlace false above Z := by
  have hε : scale = 1 / 100 := rfl
  have hZ : Z ≤ 49 / 50 := by
    have := segment_le_iff.1 hs
    simp only [poleLevel, Bool.false_eq_true, if_false, hε] at this
    linarith
  have hN : standPlace true above (segment true Z) = -8 + if above then 0 else 2 * scale :=
    standPlace_of_le _ _ (segment_le_iff.2 (by simp only [poleLevel, scale, if_true]; linarith))
  have hl := le_standPlace false above (segment false Z)
  have h0 : 0 ≤ sorted Z := smoothTransition.nonneg _
  have h1 : sorted Z ≤ 1 := smoothTransition.le_one _
  rw [columnPlace, columnPlace, hN]
  have hm : min (stand false) (-(51 / 10)) = -(51 / 10) := by norm_num [stand]
  rw [hm] at hl
  have hb : bottomPlace true above + 9 / 10 ≤ bottomPlace false above := by
    cases above <;> norm_num [bottomPlace, hε]
  have hu : (-8 + if above then 0 else 2 * scale) + 9 / 10 ≤
      standPlace false above (segment false Z) := by
    rw [hε] at *
    cases above <;> norm_num <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hu h0]

/-- The lift of the slice on the columns of one pole does not reach those of the other. -/
theorem poleLift_of_far {b : Bool} {X Z : ℝ}
    (h : segment b Z < 1 → ∀ above, 1 / 5 ≤ |X - columnPlace b above Z|) :
    poleLift b X Z = 0 := by
  rcases le_or_gt 1 (segment b Z) with h1 | h1
  · exact poleLift_of_level h1
  · refine poleLift_eq_zero fun above => le_trans ?_ (h h1 above)
    have := gap_le h1.le
    rw [scale]
    linarith

theorem north_south_apart {Z : ℝ} (h : -(12 / 5) ≤ Z) (hs : segment false Z ≤ 1) (a a' : Bool) :
    1 / 5 ≤ |columnPlace true a Z - columnPlace false a' Z| := by
  have hε : scale = 1 / 100 := rfl
  have hZ : Z ≤ 49 / 50 := by
    have := segment_le_iff.1 hs
    simp only [poleLevel, Bool.false_eq_true, if_false, hε] at this
    linarith
  rw [columnPlace_north_of_le a h hZ, columnPlace_of_ge false a' h]
  have hl := le_standPlace false a' (segment false Z)
  rw [show min (stand false) (-(51 / 10)) = (-(51 / 10) : ℝ) by norm_num [stand]] at hl
  refine le_abs.2 (Or.inr ?_)
  rw [hε] at *
  cases a <;> norm_num <;> linarith

/-- **The lift of the middle slice on the columns**, above the crossing at the bottom. -/
theorem lift_column (b above : Bool) {Z : ℝ} (h : -(12 / 5) ≤ Z) :
    lift (columnPlace b above Z) Z = level above (segment b Z) := by
  have hown : poleLift b (columnPlace b above Z) Z = level above (segment b Z) := by
    refine poleLift_column b above ?_
    have hp := mul_pos scale_pos (gap_pos (segment b Z))
    have hlt := columnPlace_lt b h
    refine le_abs.2 ?_
    cases above
    · exact Or.inl (by rw [Bool.not_false]; linarith)
    · exact Or.inr (by rw [Bool.not_true]; linarith)
  rw [lift_of_clear (by linarith)]
  cases b
  · rcases le_or_gt (segment false Z) 1 with hg | hg
    · rw [hown, poleLift_of_far fun _ a => ?_, zero_add]
      rw [abs_sub_comm]
      exact north_south_apart h hg a above
    · have hz : level above (segment false Z) = 0 := by
        rw [level_of_ge above (by linarith), height_of_ge hg.le, mul_zero]
      rw [hown, hz, add_zero]
      refine poleLift_of_far fun hN a => ?_
      rw [columnPlace_of_ge false above h, standPlace_of_ge false above (by linarith),
        height_of_ge hg.le, mul_zero, shear_zero, add_zero]
      have hXs : scale * segment false Z ≤
          (if above then scale * segment false Z else 3 * scale * segment false Z) := by
        cases above <;> simp only [Bool.false_eq_true, if_false, if_true] <;> nlinarith [scale_pos]
      have hsZ : scale * segment false Z = Z + 1 := by
        simp only [segment, poleLevel, scale, Bool.false_eq_true, if_false]
        ring
      have hsg : scale < scale * segment false Z := by
        nlinarith [scale_pos]
      rcases le_or_gt Z (49 / 50) with hZ | hZ
      · rw [columnPlace_north_of_le a h hZ]
        refine le_abs.2 (Or.inl ?_)
        have : (if a then (0 : ℝ) else 2 * scale) ≤ 1 / 50 := by cases a <;> norm_num [scale]
        have hε := scale_pos
        linarith
      · refine le_abs.2 (Or.inl ?_)
        have := (columnPlace_mem true a hN.le).2
        rw [show (6 : ℝ) * scale = 6 / 100 by norm_num [scale]] at this
        linarith
  · rw [hown, poleLift_of_far fun hs a => north_south_apart h hs.le above a, add_zero]

/-- The middle slice is not lifted where no column runs near by. -/
theorem lift_eq_zero {X Z : ℝ} (h : -(17 / 5) ≤ Z)
    (hfar : ∀ b, segment b Z < 1 → ∀ above, 1 / 5 ≤ |X - columnPlace b above Z|) :
    lift X Z = 0 := by
  rw [lift_of_clear h, poleLift_of_far (hfar true), poleLift_of_far (hfar false), add_zero]

/-- The middle ribbon keeps between the two columns of its pole. -/
theorem middlePlace_mem (b : Bool) {Z : ℝ} (h : -(12 / 5) ≤ Z) :
    columnPlace b true Z + 3 / 4 * (scale * gap (segment b Z)) ≤ middlePlace b Z ∧
      middlePlace b Z + 3 / 4 * (scale * gap (segment b Z)) ≤ columnPlace b false Z := by
  have hlt := columnPlace_lt b h
  have hp := mul_pos scale_pos (gap_pos (segment b Z))
  rw [middlePlace, ← columnPlace_of_ge b true h]
  set σ := smoothStep (poleLevel b - 1 / 5) (poleLevel b - 1 / 10) Z with hσ
  have h0 : 0 ≤ σ := smoothTransition.nonneg _
  have h1 : σ ≤ 1 := smoothTransition.le_one _
  rcases le_or_gt Z (poleLevel b - 1 / 10) with hZ | hZ
  · have hg : gap (segment b Z) = 1 := gap_of_le ((segment_le_iff.2 (le_trans hZ (by
      rw [scale]; linarith))))
    rw [hg] at hlt hp ⊢
    constructor <;> nlinarith [mul_nonneg hp.le h0]
  · rw [hσ, smoothStep_of_ge (by linarith) hZ.le]
    constructor <;> linarith

/-- **The middle slice is not lifted on the middle ribbons.** -/
theorem lift_middle (b : Bool) {Z : ℝ} (h₁ : poleLevel b - 3 / 4 ≤ Z)
    (h₂ : Z ≤ poleLevel b + 2 * scale) : lift (middlePlace b Z) Z = 0 := by
  have hε : scale = 1 / 100 := rfl
  have hb : -1 ≤ poleLevel b ∧ poleLevel b ≤ 1 := by cases b <;> norm_num [poleLevel]
  have h : -(12 / 5) ≤ Z := by linarith
  obtain ⟨m1, m2⟩ := middlePlace_mem b h
  have hp := mul_pos scale_pos (gap_pos (segment b Z))
  have hown : poleLift b (middlePlace b Z) Z = 0 := poleLift_eq_zero fun above => le_abs.2 (by
    cases above
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith))
  rw [lift_of_clear (by linarith)]
  cases b
  · rw [hown, poleLift_of_far fun _ a => ?_, zero_add]
    simp only [poleLevel, Bool.false_eq_true, if_false, hε] at h₂
    have hN := columnPlace_north_of_le a h (by linarith)
    have hl := le_standPlace false true (segment false Z)
    rw [← columnPlace_of_ge false true h,
      show min (stand false) (-(51 / 10)) = (-(51 / 10) : ℝ) by norm_num [stand]] at hl
    refine le_abs.2 (Or.inl ?_)
    rw [hN]
    cases a <;> norm_num [hε] <;> linarith
  · rw [hown, poleLift_of_level, add_zero]
    simp only [poleLevel, if_true] at h₁
    rw [le_segment_iff]
    simp only [poleLevel, Bool.false_eq_true, if_false, hε]
    linarith

end DefectTQFT.FRS.SphereSketch

end
