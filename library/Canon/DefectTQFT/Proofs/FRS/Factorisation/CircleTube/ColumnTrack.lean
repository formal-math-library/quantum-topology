/-
The columns of the picture of a sheet that is cut, in its column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldPlaces
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyFraming
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension

/-!
# The tracks of the columns of the two fields

The column of the half `b` from the side `above` of its field is the pull of that of the cap `!b`.
It rises by itself, but for the upper column of the second half, which turns at the middle.  Here
are its places along the core and near its pole, the bounds on them on each side of the sheet and
its two ends.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.columnCurve`: a column in the drawing.
* `DefectTQFT.FRS.Horseshoe.columnStart`: the time at which it enters the drawing.
* `DefectTQFT.FRS.Horseshoe.handleSide`: the places of the coupon across the glued disc.
* `DefectTQFT.FRS.Horseshoe.columnSlabTimes`: the times at which it is over the slab.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_columnHeight`,
  `DefectTQFT.FRS.Horseshoe.strictMonoOn_columnHeight`: a column rises.
* `DefectTQFT.FRS.Horseshoe.columnCurve_below`, `DefectTQFT.FRS.Horseshoe.columnCurve_above`:
  where it stands.
* `DefectTQFT.FRS.Horseshoe.columnCurve_ends`: its ends.
-/

open Set Real RibbonGraphB Filter
open DefectTQFT.FRS.FieldsColumn (height)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The column of the half `b` of the column of two fields, drawn. -/
def columnCurve (ε l s₀ : ℝ) (b above : Bool) : ℝ → ℝ × ℝ × ℝ :=
  valleyPull ε ∘ columnStrand (!b) above l s₀

/-- The time at which the column of `V` meets the floor of the cube. -/
def columnFloor (ε : ℝ) : ℝ :=
  1 - √(50 * ε / π)

/-- The time from which a column is drawn in the cube. -/
def columnStart (ε s : ℝ) (above : Bool) : ℝ :=
  if above then 1 - √(1 - s) else columnFloor ε

/-- The place in the column of a place in the coupon across the glued disc. -/
def handleSide (δ x : ℝ) : ℝ :=
  columnAcross (π / 2 + δ / 16 * (x - 1 / 2))

/-- The place in the slab of the pole under a half. -/
def halfPole (b : Bool) : ℝ :=
  if b then π else 0

/-- The place in the slab of a column along the core at the distance `w` from its pole. -/
def halfPlace (b : Bool) (w : ℝ) : ℝ :=
  if b then π - polePlace w else polePlace w

variable {ε l s₀ s t : ℝ}

/-! ### The places -/

/-- **A column along the core off the middle.** -/
theorem columnCurve_side (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b above : Bool) (h₀ : s₀ < 1)
    (ht : t ≤ s₀) (hw : side above * columnWay t ∈ Icc (-(7 / 20)) (π / 2 - ε / 20)) :
    let w := side above * columnWay t
    columnCurve ε l s₀ b above t = columnUndo ε
      (poleDepth w + ε * cubeDepth (valleyRise ε w w / ε), halfPlace b w, valleyRise ε w w) := by
  intro w
  obtain ⟨w1, w2⟩ := hw
  rw [columnCurve, Function.comp_apply, (columnStrand_of_le (!b) above l h₀ ht).1]
  cases b
  · rw [show columnTurn (!false) above t = π - w by
        cases above <;> simp [columnTurn_eq, capAngle, side, w],
      valleyPull_upperSide hε hε1 (u := π - w)
        ⟨by linarith [show π / 2 + ε / 20 ≤ π - w by linarith], by linarith⟩, sub_sub_cancel,
      valleyRise, valleyShift_pi_sub]
    simp [halfPlace, valleyRise]
  · rw [show columnTurn (!true) above t = w by
        cases above <;> simp [columnTurn_eq, capAngle, side, w],
      valleyPull_lowerSide hε hε1 ⟨w1, w2⟩]
    rfl

/-- The signed distance from the middle of an upper column. -/
def middleOffset (b : Bool) (t : ℝ) : ℝ :=
  side (!b) * (π / 2 - columnWay t)

/-- **An upper column near the middle.** -/
theorem columnCurve_middle (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) (h₀ : s₀ < 1)
    (ht : t ≤ s₀) (he : |middleOffset b t| ≤ 7 / 20) :
    columnCurve ε l s₀ b true t = columnUndo ε (0, π / 2 - middleStep ε (middleOffset b t),
      middleLift ε (middleOffset b t)) := by
  rw [columnCurve, Function.comp_apply, (columnStrand_of_le (!b) true l h₀ ht).1,
    show columnTurn (!b) true t = π / 2 + middleOffset b t by
      cases b <;> simp [columnTurn_eq, middleOffset, capAngle, side]
      ring,
    valleyPull_middle hε hε1 he (by rw [abs_zero]; positivity)]

/-- **A column near its pole.** -/
theorem columnCurve_pole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (b above : Bool) (h₀ : s₀ < 1) (ht : t ≤ 1) (hway : (1 - t) ^ 2 ≤ ε / 32) :
    columnCurve ε l s₀ b above t = columnUndo ε (side above * columnWay t,
      halfPole b + columnAside above l s₀ t, columnRise ε l s₀ t) := by
  rw [columnCurve, Function.comp_apply, valleyPull_columnStrand hε hε1 hl hlε _ above h₀ ht hway]
  cases b <;> rfl

theorem columnWay_nonneg (t : ℝ) : 0 ≤ columnWay t :=
  mul_nonneg (by positivity) (sq_nonneg _)

theorem strictAntiOn_columnWay : StrictAntiOn columnWay (Iic 1) := fun x _ y hy hxy =>
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by linarith [mem_Iic.1 hy]) two_ne_zero)
    (by positivity)

theorem columnWay_columnStart (hε : 0 < ε) (hs : s ≤ 1) (above : Bool) :
    columnWay (columnStart ε s above) = if above then π / 2 * (1 - s) else 25 * ε := by
  cases above
  · simp only [columnStart, columnFloor, columnWay, Bool.false_eq_true, if_false, sub_sub_cancel,
      sq_sqrt (show 0 ≤ 50 * ε / π by positivity)]
    field_simp
    ring
  · simp only [columnStart, columnWay, if_true, sub_sub_cancel, sq_sqrt (sub_nonneg.2 hs)]

theorem columnStart_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hs : s ∈ Icc (0 : ℝ) (1 / 2))
    (above : Bool) : columnStart ε s above ∈ Ico (0 : ℝ) 1 := by
  have hπ := pi_gt_three
  obtain ⟨s1, s2⟩ := hs
  have key : ∀ x, 0 < x → x ≤ 1 → 1 - √x ∈ Ico (0 : ℝ) 1 := fun x x0 x1 =>
    ⟨sub_nonneg.2 (sqrt_le_one.2 x1), sub_lt_self _ (sqrt_pos.2 x0)⟩
  cases above
  · exact key _ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  · exact key _ (by linarith) (by linarith)

/-- **In the drawing** the way of a column is at most that at its start. -/
theorem columnWay_le_start (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hs : s ∈ Ioc (0 : ℝ) (1 / 2))
    (above : Bool) (ht : t ∈ Icc (columnStart ε s above) 1) :
    (columnWay t ≤ if above then π / 2 * (1 - s) else 25 * ε) ∧
      (columnWay t < if above then π / 2 else 1 / 4) := by
  have h : columnWay t ≤ if above then π / 2 * (1 - s) else 25 * ε := by
    rw [← columnWay_columnStart hε (by linarith [hs.2]) above]
    exact strictAntiOn_columnWay.antitoneOn
      (columnStart_mem hε hε1 ⟨hs.1.le, hs.2⟩ above).2.le ht.2 ht.1
  refine ⟨h, h.trans_lt ?_⟩
  cases above
  · simp only [Bool.false_eq_true, if_false]
    linarith
  · simp only [if_true]
    nlinarith [hs.1, pi_pos]

/-- Further than `ε / 64` from its pole a column runs along the core. -/
theorem lt_of_lt_columnWay (hε : 0 < ε) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (ht : t ≤ 1)
    (hw : ε / 64 < columnWay t) : t < s₀ := by
  by_contra hn
  have h2 : (1 - t) ^ 2 ≤ ε / 256 :=
    (pow_le_pow_left₀ (by linarith) (by linarith [not_lt.1 hn]) 2).trans hs₀
  rw [columnWay] at hw
  nlinarith [pi_lt_d2, mul_le_mul_of_nonneg_left h2 (show 0 ≤ π / 2 by positivity)]

/-! ### The rise -/

/-- **A column rises**, but for the turn of the upper one of the second half. -/
theorem exists_hasDerivAt_columnHeight (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (b above : Bool)
    (ht : t ≤ 1) (hway : columnWay t < if above then π / 2 else 1 / 4)
    (hturn : b = true → above = true → columnWay t < π / 2 - ε / 20) :
    ∃ p > 0, HasDerivAt (fun t => (columnCurve ε l s₀ b above t).2.2) p t := by
  have hπ := pi_gt_three
  rcases lt_or_ge (ε / 64) ((1 - t) ^ 2) with hfar | hnear
  swap
  · obtain ⟨a, q, p, -, -, -, -, hp, -, p0⟩ :=
      exists_hasDerivAt_columnRise (s₀ := s₀) hε hε1 hl h₀ ht (by linarith)
    refine ⟨p / (50 * ε), by positivity, (((hp.div_const (50 * ε)).add_const (1 / 2)
      ).congr_of_eventuallyEq ?_)⟩
    filter_upwards [eventually_valleyPull_columnStrand hε hε1 hl hlε (!b) above h₀ ht
      (by linarith : (1 - t) ^ 2 < ε / 32)] with y hy
    simp only [columnCurve, Function.comp_apply, hy, columnUndo_mk, columnLevel]
  have hts : t < s₀ := by
    by_contra hn
    nlinarith [not_lt.1 hn]
  have hway0 : 0 < columnWay t := mul_pos (by positivity) (lt_trans (by positivity) hfar)
  have hway' : HasDerivAt columnWay (-(π * (1 - t))) t := hasDerivAt_columnWay t
  have hdown : -(π * (1 - t)) < 0 := neg_neg_of_pos (mul_pos pi_pos (by nlinarith))
  by_cases hmid : above = true ∧ π / 2 - ε / 20 ≤ columnWay t
  · -- at the middle
    obtain ⟨rfl, hm⟩ := hmid
    obtain rfl : b = false := by
      by_contra hb
      linarith [hturn (by simpa using hb) rfl]
    simp only [if_true] at hway
    set e := π / 2 - columnWay t with he
    obtain ⟨a, ha, a0⟩ := exists_hasDerivAt_middleLift hε hε1 (d := e) (by linarith)
      (by linarith)
    refine ⟨a * (π * (1 - t)) / (50 * ε), div_pos (mul_pos a0 (by linarith)) (by positivity), ?_⟩
    have h := ((ha.comp (h := fun y => π / 2 - columnWay y) t
      ((hway'.const_sub (π / 2)).congr_deriv (neg_neg _))).div_const (50 * ε)).add_const (1 / 2)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hts, (hway'.continuousAt.eventually
      (Ioi_mem_nhds (show π / 2 - 7 / 20 < columnWay t by linarith))),
      (hway'.continuousAt.eventually (Iio_mem_nhds hway))] with y y1 y2 y3
    have y2' : π / 2 - 7 / 20 < columnWay y := y2
    have y3' : columnWay y < π / 2 := y3
    have hy : middleOffset false y = π / 2 - columnWay y := by simp [middleOffset, side]
    rw [columnCurve_middle hε hε1 false h₀ (le_of_lt y1)
      (by rw [hy, abs_of_pos (by linarith)]; linarith), hy]
    rfl
  -- off it
  have hσw : side above * columnWay t ∈ Ioo (-(7 / 20) : ℝ) (π / 2 - ε / 20) := by
    cases above
    · simp only [side, Bool.false_eq_true, if_false] at hway ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [true_and, not_le] at hmid
      simp only [side, if_true, one_mul]
      exact ⟨by linarith, hmid⟩
  set w := side above * columnWay t with hw
  obtain ⟨d, hd, d0, -, d2⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := w)
    ⟨hσw.1.le, by linarith [hσw.2]⟩
  have hpos : 0 < d * (side above * -(π * (1 - t))) := by
    cases above
    · simp only [side, Bool.false_eq_true, if_false, neg_one_mul, neg_neg] at hw ⊢
      exact mul_pos (d0 (by linarith)) (by linarith)
    · simp only [side, if_true, one_mul] at hw hσw ⊢
      refine mul_pos_of_neg_of_neg (d2 (by linarith) ?_) hdown
      rw [← sin_pi_div_two_sub]
      have h1 : ε / 20 < π / 2 - w := by linarith [hσw.2]
      have h2 : sin (ε / 20) < sin (π / 2 - w) :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h1
      have h3 := sin_gt_sub_cube (show 0 < ε / 20 by positivity)
      nlinarith [mul_nonneg hε.le (sq_nonneg ε), sq_nonneg ε]
  refine ⟨_, div_pos hpos (show 0 < 50 * ε by positivity),
    (((hd.comp (h := fun y => side above * columnWay y) t (hway'.const_mul (side above))
      ).div_const (50 * ε)).add_const (1 / 2)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Iio_mem_nhds hts, ((hway'.const_mul (side above)).continuousAt.eventually
    (Ioo_mem_nhds hσw.1 hσw.2))] with y y1 y2
  rw [columnCurve_side hε hε1 b above h₀ (le_of_lt y1) ⟨y2.1.le, y2.2.le⟩]
  rfl

/-! ### Below a field -/

/-- **A lower column** stands in the slab at the place of its pole, moved by its slot, behind the
plane of the centres, and strictly where it is above the level `-(ε / 8)` before its field. -/
theorem columnCurve_below (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (b : Bool) (ht : t ≤ 1)
    (hway : columnWay t ≤ 25 * ε) :
    ∃ h z, columnCurve ε l s₀ b false t =
        columnUndo ε (h, halfPole b + columnAside false l s₀ t, z) ∧
      h ∈ Icc (-(50 * ε)) 0 ∧ (t < 1 → -(ε / 8) < z → h < 0) := by
  have hπ := pi_gt_three
  have w0 := columnWay_nonneg t
  rcases le_or_gt ((1 - t) ^ 2) (ε / 32) with hn | hf
  · refine ⟨_, _, columnCurve_pole hε hε1 hl hlε b false h₀ ht hn, ?_, fun h1 _ => ?_⟩
    · simp only [side, Bool.false_eq_true, if_false, neg_one_mul, mem_Icc]
      constructor <;> linarith
    · have : 0 < columnWay t := mul_pos (by positivity) (pow_pos (by linarith) 2)
      simp only [side, Bool.false_eq_true, if_false, neg_one_mul]
      linarith
  have hw : ε / 64 < columnWay t := by
    rw [columnWay]
    nlinarith [mul_lt_mul_of_pos_left hf (show 0 < π / 2 by positivity)]
  have hts : t ≤ s₀ := (lt_of_lt_columnWay hε hs₀ ht hw).le
  have haside : columnAside false l s₀ t = 0 := by
    simp [columnAside, columnReach_of_le h₀ hts, CapPiece.fieldMap, CapPiece.fieldShift,
      smoothTransition.zero_of_nonpos le_rfl]
  have hσ : side false * columnWay t = -columnWay t := by simp [side]
  have e := columnCurve_side (l := l) hε hε1 b false h₀ hts
    (by rw [hσ]; constructor <;> linarith)
  simp only [hσ] at e
  set w := -columnWay t with hw'
  obtain ⟨p1, p2⟩ :=
    pole_cases.1 (show |w| ≤ 7 / 20 by rw [hw', abs_neg, abs_of_nonneg w0]; linarith)
  rw [p2, show halfPlace b w = halfPole b + columnAside false l s₀ t by
    cases b <;> simp [halfPlace, halfPole, p1, haside]] at e
  set L := lowerWeight (w / ε) with hL
  have L0 : 0 ≤ L := smoothTransition.nonneg _
  have L1 : L ≤ 1 := smoothTransition.le_one _
  have hS := valleyShift_ge hε w
  set z := valleyRise ε w w with hz
  have hzw : w ≤ z ∧ (L < 1 → w < z) := by
    have hd : z - w = (1 - L) * (valleyShift ε w - w) := by rw [hz, valleyRise]; ring
    exact ⟨by linarith [mul_nonneg (sub_nonneg.2 L1) (show 0 ≤ valleyShift ε w - w by linarith)],
      fun h => by linarith [mul_pos (sub_pos.2 h) (show 0 < valleyShift ε w - w by linarith)]⟩
  have hcube : w + ε * cubeDepth (z / ε) ≤ max w (w - z) ∧ w ≤ w + ε * cubeDepth (z / ε) := by
    obtain ⟨c0, c1⟩ := cubeDepth_mem (z / ε)
    refine ⟨?_, le_add_of_nonneg_right (mul_nonneg hε.le c0)⟩
    rcases le_or_gt 0 z with h | h
    · rw [cubeDepth_of_nonneg (div_nonneg h hε.le), mul_zero, add_zero]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_div, abs_of_neg h, abs_of_pos hε, le_div_iff₀ hε] at c1
      linarith
  refine ⟨_, z, e, ⟨by linarith, hcube.1.trans (max_le (by linarith) (by linarith [hzw.1]))⟩,
    fun _ hz8 => hcube.1.trans_lt (max_lt (by linarith) ?_)⟩
  rcases le_or_gt w (-(ε / 8)) with h | h
  · have hL1 : L = 1 := (cubeWeights_of_low (by rw [div_le_iff₀ hε]; linarith)).2
    have : z = w := by rw [hz, valleyRise, ← hL, hL1]; ring
    linarith
  · have hne : L < 1 := smoothTransition.lt_one_of_lt_one (by
      have : -(1 / 8) < w / ε := by rw [lt_div_iff₀ hε]; linarith
      linarith)
    linarith [hzw.2 hne]

/-! ### Above a field -/

/-- **An upper column** stands in the slab on the side of its half in front of the plane of the
centres, and strictly within `7 / 20` of its pole before the field. -/
theorem columnCurve_above (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (b : Bool) (ht : t ≤ 1)
    (hway : columnWay t ≤ π / 2) :
    ∃ h x z, columnCurve ε l s₀ b true t = columnUndo ε (h, x, z) ∧ h ∈ Icc 0 (3 / 5) ∧
      x ∈ Icc (-(1 / 20)) (π + 1 / 20) ∧ (if b then π / 2 ≤ x else x ≤ π / 2) ∧
      (t < 1 → columnWay t ≤ 7 / 20 → 0 < h) ∧
      (b = true → ε / 20 < π / 2 - columnWay t → π / 2 + ε / 40 < x) := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have w0 := columnWay_nonneg t
  have hσ : side true * columnWay t = columnWay t := by simp [side]
  rcases le_or_gt ((1 - t) ^ 2) (ε / 32) with hn | hf
  · obtain ⟨hA, -⟩ := columnAside_mem hl h₀ ht true
    obtain ⟨A1, A2⟩ := abs_le.1 hA
    have hw : columnWay t ≤ ε / 16 := by
      rw [columnWay]
      nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ π / 2 by positivity)]
    refine ⟨_, _, _, columnCurve_pole hε hε1 hl hlε b true h₀ ht hn, ?_, ?_, ?_, fun h1 _ => ?_,
      fun hb _ => ?_⟩
    · rw [hσ]
      exact ⟨w0, by linarith⟩
    · cases b <;> simp [halfPole] <;> constructor <;> linarith
    · cases b <;> simp [halfPole] <;> linarith
    · rw [hσ]
      exact mul_pos (by positivity) (pow_pos (by linarith) 2)
    · simp only [hb, halfPole, if_true]
      linarith
  have hw : ε / 64 < columnWay t := by
    rw [columnWay]
    nlinarith [mul_lt_mul_of_pos_left hf (show 0 < π / 2 by positivity)]
  have hts : t ≤ s₀ := (lt_of_lt_columnWay hε hs₀ ht hw).le
  rcases le_or_gt (columnWay t) (π / 2 - ε / 20) with hside | hmid
  · have e := columnCurve_side (l := l) hε hε1 b true h₀ hts
      (by rw [hσ]; constructor <;> linarith)
    simp only [hσ] at e
    set w := columnWay t
    rw [cubeDepth_of_nonneg (div_nonneg (by
      rw [valleyRise_of_ge hε (show -(ε / 16) ≤ w by linarith)]
      linarith [valleyShift_ge hε w]) hε.le), mul_zero, add_zero] at e
    obtain ⟨⟨d0, d1⟩, p0, p1⟩ := polePlace_mem (t := w) ⟨by linarith, by linarith⟩
    rw [min_eq_right w0] at d0
    have p2 : polePlace w ≤ w := mul_le_of_le_one_right w0 (cos_le_one _)
    refine ⟨_, _, _, e, ⟨d0, d1⟩, ?_, ?_, fun _ h7 => ?_, fun hb _ => ?_⟩
    · cases b <;> simp [halfPlace] <;> constructor <;> linarith
    · cases b <;> simp [halfPlace] <;> linarith
    · rw [(pole_cases.1 (by rwa [abs_of_nonneg w0])).2]
      linarith
    · simp only [hb, halfPlace, if_true]
      linarith
  have ho : |middleOffset b t| ≤ ε / 20 := by
    cases b <;> simp [middleOffset, side] <;> rw [abs_le] <;>
      constructor <;> linarith
  have hst : |middleStep ε (middleOffset b t)| ≤ ε / 20 := by
    rw [middleStep, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ho
  obtain ⟨st1, st2⟩ := abs_le.1 hst
  refine ⟨_, _, _, columnCurve_middle hε hε1 b h₀ hts (ho.trans (by linarith)),
    ⟨le_rfl, by norm_num⟩, ⟨by linarith, by linarith⟩, ?_, fun _ h7 => by linarith,
    fun _ h => by linarith⟩
  cases b
  · have := (middleStep_le ε (show 0 ≤ middleOffset false t by
      simp [middleOffset, side]; linarith)).1
    simp only [Bool.false_eq_true, if_false]
    linarith
  · have := (middleStep_le ε (show 0 ≤ -middleOffset true t by
      simp [middleOffset, side]; linarith)).1
    rw [middleStep_neg] at this
    simp only [if_true]
    linarith

/-! ### Smoothness -/

/-- The pull along a column is smooth where it is in the slab. -/
def columnSlabTimes (ε l s₀ : ℝ) (b above : Bool) : Set ℝ :=
  {t | (polesUndo ε (spiralsUndo (tubeUndo (columnStrand (!b) above l s₀ t)))).2.1 ∈
    Ioo (-(1 / 16)) (π + 1 / 16)}

theorem contDiff_columnStrand (b above : Bool) (l s₀ : ℝ) :
    ContDiff ℝ ∞ (columnStrand b above l s₀) ∧ ContDiff ℝ ∞ (columnFraming b above s₀) := by
  have hreach := contDiff_columnReach s₀
  have hway : ContDiff ℝ ∞ columnWay :=
    contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)
  have hlean := contDiff_columnLean s₀
  have hshift : ∀ k, ContDiff ℝ ∞ fun t => CapPiece.fieldShift k (columnReach s₀ t) := fun k =>
    (CapPiece.contDiff_fieldShift k).comp hreach
  have habove : ContDiff ℝ ∞ (columnAbove l s₀) :=
    contDiff_const.mul (hreach.add (contDiff_const.mul (hshift _)))
  have haside : ContDiff ℝ ∞ (columnAside above l s₀) := by
    have h : ContDiff ℝ ∞ fun t => l / 16 *
        (columnFactor above * columnReach s₀ t / 2 - 5 / 2 * CapPiece.fieldShift 8
          (columnReach s₀ t)) :=
      contDiff_const.mul (((contDiff_const.mul hreach).div_const 2).sub
        (contDiff_const.mul (hshift 8)))
    convert h using 1
    funext t
    simp [columnAside, CapPiece.fieldMap]
  refine ⟨?_, (contDiff_const.mul (contDiff_const.sub hlean)).prodMk
    (contDiff_const.prodMk (contDiff_const.mul hlean))⟩
  have h : ContDiff ℝ ∞ fun t => (capAngle b - side b * (side above * columnWay t),
      -side b * columnAbove l s₀ t, columnAside above l s₀ t) :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul hway))).prodMk
      ((contDiff_const.mul habove).prodMk haside)
  convert h using 1
  funext t
  exact columnStrand_eq b above

theorem isOpen_columnSlabTimes (ε l s₀ : ℝ) (b above : Bool) :
    IsOpen (columnSlabTimes ε l s₀ b above) := by
  have h1 : ContDiff ℝ ∞ spiralsUndo := (contDiff_spiral 0 1).comp (contDiff_spiral π (-1))
  have h2 : Continuous (polesUndo ε ∘ spiralsUndo ∘ tubeUndo) :=
    (contDiff_polesUndo (ε := ε)).continuous.comp (h1.continuous.comp contDiff_tubeUndo.continuous)
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have h : Continuous ((fun p : ℝ × ℝ × ℝ => p.2.1) ∘ (polesUndo ε ∘ spiralsUndo ∘ tubeUndo) ∘
      columnStrand (!b) above l s₀) :=
    h3.comp (h2.comp (contDiff_columnStrand (!b) above l s₀).1.continuous)
  exact isOpen_Ioo.preimage h

theorem contDiffOn_columnCurve (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b above : Bool) :
    ContDiffOn ℝ ∞ (columnCurve ε l s₀ b above) (columnSlabTimes ε l s₀ b above) := fun t ht =>
  ((contDiffAt_valleyPull hε hε1 ht).comp t
    (contDiff_columnStrand (!b) above l s₀).1.contDiffAt).contDiffWithinAt

theorem Icc_subset_columnSlabTimes (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256)
    (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) (b above : Bool) :
    Icc (columnStart ε s above) 1 ⊆ columnSlabTimes ε l s₀ b above := fun t ht => by
  refine polesUndo_columnStrand_mem hε hε1 hl hlε h₀ hs₀ (!b) above ht.2 ?_
  have := (columnWay_le_start hε hε1 hs above ht).1
  cases above
  · simp only [Bool.false_eq_true, if_false] at this ⊢
    linarith
  · simp only [if_true] at this ⊢
    nlinarith [hs.1, pi_pos]

/-- **The height of a rising column grows.** -/
theorem strictMonoOn_columnHeight (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256)
    (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) (b above : Bool) {σ : ℝ} (hσ : columnStart ε s above ≤ σ)
    (hturn : b = true → above = true → columnWay σ ≤ π / 2 - ε / 20) :
    StrictMonoOn (fun t => (columnCurve ε l s₀ b above t).2.2) (Icc σ 1) := by
  have hsub : Icc σ 1 ⊆ columnSlabTimes ε l s₀ b above := (Icc_subset_Icc_left hσ).trans
    (Icc_subset_columnSlabTimes hε hε1 hl hlε h₀ hs₀ hs b above)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (((contDiffOn_columnCurve hε hε1 b above).continuousOn.mono hsub).snd.snd) fun t ht => ?_
  rw [interior_Icc] at ht
  obtain ⟨p, p0, hp⟩ := exists_hasDerivAt_columnHeight hε hε1 hl hlε h₀ hs₀ b above ht.2.le
    (columnWay_le_start hε hε1 hs above ⟨hσ.trans ht.1.le, ht.2.le⟩).2 fun hb ha =>
      (strictAntiOn_columnWay (mem_Iic.2 (ht.1.le.trans ht.2.le)) (mem_Iic.2 ht.2.le) ht.1
        ).trans_le (hturn hb ha)
  rw [hp.deriv]
  exact p0

/-! ### The ends -/

/-- **The ends of a column**: at the handle or at the floor, and at its field. -/
theorem columnCurve_ends (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (h₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (hs : 0 < s)
    (hsε : s ≤ ε / 4000) (b : Bool) :
    columnCurve ε l s₀ b true (columnStart ε s true) =
        (1 / 2, 1 / 2, columnLevel ε (ε / 4 + side (!b) * (π * s / 2))) ∧
      columnCurve ε l s₀ b false (columnStart ε s false) = (1 / 2, FieldsColumn.middle b, 0) ∧
      ∀ above, columnCurve ε l s₀ b above 1 = (1 / 2,
        windowSide (l / 16) b (if above then -2 else -1), windowLevel ε (l / 16) 3) := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hsh : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.le, by linarith⟩
  have htop : columnStart ε s true ≤ s₀ := h₀.1.le
  have hw := columnWay_columnStart (ε := ε) hε (show s ≤ 1 by linarith)
  have ho : middleOffset b (columnStart ε s true) = side (!b) * (π * s / 2) := by
    rw [middleOffset, hw true]
    simp only [if_true]
    ring
  have ho' : |middleOffset b (columnStart ε s true)| ≤ ε / 80 := by
    have h1 : π * s / 2 ≤ ε / 80 := by nlinarith
    have h2 : |π * s / 2| = π * s / 2 := abs_of_pos (by positivity)
    rw [ho, abs_mul, h2]
    cases b <;> simpa [side] using h1
  refine ⟨?_, ?_, fun above => ?_⟩
  · rw [columnCurve_middle hε hε1 b h₀.2 htop (ho'.trans (by linarith)),
      (middleStep_middleLift_of_le hε ho').1, (middleStep_middleLift_of_le hε ho').2, ho,
      columnUndo_mk, sub_zero, columnAcross_half]
    refine Prod.ext (by norm_num) (Prod.ext rfl ?_)
    dsimp only
    rw [add_comm]
  · obtain ⟨h, z, e, -, -⟩ := columnCurve_below (s₀ := s₀) hε hε1 hl hlε h₀.2 hs₀ b
      (columnStart_mem hε hε1 hsh false).2.le (by rw [hw false]; simp)
    have hlt : columnStart ε s false ≤ s₀ := (lt_of_lt_columnWay hε hs₀
      (columnStart_mem hε hε1 hsh false).2.le (by rw [hw false]; simp; linarith)).le
    have hσ : side false * columnWay (columnStart ε s false) = -(25 * ε) := by
      simp [side, hw false]
    rw [columnCurve_side hε hε1 b false h₀.2 hlt (by rw [hσ]; constructor <;> linarith), hσ,
      columnUndo_mk]
    obtain ⟨r1, r2⟩ := valleyRise_of_le hε (show -(25 * ε) ≤ -(ε / 4) by linarith) (-(25 * ε))
    obtain ⟨p1, p2⟩ := pole_cases.1 (show |-(25 * ε)| ≤ 7 / 20 by
      rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    rw [r1, p2, r2]
    refine Prod.ext (by norm_num) (Prod.ext ?_ ?_)
    · cases b <;> simp [halfPlace, p1, FieldsColumn.middle, columnAcross_zero, columnAcross_pi]
    · simp only [columnLevel]
      field_simp
      norm_num
  · rw [columnCurve_pole hε hε1 hl hlε b above h₀.2 le_rfl (by simp; positivity), columnUndo_mk]
    have w1 : columnWay 1 = 0 := by simp [columnWay]
    have r1 := columnReach_one h₀.2
    have hf : ∀ k : ℝ, 1 ≤ k → CapPiece.fieldShift k 1 = 1 := fun k hk => by
      simp [CapPiece.fieldShift, smoothTransition.one_of_one_le hk]
    refine Prod.ext (by simp [w1]) (Prod.ext ?_ ?_)
    · show columnAcross _ = (columnUndo 1 _).2.1
      rw [columnUndo_mk]
      refine congrArg columnAcross ?_
      cases b <;> cases above <;>
        simp [halfPole, capAngle, columnAside, CapPiece.fieldMap, columnFactor, r1,
          hf 8 (by norm_num)] <;> ring
    · show columnLevel ε _ = windowLevel ε _ _
      rw [windowLevel, columnRise, columnAbove, r1, hf (5 / 4) (by norm_num), w1, valleyTop]
      norm_num

end DefectTQFT.FRS.Horseshoe

end
