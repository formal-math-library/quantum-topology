/-
The standard surface with rim is a surface of genus `g` with one boundary circle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceColumns

/-!
# The type of the standard surfaces

`F_g` is symmetric under the change of sign of the second coordinate.  Its half is drawn, column
by column, in the upper half of the unit disc with `g` round holes, and so `F_g` is the part over
that half of the double of the holed disc, that is, the closed surface of genus `g` without the
open disc over the lower half.

## Main results

* `FiniteTypeFoundations.isOfType_standardSurface`: `F_g` has type `(g, 1, 0)`.
-/

open Set Metric Topology Function

noncomputable section

namespace FiniteTypeFoundations.SurfaceDouble

variable {g : ℕ} {x : ℝ} {q : Space}

/-- The first coordinate of the image of the square in the disc. -/
def gridX (x t : ℝ) : ℝ := x * √(1 - t ^ 2 / 2)

/-- The second coordinate of the image of the square in the disc. -/
def gridY (x t : ℝ) : ℝ := t * √(1 - x ^ 2 / 2)

/-- The place of a point of the square in its column, from the foot to the edge. -/
def squareHeight (g : ℕ) (q : Space) : ℝ := (|q 1| - feet g (q 0)) / (1 - feet g (q 0))

/-- The image in the holed disc of a point of the square. -/
def lowerPoint (g : ℕ) (q : Space) : EuclideanSpace ℝ (Fin 2) :=
  Surface.planePoint (gridX (q 0) (squareHeight g q))
    (columnMid g (gridX (q 0) (squareHeight g q)) -
      lowerSlope g (gridX (q 0) (squareHeight g q)) * gridY (q 0) (squareHeight g q))

/-- The image in the holed disc of a point of a handle. -/
def upperPoint (g : ℕ) (q : Space) : EuclideanSpace ℝ (Fin 2) :=
  Surface.planePoint (q 0) (outer (q 0) - (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0))

/-- The image in the holed disc of a point of `F_g`. -/
def flatten (g : ℕ) (q : Space) : EuclideanSpace ℝ (Fin 2) :=
  if q 2 = 0 then lowerPoint g q else upperPoint g q

/-- The point of the double of the holed disc over the flattened point, on the side of `q`. -/
def toDouble (g : ℕ) (q : Space) : EuclideanSpace ℝ (Fin 3) :=
  Surface.point₃ (flatten g q 0) (flatten g q 1)
    (if 0 ≤ q 1 then √(profile g (flatten g q)) else -√(profile g (flatten g q)))

theorem feet_le (g : ℕ) (x : ℝ) : feet g x ≤ 1 / 12 := by
  rcases near_or_far g x with ⟨i, hi⟩ | h
  · rw [feet_eq (i := i) (by linarith)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  · rw [(eq_zero_of_far h).2.2]; norm_num

theorem feet_nonneg (g : ℕ) (x : ℝ) : 0 ≤ feet g x :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Every column is in the span of a hole or outside all of them. -/
theorem hole_or (g : ℕ) (x : ℝ) :
    (∃ i : Fin g, |coord g i x| ≤ 1 / 6) ∨ ∀ i : Fin g, 1 / 6 ≤ |coord g i x| := by
  by_contra h
  push Not at h
  obtain ⟨h1, i, h2⟩ := h
  linarith [h1 i]

theorem grid_sq (hx : |x| ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    gridX x t ^ 2 = x ^ 2 * (1 - t ^ 2 / 2) ∧ gridY x t ^ 2 = t ^ 2 * (1 - x ^ 2 / 2) := by
  have h1 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have h2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  exact ⟨by rw [gridX, mul_pow, Real.sq_sqrt (by linarith)],
    by rw [gridY, mul_pow, Real.sq_sqrt (by linarith)]⟩

/-- The square is sent into the half disc, the bottom edge to the diameter. -/
theorem grid_mem (hx : |x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |gridX x t| ≤ 1 ∧ 0 ≤ gridY x t ∧ gridY x t ≤ outer (gridX x t) ∧
      (gridY x t = 0 ↔ t = 0) := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hu, hw⟩ := grid_sq hx (by rwa [abs_of_nonneg ht])
  have hy : 0 ≤ gridY x t := mul_nonneg ht (Real.sqrt_nonneg _)
  have hs : 0 < √(1 - x ^ 2 / 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨abs_le_of_sq_le_sq (by rw [hu]; nlinarith [sq_nonneg x, sq_nonneg t]) zero_le_one,
    hy, Real.le_sqrt_of_sq_le (by rw [hu, hw]; nlinarith [sq_nonneg x, sq_nonneg t]), ?_⟩
  simp [gridY, hs.ne']

/-- The square is sent injectively. -/
theorem grid_inj {x' t t' : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx' : |x'| ≤ 1)
    (ht' : 0 ≤ t') (ht1' : t' ≤ 1) (h : gridX x t = gridX x' t') (h' : gridY x t = gridY x' t') :
    x = x' ∧ t = t' := by
  obtain ⟨hu, hw⟩ := grid_sq hx (by rwa [abs_of_nonneg ht])
  obtain ⟨hu', hw'⟩ := grid_sq hx' (by rwa [abs_of_nonneg ht'])
  rw [h, hu'] at hu
  rw [h', hw'] at hw
  have a1 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have a2 : x' ^ 2 ≤ 1 := by nlinarith [sq_abs x', abs_nonneg x']
  have a3 : t ^ 2 ≤ 1 := by nlinarith
  have a4 : t' ^ 2 ≤ 1 := by nlinarith
  have hd : x ^ 2 - t ^ 2 = x' ^ 2 - t' ^ 2 := by linear_combination hw - hu
  have he : (x' ^ 2 - x ^ 2) * (2 - x ^ 2 - t ^ 2 - (x' ^ 2 - x ^ 2)) = 0 := by
    linear_combination hu + hw - (1 - x' ^ 2) * hd
  have hxx : x ^ 2 = x' ^ 2 := by
    rcases mul_eq_zero.1 he with he | he <;> linarith
  have htt : t = t' := (pow_left_inj₀ ht ht' two_ne_zero).1 (by linarith)
  refine ⟨?_, htt⟩
  subst htt
  simp only [gridX] at h
  exact mul_right_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne' h

/-- The square is sent onto the half disc. -/
theorem exists_grid {u w : ℝ} (hu : |u| ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ outer u) :
    ∃ x t : ℝ, |x| ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ gridX x t = u ∧ gridY x t = w := by
  have h2 : w ^ 2 + u ^ 2 ≤ 1 := by nlinarith [sq_outer hu, pow_le_pow_left₀ hw hw' 2]
  set d := u ^ 2 - w ^ 2
  set S := √(d ^ 2 + 4 * (1 - (w ^ 2 + u ^ 2)))
  have hS : S ^ 2 = d ^ 2 + 4 * (1 - (w ^ 2 + u ^ 2)) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg d])
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS1 : |d| ≤ S := Real.abs_le_sqrt (by linarith)
  have hd : |d| ≤ 1 := abs_le.2
    ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg w]⟩
  obtain ⟨hd1, hd2⟩ := abs_le.1 hS1
  obtain ⟨hd3, hd4⟩ := abs_le.1 hd
  have hS2 : S ≤ 2 + d := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u]) (by linarith) |>.2
  have hS3 : S ≤ 2 - d := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg w]) (by linarith) |>.2
  have hX0 : 0 ≤ (2 + d - S) / 2 := by linarith
  have hY0 : 0 ≤ (2 - d - S) / 2 := by linarith
  have hX1 : (2 + d - S) / 2 ≤ 1 := by linarith
  have hY1 : (2 - d - S) / 2 ≤ 1 := by linarith
  refine ⟨(if 0 ≤ u then 1 else -1) * √((2 + d - S) / 2), √((2 - d - S) / 2), ?_,
    Real.sqrt_nonneg _, Real.sqrt_le_one.2 hY1, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |if 0 ≤ u then (1 : ℝ) else -1| = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact Real.sqrt_le_one.2 hX1
  · rw [gridX, Real.sq_sqrt hY0, mul_assoc, ← Real.sqrt_mul hX0,
      show (2 + d - S) / 2 * (1 - (2 - d - S) / 2 / 2) = u ^ 2 by
        linear_combination (-1 / 8 : ℝ) * hS, Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul, neg_neg]
  · have h1 : ((if 0 ≤ u then 1 else -1) * √((2 + d - S) / 2)) ^ 2 = (2 + d - S) / 2 := by
      rw [mul_pow, Real.sq_sqrt hX0]; split_ifs <;> ring
    rw [gridY, h1, ← Real.sqrt_mul hY0,
      show (2 - d - S) / 2 * (1 - (2 + d - S) / 2 / 2) = w ^ 2 by
        linear_combination (-1 / 8 : ℝ) * hS, Real.sqrt_sq hw]

/-- At height zero the distance to the core of a handle is measured along the axis. -/
theorem coreDistSq_of_eq_zero (i : Fin g) (h : q 2 = 0) :
    coreDistSq g i q = (|coord g i (q 0)| - 1 / 4) ^ 2 + q 1 ^ 2 := by
  rw [coreDistSq, h, show handleCoord g i q = coord g i (q 0) from rfl]
  simp [Real.sqrt_sq_eq_abs]

/-- The points of `F_g` on the square. -/
theorem square_point (hq : q ∈ standardSurface g) (h2 : q 2 = 0) :
    |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ feet g (q 0) ≤ |q 1| ∧
      0 ≤ squareHeight g q ∧ squareHeight g q ≤ 1 := by
  obtain ⟨h0, h1, -, hq⟩ := hq
  have hall : ∀ i, (1 / 12) ^ 2 ≤ coreDistSq g i q := by
    rcases hq with ⟨-, hq⟩ | ⟨i, hi⟩
    · exact hq
    · intro j
      rcases eq_or_ne j i with rfl | hne
      · exact hi.ge
      · exact (lt_coreDistSq_of_ne hne
          (by linarith [abs_handleCoord_le_of_coreDistSq_le hi.le])).le
  have hf : feet g (q 0) ≤ |q 1| := by
    rcases near_or_far g (q 0) with ⟨i, hi⟩ | h
    · rw [feet_eq (i := i) (by linarith)]
      refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
      have := hall i
      rw [coreDistSq_of_eq_zero i h2] at this
      rw [sq_abs]; linarith
    · rw [(eq_zero_of_far h).2.2]; exact abs_nonneg _
  have := feet_le g (q 0)
  exact ⟨h0, h1, hf, div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩

/-- A point of a tube, in the columns. -/
theorem tube_point {i : Fin g} (h2 : 0 ≤ q 2) (hi : coreDistSq g i q = (1 / 12) ^ 2) :
    |coord g i (q 0)| ≤ 1 / 3 ∧ arches g (1 / 6) (q 0) ≤ q 2 ∧ q 2 ≤ arches g (1 / 3) (q 0) ∧
      (q 1 = 0 ↔ q 2 = arches g (1 / 3) (q 0) ∨
        |coord g i (q 0)| ≤ 1 / 6 ∧ q 2 = arches g (1 / 6) (q 0)) := by
  set c := coord g i (q 0)
  set ρ := √(c ^ 2 + q 2 ^ 2) with hρ'
  have hρ : ρ ^ 2 = c ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hρ1, hρ2, -⟩ : 1 / 6 ≤ ρ ∧ ρ ≤ 1 / 3 ∧ |q 1| ≤ 1 / 12 :=
    bounds_of_coreDistSq_le hi.le
  have hcore : (ρ - 1 / 4) ^ 2 + q 1 ^ 2 = (1 / 12) ^ 2 := hi
  have hc : |c| ≤ 1 / 3 := abs_handleCoord_le_of_coreDistSq_le hi.le
  rw [arches_eq (i := i) (by norm_num) (by linarith), arches_eq (i := i) (by norm_num)
    (by linarith)]
  refine ⟨hc, Real.sqrt_le_iff.2 ⟨h2, by nlinarith⟩, Real.le_sqrt_of_sq_le (by nlinarith), ?_⟩
  constructor
  · intro h
    rw [h, zero_pow two_ne_zero, add_zero] at hcore
    rcases mul_eq_zero.1 (show (ρ - 1 / 3) * (ρ - 1 / 6) = 0 by linear_combination hcore) with
      e | e <;> rw [sub_eq_zero] at e
    · refine Or.inl ?_
      rw [← e, hρ, add_sub_cancel_left, Real.sqrt_sq h2]
    · refine Or.inr ⟨?_, ?_⟩
      · exact abs_le_of_sq_le_sq (by rw [← e]; nlinarith) (by norm_num)
      · rw [← e, hρ, add_sub_cancel_left, Real.sqrt_sq h2]
  · rintro (h | ⟨h6, h⟩)
    · have h' : c ^ 2 + q 2 ^ 2 = (1 / 3) ^ 2 := by
        rw [h, Real.sq_sqrt (by nlinarith [sq_abs c, abs_nonneg c])]; ring
      have : ρ = 1 / 3 := by rw [hρ', h', Real.sqrt_sq (by norm_num)]
      rw [this] at hcore
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    · have h' : c ^ 2 + q 2 ^ 2 = (1 / 6) ^ 2 := by
        rw [h, Real.sq_sqrt (by nlinarith [sq_abs c, abs_nonneg c])]; ring
      have : ρ = 1 / 6 := by rw [hρ', h', Real.sqrt_sq (by norm_num)]
      rw [this] at hcore
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- A point of `F_g` above the square is on a tube. -/
theorem exists_tube (hq : q ∈ standardSurface g) (h2 : q 2 ≠ 0) :
    ∃ i, coreDistSq g i q = (1 / 12) ^ 2 :=
  hq.2.2.2.resolve_left fun h => h2 h.1

/-- The image of a point of the square lies in the lower parts of the columns. -/
theorem lower_spec (hq : q ∈ standardSurface g) (h2 : q 2 = 0) :
    |lowerPoint g q 0| ≤ 1 ∧ 0 ≤ lowerPoint g q 1 ∧
      lowerPoint g q 1 ≤ columnMid g (lowerPoint g q 0) ∧
      0 ≤ profile g (lowerPoint g q) ∧ (profile g (lowerPoint g q) = 0 ↔ q 1 = 0) := by
  obtain ⟨hx, hy, hf, ht0, ht1⟩ := square_point hq h2
  obtain ⟨hu, hw0, hw1, hwt⟩ := grid_mem hx ht0 ht1
  simp only [lowerPoint, Surface.planePoint_zero, Surface.planePoint_one]
  set u := gridX (q 0) (squareHeight g q) with hu'
  set w := gridY (q 0) (squareHeight g q)
  obtain ⟨hM0, hM1, hm, hm0⟩ := columnMid_mem g u
  have hv0 : 0 ≤ columnMid g u - lowerSlope g u * w := by nlinarith
  have hv1 : columnMid g u - lowerSlope g u * w ≤ columnMid g u := by nlinarith
  have hgap : holeHalf g u ≤ |columnMid g u - lowerSlope g u * w - 2 * radius g| := by
    rcases hole_or g u with ⟨i, hi⟩ | h
    · have := (column_of_hole hi).1
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [(column_of_noHole h).1]; exact abs_nonneg _
  have hΦ := (profile_nonneg_iff (g := g) hv0 hu).2 ⟨hv1.trans hM1, hgap⟩
  refine ⟨hu, hv0, hv1, hΦ, ?_⟩
  rw [profile_eq_zero_iff hv0 hu hΦ]
  have hden : 0 < 1 - feet g (q 0) := by linarith [feet_le g (q 0)]
  have hfeet : squareHeight g q = 0 ↔ |q 1| = feet g (q 0) := by
    rw [squareHeight, div_eq_zero_iff, or_iff_left hden.ne', sub_eq_zero]
  have hu0 : squareHeight g q = 0 → u = q 0 := fun h => by simp [hu', gridX, h]
  constructor
  · intro h
    have hwz : w = 0 ∧ ((∀ i : Fin g, 1 / 3 ≤ |coord g i u|) ∨
        ∃ i : Fin g, |coord g i u| ≤ 1 / 6) := by
      rcases h with h | ⟨i, hi, h⟩
      · refine ⟨?_, ?_⟩
        · by_contra hw
          nlinarith [mul_pos hm0 (lt_of_le_of_ne hw0 (Ne.symm hw))]
        · rcases hole_or g u with hh | hh
          · exact Or.inr hh
          refine Or.inl fun i => le_of_not_gt fun hi => ?_
          have hT : 0 < arches g (1 / 3) u := by
            rw [arches_eq (i := i) (by norm_num) (by linarith)]
            exact Real.sqrt_pos.2 (by nlinarith [sq_abs (coord g i u), abs_nonneg (coord g i u)])
          have := (column_of_noHole hh).2.2
          nlinarith [mul_pos hT (upperSlope_pos (x := u) hi.le)]
      · refine ⟨?_, Or.inr ⟨i, hi⟩⟩
        have := (column_of_hole hi).1
        by_contra hw
        have := mul_pos hm0 (lt_of_le_of_ne hw0 (Ne.symm hw))
        rw [abs_sub_comm, abs_of_nonneg (by linarith [holeHalf_nonneg g u])] at h
        linarith
    obtain ⟨hw, hcol⟩ := hwz
    have ht := hwt.1 hw
    rw [hu0 ht] at hcol
    refine abs_eq_zero.1 ((hfeet.1 ht).trans ?_)
    rcases hcol with hcol | ⟨i, hi⟩
    · exact (eq_zero_of_far hcol).2.2
    · rw [feet_eq (i := i) (by linarith)]
      exact Real.sqrt_eq_zero'.2 (by nlinarith)
  · intro h
    rw [h, abs_zero] at hf
    have hf0 : feet g (q 0) = 0 := le_antisymm hf (feet_nonneg g _)
    have ht : squareHeight g q = 0 := hfeet.2 (by rw [h, abs_zero, hf0])
    rw [hwt.2 ht, mul_zero, sub_zero, hu0 ht]
    rcases near_or_far g (q 0) with ⟨i, hi⟩ | hfar
    · have h6 : |coord g i (q 0)| ≤ 1 / 6 := by
        rw [feet_eq (i := i) (by linarith), Real.sqrt_eq_zero'] at hf0
        by_contra h6
        nlinarith [mul_pos (sub_pos.2 (not_le.1 h6)) (sub_pos.2 hi)]
      refine Or.inr ⟨i, h6, ?_⟩
      rw [(column_of_hole h6).1, abs_sub_comm, sub_sub_cancel, abs_of_nonneg (holeHalf_nonneg g _)]
    · refine Or.inl ?_
      obtain ⟨hT, hS, -⟩ := eq_zero_of_far hfar
      rw [columnMid, columnDrop, holeHalf, hT, hS]; simp

/-- The image of a point above the square lies in the upper parts of the columns. -/
theorem upper_spec (hq : q ∈ standardSurface g) (h2 : q 2 ≠ 0) :
    |upperPoint g q 0| ≤ 1 ∧ columnMid g (q 0) < upperPoint g q 1 ∧
      0 ≤ profile g (upperPoint g q) ∧ (profile g (upperPoint g q) = 0 ↔ q 1 = 0) := by
  obtain ⟨i, hi⟩ := exists_tube hq h2
  have hz : 0 < q 2 := lt_of_le_of_ne hq.2.2.1 (Ne.symm h2)
  obtain ⟨hc, hS, hT, hy⟩ := tube_point hz.le hi
  simp only [upperPoint, Surface.planePoint_zero, Surface.planePoint_one]
  have hG := upperSlope_pos hc
  obtain ⟨hM0, hM1, -, -⟩ := columnMid_mem g (q 0)
  have hle : outer (q 0) - (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0) ≤ outer (q 0) := by
    nlinarith
  have hbound : columnMid g (q 0) <
      outer (q 0) - (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0) ∧
      holeHalf g (q 0) ≤
        |outer (q 0) - (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0) - 2 * radius g| ∧
      ((∃ j : Fin g, |coord g j (q 0)| ≤ 1 / 6 ∧
        |outer (q 0) - (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0) - 2 * radius g| =
          holeHalf g (q 0)) ↔ |coord g i (q 0)| ≤ 1 / 6 ∧ q 2 = arches g (1 / 6) (q 0)) := by
    have huniq : ∀ j : Fin g, |coord g j (q 0)| ≤ 1 / 6 → j = i := fun j hj => by
      by_contra hne
      linarith [one_le_abs_coord_add hne (q 0)]
    rcases le_or_gt |coord g i (q 0)| (1 / 6) with h6 | h6
    · obtain ⟨e1, e2⟩ := column_of_hole h6
      have hv : outer (q 0) - (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0) =
          2 * radius g + holeHalf g (q 0) + (q 2 - arches g (1 / 6) (q 0)) * upperSlope g (q 0) :=
        by linear_combination e2
      have h0 : 0 ≤ (q 2 - arches g (1 / 6) (q 0)) * upperSlope g (q 0) := by nlinarith
      have hs := holeHalf_nonneg g (q 0)
      refine ⟨?_, ?_, ?_⟩
      · rw [hv, e1]
        rcases eq_or_lt_of_le hs with e | e
        · have hS0 : arches g (1 / 6) (q 0) = 0 := by
            simpa [holeHalf, (show ((g : ℝ) + 1) ≠ 0 by positivity)] using e.symm
          rw [hS0, sub_zero]
          nlinarith [mul_pos hz hG]
        · linarith
      · rw [hv]; exact le_trans (by linarith) (le_abs_self _)
      · rw [hv, abs_of_nonneg (by linarith)]
        constructor
        · rintro ⟨-, -, h⟩
          refine ⟨h6, ?_⟩
          have : (q 2 - arches g (1 / 6) (q 0)) * upperSlope g (q 0) = 0 := by linarith
          simpa [sub_eq_zero, hG.ne'] using this
        · rintro ⟨-, h⟩
          exact ⟨i, h6, by rw [h]; ring⟩
    · have hno : ∀ j : Fin g, 1 / 6 ≤ |coord g j (q 0)| := fun j => le_of_not_gt fun hj => by
        rw [huniq j hj.le] at hj; linarith
      obtain ⟨e0, -, e2⟩ := column_of_noHole hno
      refine ⟨?_, ?_, ?_⟩
      · rw [e2]; nlinarith [mul_pos hz hG]
      · rw [e0]; exact abs_nonneg _
      · exact ⟨fun ⟨j, hj, _⟩ => absurd (huniq j hj ▸ hj) h6.not_ge,
          fun h => absurd h.1 h6.not_ge⟩
  obtain ⟨hlt, hgap, hzero⟩ := hbound
  have hv0 := hM0.trans hlt.le
  have hΦ := (profile_nonneg_iff (g := g) hv0 hq.1).2 ⟨hle, hgap⟩
  refine ⟨hq.1, hlt, hΦ, ?_⟩
  rw [profile_eq_zero_iff hv0 hq.1 hΦ, hy, hzero]
  refine or_congr_left ?_
  constructor
  · intro h
    have : (arches g (1 / 3) (q 0) - q 2) * upperSlope g (q 0) = 0 := by linarith
    have : arches g (1 / 3) (q 0) - q 2 = 0 := by simpa [hG.ne'] using this
    linarith
  · intro h; rw [h]; ring

theorem flatten_spec (hq : q ∈ standardSurface g) :
    |flatten g q 0| ≤ 1 ∧ 0 ≤ flatten g q 1 ∧
      0 ≤ profile g (flatten g q) ∧ (profile g (flatten g q) = 0 ↔ q 1 = 0) := by
  rw [flatten]
  split_ifs with h2
  · obtain ⟨a, b, -, c, d⟩ := lower_spec hq h2
    exact ⟨a, b, c, d⟩
  · obtain ⟨a, b, c, d⟩ := upper_spec hq h2
    exact ⟨a, (columnMid_mem g (q 0)).1.trans b.le, c, d⟩

/-- Two points of `F_g` with the same flattened point differ at most by the reflection. -/
theorem flatten_inj {q' : Space} (hq : q ∈ standardSurface g) (hq' : q' ∈ standardSurface g)
    (h : flatten g q = flatten g q') : q 0 = q' 0 ∧ |q 1| = |q' 1| ∧ q 2 = q' 2 := by
  by_cases h2 : q 2 = 0 <;> by_cases h2' : q' 2 = 0
  · simp only [flatten, if_pos h2, if_pos h2', lowerPoint] at h
    obtain ⟨hx, hy, hf, ht0, ht1⟩ := square_point hq h2
    obtain ⟨hx', hy', hf', ht0', ht1'⟩ := square_point hq' h2'
    have hu := congrArg (· 0) h
    have hv := congrArg (· 1) h
    simp only [Surface.planePoint_zero, Surface.planePoint_one] at hu hv
    rw [hu] at hv
    obtain ⟨e0, et⟩ := grid_inj hx ht0 ht1 hx' ht0' ht1' hu
      (mul_left_cancel₀ (columnMid_mem g _).2.2.2.ne' (sub_right_injective hv))
    refine ⟨e0, ?_, h2.trans h2'.symm⟩
    rw [squareHeight, squareHeight, e0,
      div_left_inj' (by linarith [feet_le g (q' 0)])] at et
    linarith
  · simp only [flatten, if_pos h2, if_neg h2'] at h
    have h1 := (lower_spec hq h2).2.2.1
    have h3 := (upper_spec hq' h2').2.1
    rw [h] at h1
    simp only [upperPoint, Surface.planePoint_zero] at h1
    exact absurd h3 h1.not_gt
  · simp only [flatten, if_neg h2, if_pos h2'] at h
    have h1 := (lower_spec hq' h2').2.2.1
    have h3 := (upper_spec hq h2).2.1
    rw [← h] at h1
    simp only [upperPoint, Surface.planePoint_zero] at h1
    exact absurd h3 h1.not_gt
  · simp only [flatten, if_neg h2, if_neg h2', upperPoint] at h
    have hx : q 0 = q' 0 := congrArg (· 0) h
    have hv := congrArg (· 1) h
    simp only [Surface.planePoint_one, hx] at hv
    obtain ⟨i, hi⟩ := exists_tube hq h2
    obtain ⟨j, hj⟩ := exists_tube hq' h2'
    have hc := (tube_point hq.2.2.1 hi).1
    have hc' := (tube_point hq'.2.2.1 hj).1
    rw [hx] at hc
    obtain rfl : i = j := by
      by_contra hne
      linarith [one_le_abs_coord_add hne (q' 0)]
    have hz : q 2 = q' 2 := by
      have := mul_right_cancel₀ (upperSlope_pos hc).ne' (sub_right_injective hv)
      linarith
    refine ⟨hx, ?_, hz⟩
    rw [coreDistSq, show handleCoord g i q = coord g i (q 0) from rfl, hx, hz] at hi
    rw [coreDistSq, show handleCoord g i q' = coord g i (q' 0) from rfl] at hj
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)

/-- Every point of the upper half of the holed disc is the image of a point of `F_g` with
non-negative second coordinate. -/
theorem exists_flatten {u v : ℝ} (hu : |u| ≤ 1) (hv : 0 ≤ v)
    (h : 0 ≤ profile g (Surface.planePoint u v)) :
    ∃ p ∈ standardSurface g, 0 ≤ p 1 ∧ flatten g p = Surface.planePoint u v := by
  obtain ⟨hv1, hgap⟩ := (profile_nonneg_iff hv hu).1 h
  obtain ⟨hM0, hM1, hm, hm0⟩ := columnMid_mem g u
  rcases le_or_gt v (columnMid g u) with hle | hgt
  · obtain ⟨x, t, hx, ht0, ht1, hgx, hgy⟩ := exists_grid hu
      (w := (columnMid g u - v) / lowerSlope g u) (div_nonneg (by linarith) hm0.le)
      ((div_le_iff₀ hm0).2 (by linarith))
    have hf := feet_le g x
    have hf0 := feet_nonneg g x
    set y := feet g x + t * (1 - feet g x)
    have hy0 : 0 ≤ y := add_nonneg hf0 (mul_nonneg ht0 (by linarith))
    have hy1 : y ≤ 1 := by nlinarith
    refine ⟨Surface.point₃ x y 0, ⟨hx, by simpa [abs_of_nonneg hy0] using hy1, le_rfl,
      Or.inl ⟨rfl, fun i => ?_⟩⟩, hy0, ?_⟩
    · rw [coreDistSq_of_eq_zero i (Surface.point₃_two _ _ _), Surface.point₃_zero,
        Surface.point₃_one]
      rcases le_or_gt |coord g i x| (1 / 2) with hi | hi
      · have h1 := feet_eq (i := i) hi
        rcases le_or_gt ((1 / 12) ^ 2) ((|coord g i x| - 1 / 4) ^ 2) with h2 | h2
        · nlinarith
        · have h3 : ((1 / 12) ^ 2 - (|coord g i x| - 1 / 4) ^ 2) ≤ y ^ 2 := by
            rw [← Real.sq_sqrt (sub_nonneg.2 h2.le), ← h1]
            exact pow_le_pow_left₀ hf0 (le_add_of_nonneg_right (mul_nonneg ht0 (by linarith))) 2
          linarith
      · nlinarith
    · have ht : squareHeight g (Surface.point₃ x y 0) = t := by
        rw [squareHeight, Surface.point₃_zero, Surface.point₃_one, abs_of_nonneg hy0]
        simp only [y]
        field_simp [(show (1 : ℝ) - feet g x ≠ 0 by linarith)]
        ring
      rw [flatten, if_pos (Surface.point₃_two _ _ _), lowerPoint, ht, Surface.point₃_zero, hgx, hgy,
        mul_div_cancel₀ _ hm0.ne', sub_sub_cancel]
  · obtain ⟨i, hi⟩ : ∃ i : Fin g, |coord g i u| < 1 / 3 :=
      (near_or_far g u).resolve_right fun hf => by
        obtain ⟨hT, hS, -⟩ := eq_zero_of_far hf
        rw [columnMid, columnDrop, holeHalf, hT, hS] at hgt
        simp only [zero_div, min_eq_right zero_le_one, mul_zero, add_zero, sub_zero] at hgt
        linarith
    have hG := upperSlope_pos (x := u) hi.le
    set c := coord g i u
    set z := arches g (1 / 3) u - (outer u - v) / upperSlope g u
    have hc2 : c ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
    have hzT : z ≤ √((1 / 3) ^ 2 - c ^ 2) := by
      rw [← arches_eq (i := i) (by norm_num) (by linarith)]
      exact sub_le_self _ (div_nonneg (by linarith) hG.le)
    have hzS : arches g (1 / 6) u ≤ z ∧ 0 < z := by
      rcases hole_or g u with ⟨j, hj⟩ | hno
      · obtain ⟨e1, e2⟩ := column_of_hole hj
        have hv2 : 2 * radius g + holeHalf g u ≤ v := by
          rcases le_abs'.1 hgap with h | h <;> linarith
        have h1 : arches g (1 / 6) u ≤ z := by
          rw [le_sub_comm, div_le_iff₀ hG]; linarith
        rcases (arches_nonneg g (1 / 6) u).eq_or_lt with e | e
        · refine ⟨h1, ?_⟩
          rw [holeHalf, ← e, mul_zero, sub_zero] at e1
          rw [holeHalf, ← e, mul_zero, add_zero, sub_zero] at e2
          rw [sub_pos, div_lt_iff₀ hG]
          linarith
        · exact ⟨h1, e.trans_le h1⟩
      · obtain ⟨-, e1, e2⟩ := column_of_noHole hno
        have : 0 < z := by rw [sub_pos, div_lt_iff₀ hG]; linarith
        exact ⟨by rw [e1]; exact this.le, this⟩
    set ρ := √(c ^ 2 + z ^ 2)
    have hρ : ρ ^ 2 = c ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hρ2 : ρ ≤ 1 / 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by
      nlinarith [(Real.le_sqrt hzS.2.le (by linarith)).1 hzT]⟩
    have hρ1 : 1 / 6 ≤ ρ := Real.le_sqrt_of_sq_le (by
      have := hzS.1
      rw [arches_eq (i := i) (by norm_num) (by linarith)] at this
      linarith [(Real.sqrt_le_iff.1 this).2])
    have hy : 0 ≤ (1 / 12) ^ 2 - (ρ - 1 / 4) ^ 2 := by nlinarith
    have hy1 : √((1 / 12) ^ 2 - (ρ - 1 / 4) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith)
    refine ⟨Surface.point₃ u √((1 / 12) ^ 2 - (ρ - 1 / 4) ^ 2) z,
      ⟨hu, by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hy1, hzS.2.le,
        Or.inr ⟨i, ?_⟩⟩, Real.sqrt_nonneg _, ?_⟩
    · rw [coreDistSq, Surface.point₃_two, Surface.point₃_one, Real.sq_sqrt hy,
        show handleCoord g i (Surface.point₃ u √((1 / 12) ^ 2 - (ρ - 1 / 4) ^ 2) z) = c from rfl]
      exact add_sub_cancel _ _
    · rw [flatten, if_neg (by rw [Surface.point₃_two]; exact hzS.2.ne'), upperPoint,
        Surface.point₃_zero, Surface.point₃_two, sub_sub_cancel, div_mul_cancel₀ _ hG.ne',
        sub_sub_cancel]

/-- Flattening is continuous on `F_g`. -/
theorem continuousOn_flatten (g : ℕ) : ContinuousOn (flatten g) (standardSurface g) := by
  have hA : IsClosed {q : Space | q 2 = 0} := isClosed_eq (by fun_prop) continuous_const
  have hB : IsClosed (⋃ i : Fin g, {q : Space | coreDistSq g i q = (1 / 12) ^ 2}) :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_coreDistSq i) continuous_const
  have hcl : IsClosed (standardSurface g) := (isCompact_standardSurface g).isClosed
  have hsub : standardSurface g ⊆ (standardSurface g ∩ {q : Space | q 2 = 0}) ∪
      (standardSurface g ∩ ⋃ i : Fin g, {q : Space | coreDistSq g i q = (1 / 12) ^ 2}) := by
    intro p hp
    by_cases h : p 2 = 0
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, mem_iUnion.2 (exists_tube hp h)⟩
  refine ((ContinuousOn.union_of_isClosed ?_ ?_ (hcl.inter hA) (hcl.inter hB))).mono hsub
  · refine ContinuousOn.congr (Continuous.continuousOn ?_) fun p hp => if_pos hp.2
    have := continuous_feet g
    have := continuous_columnMid g
    have := continuous_lowerSlope g
    have ht : Continuous fun p : Space => squareHeight g p := by
      unfold squareHeight
      exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (by linarith [feet_le g (p 0)] : (0 : ℝ) < _).ne'
    unfold lowerPoint gridX gridY
    exact Surface.continuous_planePoint (by fun_prop) (by fun_prop)
  · refine ContinuousOn.congr (f := upperPoint g) (Continuous.continuousOn ?_) fun p hp => ?_
    · have := continuous_arches g (1 / 3)
      have := continuous_upperSlope g
      unfold upperPoint outer
      exact Surface.continuous_planePoint (by fun_prop) (by fun_prop)
    · rw [flatten]
      split_ifs with h2
      swap
      · rfl
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
      obtain ⟨hc, hS, hT, -⟩ := tube_point hp.1.2.2.1 hi
      have h6 : ∀ j : Fin g, 1 / 6 ≤ |coord g j (p 0)| := fun j => by
        rcases eq_or_ne j i with rfl | hne
        · rw [h2, arches_eq (i := j) (by norm_num) (by linarith)] at hS
          have := (Real.sqrt_le_iff.1 hS).2
          nlinarith [sq_abs (coord g j (p 0)), abs_nonneg (coord g j (p 0))]
        · linarith [one_le_abs_coord_add hne (p 0)]
      have ht : squareHeight g p = 0 := by
        rw [squareHeight, feet_eq (i := i) (by linarith), div_eq_zero_iff]
        refine Or.inl ?_
        have h1 := coreDistSq_of_eq_zero i h2
        rw [show coreDistSq g i p = (1 / 12) ^ 2 from hi] at h1
        rw [h1, add_sub_cancel_left, Real.sqrt_sq_eq_abs, sub_self]
      rw [lowerPoint, upperPoint, ht, h2, (show gridX (p 0) 0 = p 0 by simp [gridX]),
        (show gridY (p 0) 0 = 0 by simp [gridY]), mul_zero, sub_zero, sub_zero,
        (column_of_noHole h6).2.2]

/-- `F_g` is carried onto the part of the double over the upper half of the holed disc. -/
theorem nonempty_homeomorph_double (g : ℕ) :
    Nonempty (standardSurface g ≃ₜ
      {P : ↥(Surface.doubleSet (profile g)) | 0 ≤ (P : EuclideanSpace ℝ (Fin 3)) 1}) := by
  have : CompactSpace (standardSurface g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface g)
  have hmem : ∀ p : standardSurface g, toDouble g p ∈ Surface.doubleSet (profile g) ∧
      0 ≤ toDouble g p 1 := by
    intro p
    obtain ⟨-, h0, hΦ, -⟩ := flatten_spec p.2
    refine ⟨?_, by simpa [toDouble] using h0⟩
    simp only [Surface.doubleSet, mem_ofPred_eq, toDouble, Surface.point₃_zero, Surface.point₃_one,
      Surface.point₃_two]
    rw [show !₂[flatten g p 0, flatten g p 1] = flatten g p from Surface.planePoint_eta _]
    split_ifs <;> simp [Real.sq_sqrt hΦ]
  let f : standardSurface g →
      {P : ↥(Surface.doubleSet (profile g)) | 0 ≤ (P : EuclideanSpace ℝ (Fin 3)) 1} :=
    fun p => ⟨⟨toDouble g p, (hmem p).1⟩, (hmem p).2⟩
  have hΦc : Continuous (profile g) := Surface.continuous_roundProfile _ _
  have hfl : Continuous fun p : standardSurface g => flatten g p :=
    (continuousOn_flatten g).comp_continuous continuous_subtype_val Subtype.property
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hs : Continuous fun p : standardSurface g => √(profile g (flatten g p)) :=
      (hΦc.comp hfl).sqrt
    refine Surface.continuous_point₃ (by fun_prop) (by fun_prop)
      (Continuous.if_le hs hs.neg continuous_const (by fun_prop) fun p hp => ?_)
    rw [(flatten_spec p.2).2.2.2.2 hp.symm, Real.sqrt_zero, neg_zero]
  have hinj : Injective f := by
    intro p p' h
    have h' : toDouble g p = toDouble g p' := congrArg (fun P => ((P.1).1 : EuclideanSpace ℝ (Fin 3))) h
    have e : flatten g p = flatten g p' := by
      rw [← Surface.planePoint_eta (flatten g p), ← Surface.planePoint_eta (flatten g p')]
      have h0 := congrArg (· 0) h'
      have h1 := congrArg (· 1) h'
      simp only [toDouble, Surface.point₃_zero, Surface.point₃_one] at h0 h1
      rw [h0, h1]
    obtain ⟨e0, e1, e2⟩ := flatten_inj p.2 p'.2 e
    obtain ⟨-, -, hΦ, hz⟩ := flatten_spec p.2
    have h2 := congrArg (· 2) h'
    simp only [toDouble, Surface.point₃_two, ← e] at h2
    have ey : (p : Space) 1 = (p' : Space) 1 := by
      rcases eq_or_ne ((p : Space) 1) 0 with hy | hy
      · rw [hy, abs_zero] at e1
        rw [hy, abs_eq_zero.1 e1.symm]
      · have hpos : 0 < √(profile g (flatten g p)) :=
          Real.sqrt_pos.2 (lt_of_le_of_ne hΦ fun e => hy (hz.1 e.symm))
        rcases abs_eq_abs.1 e1 with ey | ey
        · exact ey
        · exfalso
          split_ifs at h2 with a b b
          · exact hy (by linarith)
          · linarith
          · linarith
          · exact hy (by linarith)
    refine Subtype.ext ?_
    rw [← Surface.point₃_eta (p : Space), ← Surface.point₃_eta (p' : Space), e0, ey, e2]
  have hsurj : Surjective f := by
    rintro ⟨⟨P, hP⟩, hP1⟩
    have hP2 : P 2 ^ 2 = profile g (Surface.planePoint (P 0) (P 1)) := hP
    have hΦ : 0 ≤ profile g (Surface.planePoint (P 0) (P 1)) := hP2 ▸ sq_nonneg _
    have hu : |P 0| ≤ 1 := by
      have hneg : ¬1 < ‖Surface.planePoint (P 0) (P 1)‖ := fun h => hΦ.not_gt
        ((Surface.roundProfile_neg_iff (fun _ => radius_pos g) norm_centre_add_radius_lt
          pairwise_radius_lt _).2 (Or.inl h))
      have := PiLp.norm_apply_le (Surface.planePoint (P 0) (P 1)) 0
      rw [Surface.planePoint_zero, Real.norm_eq_abs] at this
      linarith [not_lt.1 hneg]
    obtain ⟨q, hq, hq1, hqf⟩ := exists_flatten hu hP1 hΦ
    obtain ⟨-, -, -, hz⟩ := flatten_spec hq
    rw [hqf, ← hP2] at hz
    rcases le_or_gt 0 (P 2) with hs | hs
    · refine ⟨⟨q, hq⟩, Subtype.ext (Subtype.ext ?_)⟩
      show toDouble g q = P
      rw [toDouble, hqf, if_pos hq1, ← hP2, Real.sqrt_sq hs]
      exact Surface.point₃_eta P
    · have hq1' : 0 < q 1 := lt_of_le_of_ne hq1 fun e => hs.ne (pow_eq_zero_iff two_ne_zero |>.1
        (hz.2 e.symm))
      have hflip : Surface.point₃ (q 0) (-q 1) (q 2) ∈ standardSurface g := by
        simpa [standardSurface, coreDistSq, handleCoord, abs_neg] using hq
      have hfl' : flatten g (Surface.point₃ (q 0) (-q 1) (q 2)) = flatten g q := by
        simp [flatten, lowerPoint, upperPoint, squareHeight]
      refine ⟨⟨_, hflip⟩, Subtype.ext (Subtype.ext ?_)⟩
      show toDouble g (Surface.point₃ (q 0) (-q 1) (q 2)) = P
      rw [toDouble, hfl', hqf, if_neg (by simpa using hq1'), ← hP2, Real.sqrt_sq_eq_abs,
        abs_of_neg hs, neg_neg]
      exact Surface.point₃_eta P
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf⟩

/-- The radius of the plane disc parametrising the lower cap of the double. -/
def capBound (g : ℕ) : ℝ := √((1 + radius g) / (1 - radius g))

/-- The lower cap of the double of the holed disc is a disc. -/
theorem exists_isOpenEmbedding_cap (g : ℕ) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → ↥(Surface.doubleSet (profile g)), IsOpenEmbedding D ∧
      D '' ball 0 1 =
        {P : ↥(Surface.doubleSet (profile g)) | (P : EuclideanSpace ℝ (Fin 3)) 1 < 0} := by
  have hr := radius_pos g
  have hr1 : radius g < 1 := by
    rw [radius, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  set K := capBound g
  have hK2 : K ^ 2 = (1 + radius g) / (1 - radius g) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hK1 : 1 < K ^ 2 := by rw [hK2, one_lt_div (by linarith)]; linarith
  have hK : 0 < K := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  let P : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w => ∏ i, (‖w - centre g i‖ ^ 2 - radius g ^ 2)
  have hPc : Continuous P := by fun_prop
  have hP : ∀ u v : ℝ, v < radius g → 0 < P (Surface.planePoint u v) := fun u v hv =>
    Finset.prod_pos fun i _ => sub_pos.2 (pow_lt_pow_left₀ (by
      have := PiLp.norm_apply_le (Surface.planePoint u v - centre g i) 1
      rw [PiLp.sub_apply, Surface.planePoint_one, Real.norm_eq_abs,
        show centre g i 1 = 2 * radius g from Surface.planePoint_one _ _] at this
      have h2 := neg_le_abs (v - 2 * radius g)
      linarith) hr.le two_ne_zero)
  have hΦ : ∀ u v : ℝ, profile g (Surface.planePoint u v) =
      (1 - (u ^ 2 + v ^ 2)) * P (Surface.planePoint u v) := fun u v => by
    rw [profile, Surface.roundProfile, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Surface.planePoint_zero, Surface.planePoint_one]
  -- the plane is the disc of radius `K`, and that is the part below height `r` of the sphere
  let ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => (K / √(‖u‖ ^ 2 + (K ^ 2 - 1))) • u
  let η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => (√(K ^ 2 - 1) / √(K ^ 2 - ‖w‖ ^ 2)) • w
  have hden : ∀ u : EuclideanSpace ℝ (Fin 2), 0 < ‖u‖ ^ 2 + (K ^ 2 - 1) := fun u => by
    nlinarith [sq_nonneg ‖u‖]
  have hξn : ∀ u, ‖ξ u‖ ^ 2 = K ^ 2 * ‖u‖ ^ 2 / (‖u‖ ^ 2 + (K ^ 2 - 1)) := fun u => by
    simp only [ξ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (hden u).le]
    ring
  have hξlt : ∀ u, ‖ξ u‖ ^ 2 < K ^ 2 := fun u => by
    rw [hξn, div_lt_iff₀ (hden u)]; nlinarith
  have hξone : ∀ u, ‖ξ u‖ ^ 2 < 1 ↔ ‖u‖ ^ 2 < 1 := fun u => by
    rw [hξn, div_lt_one (hden u)]; constructor <;> intro h <;> nlinarith
  have hηξ : ∀ u, η (ξ u) = u := fun u => by
    have hd := hden u
    have e : K ^ 2 - ‖ξ u‖ ^ 2 = K ^ 2 * (K ^ 2 - 1) / (‖u‖ ^ 2 + (K ^ 2 - 1)) := by
      rw [hξn]; field_simp; ring
    simp only [η, e]
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) (by linarith)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hK.le]
    simp only [ξ, smul_smul]
    have := Real.sqrt_pos.2 hd
    have := Real.sqrt_pos.2 (sub_pos.2 hK1)
    rw [show √(K ^ 2 - 1) / (K * √(K ^ 2 - 1) / √(‖u‖ ^ 2 + (K ^ 2 - 1))) *
      (K / √(‖u‖ ^ 2 + (K ^ 2 - 1))) = 1 by field_simp, one_smul]
  have hξη : ∀ w, ‖w‖ ^ 2 < K ^ 2 → ξ (η w) = w := fun w hw => by
    have hd := sub_pos.2 hw
    have e : ‖η w‖ ^ 2 + (K ^ 2 - 1) = K ^ 2 * (K ^ 2 - 1) / (K ^ 2 - ‖w‖ ^ 2) := by
      simp only [η, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hd.le, Real.sq_sqrt (sub_nonneg.2 hK1.le)]
      field_simp
      ring
    simp only [ξ, e]
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) (by linarith)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hK.le]
    simp only [η, smul_smul]
    have := Real.sqrt_pos.2 hd
    have := Real.sqrt_pos.2 (sub_pos.2 hK1)
    rw [show K / (K * √(K ^ 2 - 1) / √(K ^ 2 - ‖w‖ ^ 2)) *
      (√(K ^ 2 - 1) / √(K ^ 2 - ‖w‖ ^ 2)) = 1 by field_simp, one_smul]
  let S : Set ↥(Surface.doubleSet (profile g)) :=
    {Q | (Q : EuclideanSpace ℝ (Fin 3)) 1 < radius g}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  -- stereographic projection from the top of the circle, the third coordinate rescaled
  let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => 2 * w 0 / (‖w‖ ^ 2 + 1)
  let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1)
  have hY : ∀ u, Y (ξ u) < radius g := fun u => by
    have := hξlt u
    rw [hK2, lt_div_iff₀ (by linarith)] at this
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hw0 : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  let D₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
    Surface.point₃ (X (ξ u)) (Y (ξ u))
      (2 * ξ u 1 / (‖ξ u‖ ^ 2 + 1) * √(P (Surface.planePoint (X (ξ u)) (Y (ξ u)))))
  have hD₀ : ∀ u, D₀ u ∈ Surface.doubleSet (profile g) := fun u => by
    show D₀ u 2 ^ 2 = profile g (Surface.planePoint (D₀ u 0) (D₀ u 1))
    simp only [D₀, Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
    rw [hΦ, mul_pow, Real.sq_sqrt (hP _ _ (hY u)).le]
    congr 1
    simp only [X, Y, hw0]
    field_simp
    ring
  have hu0 : ∀ u, D₀ u 1 = Y (ξ u) := fun u => rfl
  let D : EuclideanSpace ℝ (Fin 2) → S := fun u => ⟨⟨D₀ u, hD₀ u⟩, hY u⟩
  let E : S → EuclideanSpace ℝ (Fin 2) := fun Q =>
    η (Surface.planePoint ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1))
      ((Q.1 : EuclideanSpace ℝ (Fin 3)) 2 /
        √(P (Surface.planePoint ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0) ((Q.1 : EuclideanSpace ℝ (Fin 3)) 1)))
        / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1)))
  have hED : LeftInverse E D := fun u => by
    simp only [E, D, D₀, Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (hP _ _ (hY u))).ne']
    refine Eq.trans (congrArg η ?_) (hηξ u)
    rw [← Surface.planePoint_eta (ξ u)]
    congr 1 <;>
      · simp only [X, Y, Surface.planePoint_eta]
        field_simp
        ring
  have hnorm : ∀ Q : S, ∀ z : ℝ, z ^ 2 = 1 - ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) →
      ‖Surface.planePoint ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0 /
        (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1)) (z / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1))‖ ^ 2 =
      (1 + (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) := fun Q z hz => by
    have : (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 < radius g := Q.2
    have hne : 1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := by linarith
    rw [hw0, Surface.planePoint_zero, Surface.planePoint_one, div_pow, div_pow, ← add_div,
      div_eq_div_iff (pow_ne_zero 2 hne) hne, hz]
    ring
  have hz : ∀ Q : S, ((Q.1 : EuclideanSpace ℝ (Fin 3)) 2 /
      √(P (Surface.planePoint ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0)
        ((Q.1 : EuclideanSpace ℝ (Fin 3)) 1)))) ^ 2 =
      1 - ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) :=
    fun Q => by
      have h := hP ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0) _ Q.2
      have hQ : (Q.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = _ :=
        Q.1.2.trans (hΦ ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0) ((Q.1 : EuclideanSpace ℝ (Fin 3)) 1))
      rw [div_pow, Real.sq_sqrt h.le, hQ, mul_div_assoc, div_self h.ne', mul_one]
  have hlt : ∀ Q : S, ∀ y, y = (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 →
      (1 + y) / (1 - y) < K ^ 2 := fun Q y hy => by
    have : (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 < radius g := Q.2
    rw [hK2, div_lt_div_iff₀ (by linarith) (by linarith)]
    subst hy; nlinarith
  have hDE : RightInverse E D := fun Q => by
    have hy : (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 < radius g := Q.2
    have hn := hnorm Q _ (hz Q)
    have hne : 1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := by linarith
    have hone : (1 + (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1)
        + 1 = 2 / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) := by
      field_simp; ring
    have hsub : (1 + (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1)
        - 1 = 2 * (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) := by
      field_simp; ring
    have hξ := hξη _ (hn.trans_lt (hlt Q _ rfl))
    have hX : X (ξ (E Q)) = (Q.1 : EuclideanSpace ℝ (Fin 3)) 0 := by
      simp only [X, E, hξ, hn, hone, Surface.planePoint_zero]; field_simp
    have hYe : Y (ξ (E Q)) = (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp only [Y, E, hξ, hn, hone, hsub]; field_simp
    refine Subtype.ext (Subtype.ext ?_)
    conv_rhs => rw [← Surface.point₃_eta (Q.1 : EuclideanSpace ℝ (Fin 3))]
    simp only [D, D₀, hX, hYe]
    congr 1
    simp only [E, hξ, hn, hone, Surface.planePoint_one]
    have := Real.sqrt_pos.2 (hP ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0) _ Q.2)
    field_simp
  have hξc : Continuous ξ := by
    exact ((continuous_const (y := K)).div (g := fun u : EuclideanSpace ℝ (Fin 2) =>
      √(‖u‖ ^ 2 + (K ^ 2 - 1))) (by fun_prop) fun u => (Real.sqrt_pos.2 (hden u)).ne').smul
      continuous_id
  have hDc : Continuous D := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hX : Continuous fun u => X (ξ u) :=
      Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity
    have hYc : Continuous fun u => Y (ξ u) :=
      Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity
    exact Surface.continuous_point₃ hX hYc
      ((Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity).mul
        (hPc.comp (Surface.continuous_planePoint hX hYc)).sqrt)
  have hEc : Continuous E := by
    have hcoord : ∀ k, Continuous fun Q : S => (Q.1 : EuclideanSpace ℝ (Fin 3)) k := fun k => by
      fun_prop
    have hne : ∀ Q : S, (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 := fun Q => by
      have : (Q.1 : EuclideanSpace ℝ (Fin 3)) 1 < radius g := Q.2
      linarith
    have hw : Continuous fun Q : S => Surface.planePoint
        ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1))
        ((Q.1 : EuclideanSpace ℝ (Fin 3)) 2 /
          √(P (Surface.planePoint ((Q.1 : EuclideanSpace ℝ (Fin 3)) 0)
            ((Q.1 : EuclideanSpace ℝ (Fin 3)) 1))) / (1 - (Q.1 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      Surface.continuous_planePoint ((hcoord 0).div (continuous_const.sub (hcoord 1)) hne)
        (((hcoord 2).div (hPc.comp (Surface.continuous_planePoint (hcoord 0) (hcoord 1))).sqrt
          fun Q => (Real.sqrt_pos.2 (hP _ _ Q.2)).ne').div
          (continuous_const.sub (hcoord 1)) hne)
    refine ((continuous_const (y := √(K ^ 2 - 1))).div ?_ fun Q => ?_).smul hw
    · exact (continuous_const.sub (hw.norm.pow 2)).sqrt
    · exact (Real.sqrt_pos.2 (sub_pos.2 ((hnorm Q _ (hz Q)).trans_lt (hlt Q _ rfl)))).ne'
  let H : EuclideanSpace ℝ (Fin 2) ≃ₜ S :=
    { toFun := D, invFun := E, left_inv := hED, right_inv := hDE,
      continuous_toFun := hDc, continuous_invFun := hEc }
  refine ⟨fun u => (D u).1, hS.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding, ?_⟩
  have hball : ∀ u, u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ D₀ u 1 < 0 := fun u => by
    rw [mem_ball_zero_iff, hu0, div_lt_iff₀ (by positivity), zero_mul, sub_neg, hξone,
      pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  ext Q
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hball u).1 hu
  · intro hQ
    have hQS : (Q : EuclideanSpace ℝ (Fin 3)) 1 < radius g := lt_trans hQ hr
    refine ⟨E ⟨Q, hQS⟩, (hball _).2 ?_, congrArg Subtype.val (hDE ⟨Q, hQS⟩)⟩
    show ((D (E ⟨Q, hQS⟩)).1 : EuclideanSpace ℝ (Fin 3)) 1 < 0
    rw [hDE]
    exact hQ

end FiniteTypeFoundations.SurfaceDouble

namespace FiniteTypeFoundations

open SurfaceDouble in
/-- **The standard surface of genus `g` has type `(g, 1, 0)`.** -/
theorem isOfType_standardSurface (g : ℕ) : Surface.IsOfType (standardSurface g) g 1 0 := by
  obtain ⟨h⟩ : Nonempty (↥(Surface.doubleSet (profile g)) ≃ₜ ↥(Surface.standard g)) :=
    Surface.nonempty_homeomorph_doubleSet_roundProfile (centre g) (fun _ => radius g)
    (fun _ => radius_pos g) norm_centre_add_radius_lt pairwise_radius_lt
  obtain ⟨e⟩ := nonempty_homeomorph_double g
  obtain ⟨D, hD, hball⟩ := exists_isOpenEmbedding_cap g
  refine ⟨fun _ => h ∘ D, ∅, fun _ => h.isOpenEmbedding.comp hD,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨e.trans (h.image _ |>.trans (Homeomorph.setCongr ?_))⟩⟩
  rw [Finset.coe_empty, union_empty, iUnion_const, image_comp, hball, ← h.image_compl]
  congr 1
  ext P
  simp

end FiniteTypeFoundations

end
