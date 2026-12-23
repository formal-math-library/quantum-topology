/-
The fans of the pairing at the heights of the tilted drawing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.LowerCurves

/-!
# The fans in the tilted drawing

For a small tilt the height differs from the ordinate only where neither fan acts, so one weight
of the places on the coupons serves for every strand at a height.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.fan`: the weight of the places on the coupons at a height.

## Main results

* `SkeinStructure.GraphBasis.Pairing.fan_lowerLegHeight`, `fan_upperLegHeight`, `fan_hookHeight`.
* `SkeinStructure.GraphBasis.Pairing.abs_hookHeight_sub_le`: the shift of a hook.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable (G : ℕ)

/-- The weight of the places on the coupons at a height: that of either fan. -/
def fan (y : ℝ) : ℝ := lowerFan y + upperFan G y

/-- Well below the upper coupon only the lower fan acts. -/
theorem fan_of_le {y : ℝ} (h : y ≤ 15 / 16 * upperLevel G) : fan G y = lowerFan y := by
  rw [fan, upperFan_of_le G h, add_zero]

/-- Well above the lower coupon only the upper fan acts. -/
theorem fan_of_ge {y : ℝ} (h : -(5 / 4) ≤ y) : fan G y = upperFan G y := by
  rw [fan, lowerFan_of_ge h, zero_add]

/-- Between the fans neither acts. -/
theorem fan_eq_zero {y : ℝ} (h : -(5 / 4) ≤ y) (h' : y ≤ 15 / 16 * upperLevel G) : fan G y = 0 := by
  rw [fan_of_ge G h, upperFan_of_le G h']

/-- The weight is between zero and one. -/
theorem fan_mem (y : ℝ) : fan G y ∈ Icc (0 : ℝ) 1 := by
  rcases le_total y 0 with h | h
  · rw [fan_of_le G (h.trans (mul_nonneg (by norm_num) (upperLevel_pos G).le)), lowerFan]
    constructor <;> linarith [smoothStep_nonneg (-(3 / 2)) (-(5 / 4)) y,
      smoothStep_le_one (-(3 / 2)) (-(5 / 4)) y]
  · rw [fan_of_ge G (by linarith)]
    exact upperFan_mem G y

/-- Near the coupon a hook is in the plane. -/
theorem hookDepth_eq_zero {j : ℕ} {s : ℝ} (h : 7 / 8 * upperLevel G ≤ hookOrdinate G j s) :
    hookDepth G j s = 0 := by
  rw [hookDepth, smoothStep_of_ge (by linarith [upperLevel_pos G]) h]
  ring

/-- A hook is within two of the plane. -/
theorem abs_hookDepth_le (j : ℕ) (s : ℝ) : |hookDepth G j s| ≤ 2 := by
  have hq : |(2 * s - 1) / √((2 * s - 1) ^ 2 + hookWidth G ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h0 := smoothStep_nonneg (3 / 4 * upperLevel G) (7 / 8 * upperLevel G) (hookOrdinate G j s)
  have h1 := smoothStep_le_one (3 / 4 * upperLevel G) (7 / 8 * upperLevel G) (hookOrdinate G j s)
  rw [hookDepth, abs_mul, abs_neg, abs_mul, abs_two]
  calc _ ≤ (2 : ℝ) * 1 * 1 := by
        gcongr
        rw [abs_le]
        constructor <;> linarith
    _ = 2 := by norm_num

variable {G} {c : ℝ}

/-- Twice a small tilt is less than `1 / (400 (G + 1))`. -/
theorem IsSmallTilt.lt_small (hc : IsSmallTilt G c) : 2 * c < 1 / (400 * ((G : ℝ) + 1)) := by
  have h : 2 * (c * (1 + sheetHeight G)) < 2 * (1 / (800 * ((G : ℝ) + 1))) :=
    mul_lt_mul_of_pos_left hc.shift two_pos
  have e : 2 * (1 / (800 * ((G : ℝ) + 1))) = 1 / (400 * ((G : ℝ) + 1)) := by
    field_simp
    norm_num
  nlinarith [mul_pos hc.pos (sheetHeight_pos G)]

/-- A small tilt is less than `1/800`. -/
theorem IsSmallTilt.two_mul_lt (hc : IsSmallTilt G c) : 2 * c < 1 / 400 :=
  hc.lt_small.trans_le (one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) G]))

/-- The tilt moves a point of a hook by at most twice itself. -/
theorem abs_hookHeight_sub_le (hc : IsSmallTilt G c) (j : ℕ) (s : ℝ) :
    |hookHeight G c j s - hookOrdinate G j s| ≤ 2 * c := by
  rw [hookHeight, add_sub_cancel_left, abs_mul, abs_of_pos hc.pos]
  nlinarith [abs_hookDepth_le G j s, hc.pos]

/-- At the height of a point of a hook the fan is that at its ordinate. -/
theorem fan_hookHeight (hc : IsSmallTilt G c) (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fan G (hookHeight G c j s) = upperFan G (hookOrdinate G j s) := by
  have hY := four_le_upperLevel G
  obtain ⟨h0, -⟩ := hookOrdinate_mem G j hs
  obtain ⟨ha, hb⟩ := abs_le.1 (abs_hookHeight_sub_le hc (j : ℕ) s)
  have := hc.two_mul_lt
  rw [fan_of_ge G (by linarith)]
  rcases le_or_gt (7 / 8 * upperLevel G) (hookOrdinate G j s) with h | h
  · rw [hookHeight, hookDepth_eq_zero G h, mul_zero, add_zero]
  · rw [upperFan_of_le G (by linarith), upperFan_of_le G (by linarith)]

/-- At the height of a point of a lower leg the fan is that at its ordinate. -/
theorem fan_lowerLegHeight (hc : IsSmallTilt G c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fan G (lowerLegHeight G c s) = lowerFan (lowerLegOrdinate s) := by
  have hY := four_le_upperLevel G
  have hH := sheetHeight_le_one G
  have hc1 := hc.two_mul_lt
  obtain ⟨h0, h1⟩ := lowerLegOrdinate_mem hs
  obtain ⟨⟨hd0, hd1⟩, -⟩ := lowerLegDepth_mem (G := G) hs
  have hd : c * lowerLegDepth G s ≤ c * 1 :=
    mul_le_mul_of_nonneg_left (hd1.trans hH) hc.pos.le
  rw [fan_of_le G (by rw [lowerLegHeight]; linarith)]
  rcases le_or_gt s (1 / 4) with h | h
  · rw [lowerLegHeight, lowerLegDepth, smoothStep_of_le (by norm_num) h]
    simp
  · have : 0 ≤ c * lowerLegDepth G s := mul_nonneg hc.pos.le hd0
    have : -(5 / 4) ≤ lowerLegOrdinate s := by
      have h2 := smoothStep_nonneg (1 / 2) (3 / 4) s
      have h3 := smoothStep_le_one (1 / 2) (3 / 4) s
      rw [lowerLegOrdinate]
      nlinarith [hs.2]
    rw [lowerFan_of_ge (by rw [lowerLegHeight]; linarith), lowerFan_of_ge (by linarith)]

/-- At the height of a point of an upper leg the fan is that at its ordinate. -/
theorem fan_upperLegHeight (hc : IsSmallTilt G c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fan G (upperLegHeight G c s) = upperFan G (upperLegOrdinate G s) := by
  have hY := four_le_upperLevel G
  have hc1 := hc.two_mul_lt
  obtain ⟨h0, -⟩ := upperLegOrdinate_mem G hs
  obtain ⟨hd0, hd1⟩ := upperLegDepth_mem G hs
  have : 0 ≤ c * upperLegDepth G s := mul_nonneg hc.pos.le hd0
  have : c * upperLegDepth G s ≤ c * 2 := mul_le_mul_of_nonneg_left hd1 hc.pos.le
  rw [fan_of_ge G (by rw [upperLegHeight]; linarith), upperLegHeight]
  rcases le_or_gt (7 / 8) s with h | h
  · rw [upperLegDepth, smoothStep_of_ge (by norm_num) h]
    simp
  · have : upperLegOrdinate G s ≤ 7 / 8 * upperLevel G := by
      have h1 := smoothStep_nonneg (1 / 8) (1 / 4) s
      have h2 := smoothStep_le_one (1 / 8) (1 / 4) s
      have : s * smoothStep (1 / 8) (1 / 4) s ≤ 7 / 8 :=
        (mul_le_of_le_one_right hs.1 h2).trans h.le
      rw [upperLegOrdinate, mul_comm (7 / 8 : ℝ)]
      exact mul_le_mul_of_nonneg_left this (by linarith)
    rw [upperFan_of_le G (by linarith), upperFan_of_le G (by linarith)]

end SkeinStructure.GraphBasis.Pairing

end
