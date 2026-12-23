/-
The quadrants of the four marked points of a crossing.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing

/-!
# The four marked points of a crossing

The four marked points on a circle lie in the four quadrants, counterclockwise from the one in which
both coordinates are negative.
-/

namespace RefinedNotions

/-- The marked points of a crossing on the right. -/
theorem re_markedPoint_four_pos_iff (i : Fin 4) : 0 < (markedPoint 4 i).re ↔ i = 1 ∨ i = 2 := by
  have hne : markedPoint 4 i ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_markedPoint]; exact one_ne_zero)
  have h := Complex.abs_arg_lt_pi_div_two_iff (z := markedPoint 4 i)
  rw [or_iff_left hne, arg_markedPoint, abs_lt] at h
  have hπ := Real.pi_pos
  rw [← h]
  fin_cases i
  · exact iff_of_false (fun h => by norm_num at h; linarith) (by decide)
  · exact iff_of_true (by norm_num; constructor <;> linarith) (by decide)
  · exact iff_of_true (by norm_num; constructor <;> linarith) (by decide)
  · exact iff_of_false (fun h => by norm_num at h; linarith) (by decide)

/-- The marked points of a crossing in the upper half. -/
theorem im_markedPoint_four_pos_iff (i : Fin 4) : 0 < (markedPoint 4 i).im ↔ i = 2 ∨ i = 3 := by
  have hπ := Real.pi_pos
  have h : (markedPoint 4 i).im = Real.sin (((2 * i + 1) / 4 - 1) * Real.pi) := by
    rw [markedPoint, Complex.exp_ofReal_mul_I_im]
    norm_num
  rw [h]
  fin_cases i
  · exact iff_of_false (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by norm_num; linarith)
      (by norm_num; linarith)).not_gt (by decide)
  · exact iff_of_false (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by norm_num; linarith)
      (by norm_num; linarith)).not_gt (by decide)
  · exact iff_of_true (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith)
      (by norm_num; linarith)) (by decide)
  · exact iff_of_true (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith)
      (by norm_num; linarith)) (by decide)

end RefinedNotions
