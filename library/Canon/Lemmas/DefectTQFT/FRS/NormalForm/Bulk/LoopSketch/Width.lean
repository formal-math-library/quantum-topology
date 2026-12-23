/-
The width of a loop around the fragment of a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Shapes
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The width of a loop around a fragment

Below the field the two sides of a loop around a bulk insertion move apart, beside and above it
they run along a circle around the insertion, and above that they stand still until they end on
edges.

## Main definitions

* `DefectTQFT.FRS.loopWidth`: half the distance of the two sides.

## Main results

* `DefectTQFT.FRS.loopWidth_circle`: the sides lie on the circle of radius `31 / 10`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- `1` on `[11/10, 14/5]`, `0` outside `[1, 29/10]`. -/
def circleWeight (y : ℝ) : ℝ :=
  smoothStep 1 (11 / 10) y - smoothStep (14 / 5) (29 / 10) y

theorem contDiff_circleWeight : ContDiff ℝ ∞ circleWeight :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

theorem circleWeight_eq_zero {y : ℝ} (h : y ≤ 1 ∨ 29 / 10 ≤ y) : circleWeight y = 0 := by
  rcases h with h | h
  · rw [circleWeight, smoothStep_of_le (by norm_num) h,
      smoothStep_of_le (by norm_num) (by linarith), sub_self]
  · rw [circleWeight, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) h, sub_self]

theorem circleWeight_eq_one {y : ℝ} (h₁ : 11 / 10 ≤ y) (h₂ : y ≤ 14 / 5) : circleWeight y = 1 := by
  rw [circleWeight, smoothStep_of_ge (by norm_num) h₁, smoothStep_of_le (by norm_num) h₂, sub_zero]

theorem circleWeight_mem_Icc (y : ℝ) : circleWeight y ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt y (14 / 5) with h | h
  · rw [circleWeight, smoothStep_of_le (by norm_num) h, sub_zero]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [circleWeight, smoothStep_of_ge (by norm_num) (show (11 / 10 : ℝ) ≤ y by linarith)]
    exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- The square of the half width of the loop above its crossings. -/
theorem loopSquare_mem (y : ℝ) :
    861 / 100 - (y ^ 2 - 1) * circleWeight y ∈ Icc (6 / 5 : ℝ) (861 / 100) ∧
      (y ≤ 2 → 561 / 100 ≤ 861 / 100 - (y ^ 2 - 1) * circleWeight y) := by
  obtain ⟨h1, h2⟩ := circleWeight_mem_Icc y
  rcases le_or_gt y 1 with h | h
  · rw [circleWeight_eq_zero (Or.inl h)]
    norm_num
  rcases le_or_gt (29 / 10) y with h' | h'
  · rw [circleWeight_eq_zero (Or.inr h')]
    norm_num
  have hsq : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hsq' : y ^ 2 - 1 ≤ 741 / 100 := by nlinarith
  refine ⟨⟨by nlinarith [mul_le_of_le_one_right hsq h2], by nlinarith⟩, fun hy => ?_⟩
  have : y ^ 2 - 1 ≤ 3 := by nlinarith
  nlinarith [mul_le_of_le_one_right hsq h2]

/-- Half the distance of the two sides of the loop: `1 / 10` at the pair, then wide, along the
circle of radius `31 / 10`, and `2` at the edges. -/
def loopWidth (y : ℝ) : ℝ :=
  1 / 10 + (√(861 / 100 - (y ^ 2 - 1) * circleWeight y) - 1 / 10) *
      smoothStep (1 - 28 / 5 * chartEps) (1 - 26 / 5 * chartEps) y +
    (2 - √(861 / 100 - (y ^ 2 - 1) * circleWeight y)) * smoothStep (13 / 5) (14 / 5) y

theorem contDiff_loopWidth : ContDiff ℝ ∞ loopWidth := by
  have h : ContDiff ℝ ∞ fun y => √(861 / 100 - (y ^ 2 - 1) * circleWeight y) :=
    (contDiff_const.sub (((contDiff_id.pow 2).sub contDiff_const).mul
      contDiff_circleWeight)).sqrt fun y => by
      simp only [id_eq]
      linarith [(loopSquare_mem y).1.1]
  exact (contDiff_const.add ((h.sub contDiff_const).mul (contDiff_smoothStep _ _))).add
    ((contDiff_const.sub h).mul (contDiff_smoothStep _ _))

theorem loopWidth_of_le {y : ℝ} (h : y ≤ 1 - 28 / 5 * chartEps) : loopWidth y = 1 / 10 := by
  have := chartEps_pos
  rw [loopWidth, smoothStep_of_le (by linarith) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- Above the crossings the width is blended from the circle to `2`. -/
theorem loopWidth_eq {y : ℝ} (h : 1 - 26 / 5 * chartEps ≤ y) :
    loopWidth y = √(861 / 100 - (y ^ 2 - 1) * circleWeight y) +
      (2 - √(861 / 100 - (y ^ 2 - 1) * circleWeight y)) * smoothStep (13 / 5) (14 / 5) y := by
  rw [loopWidth, smoothStep_of_ge (by linarith [chartEps_pos]) h]
  ring

theorem loopWidth_of_band {y : ℝ} (h₁ : 1 - 26 / 5 * chartEps ≤ y) (h₂ : y ≤ 1) :
    loopWidth y = √(861 / 100) := by
  rw [loopWidth_eq h₁, circleWeight_eq_zero (Or.inl h₂),
    smoothStep_of_le (by norm_num) (by linarith)]
  simp

/-- **The sides of the loop lie on a circle around the insertion.** -/
theorem loopWidth_circle {y : ℝ} (h₁ : 11 / 10 ≤ y) (h₂ : y ≤ 13 / 5) :
    loopWidth y = √((31 / 10) ^ 2 - y ^ 2) := by
  rw [loopWidth_eq (by linarith [chartEps_pos]), circleWeight_eq_one h₁ (by linarith),
    smoothStep_of_le (by norm_num) h₂, mul_zero, add_zero]
  norm_num
  ring_nf

theorem loopWidth_of_ge {y : ℝ} (h : 14 / 5 ≤ y) : loopWidth y = 2 := by
  rw [loopWidth_eq (by linarith [chartEps_pos]), smoothStep_of_ge (by norm_num) h]
  ring

theorem loopWidth_mem (y : ℝ) : loopWidth y ∈ Icc (1 / 10 : ℝ) (59 / 20) := by
  obtain ⟨⟨q1, q2⟩, -⟩ := loopSquare_mem y
  have hA : (109 / 100 : ℝ) ≤ √(861 / 100 - (y ^ 2 - 1) * circleWeight y) :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hB : √(861 / 100 - (y ^ 2 - 1) * circleWeight y) ≤ 59 / 20 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  rcases le_or_gt y (1 - 26 / 5 * chartEps) with h | h
  · rw [loopWidth, smoothStep_of_le (x := y) (by norm_num : (13 / 5 : ℝ) < 14 / 5)
      (by linarith [chartEps_pos]), mul_zero, add_zero]
    set s := smoothStep (1 - 28 / 5 * chartEps) (1 - 26 / 5 * chartEps) y
    have h0 : 0 ≤ s := smoothTransition.nonneg _
    have h1 : s ≤ 1 := smoothTransition.le_one _
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [loopWidth_eq h.le]
    set s := smoothStep (13 / 5) (14 / 5) y
    have h0 : 0 ≤ s := smoothTransition.nonneg _
    have h1 : s ≤ 1 := smoothTransition.le_one _
    exact ⟨by nlinarith, by nlinarith⟩

/-- Above the crossings the loop is wide, and wider next to the field. -/
theorem loopWidth_ge {y : ℝ} (h : 1 - 26 / 5 * chartEps ≤ y) :
    109 / 100 ≤ loopWidth y ∧ (y ≤ 2 → 23 / 10 ≤ loopWidth y) := by
  obtain ⟨⟨q1, -⟩, q2⟩ := loopSquare_mem y
  refine ⟨?_, fun hy => ?_⟩
  · have hA : (109 / 100 : ℝ) ≤ √(861 / 100 - (y ^ 2 - 1) * circleWeight y) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith)
    rw [loopWidth_eq h]
    set s := smoothStep (13 / 5) (14 / 5) y
    have h0 : 0 ≤ s := smoothTransition.nonneg _
    have h1 : s ≤ 1 := smoothTransition.le_one _
    nlinarith
  · rw [loopWidth_eq h, smoothStep_of_le (by norm_num) (by linarith), mul_zero, add_zero]
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith [q2 hy])

end DefectTQFT.FRS

end
