/-
The two bends of the middle line at a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelShape

/-!
# The two bends

In the chart around a field the middle line is bent below the field to the far right.  An isotopy
of the slice pushes the bend down, below the insertion, where the disc of the insertion does not
meet it.

## Main definitions

* `DefectTQFT.FRS.chartBend`: the bend as the chart shows it.
* `DefectTQFT.FRS.slitBend`: the bend pushed down.
-/

open Set Real

noncomputable section

namespace DefectTQFT.FRS

/-- The bent line of the sketch, read in a frame. -/
def chartBend (y : ℝ) : ℝ :=
  (warp (intoPath y, y)).1

/-- The bend pushed below the insertion. -/
def slitBend (y : ℝ) : ℝ :=
  2 + 26 / 5 * smoothStep (-8) (-6) y

theorem warpWeight_intoPath {y : ℝ} (h : intoPath y ≤ 13 / 5) : warpWeight (intoPath y) = 0 := by
  obtain ⟨h2, -⟩ := intoPath_mem y
  exact (weights_of_far (le_abs.2 (Or.inl (by linarith)))
    (le_abs.2 (Or.inr (by linarith)))).1

theorem chartBend_of_le {y : ℝ} (h : y ≤ 1 - 29 / 5 * chartEps) : chartBend y = 2 := by
  show intoPath y + warpGain y * warpWeight (intoPath y) = 2
  rw [warpWeight_intoPath (by rw [intoPath_of_le h]; norm_num), intoPath_of_le h]
  ring

theorem chartBend_of_ge {y : ℝ} (h : 1 - 53 / 10 * chartEps ≤ y) : chartBend y = 36 / 5 := by
  show intoPath y + warpGain y * warpWeight (intoPath y) = 36 / 5
  rw [intoPath_of_ge h,
    (weights_of_far (le_abs.2 (Or.inl (by norm_num))) (le_abs.2 (Or.inl (by norm_num)))).1]
  ring

theorem isBend_chartBend : IsBend chartBend where
  contDiff := (contDiff_warp.comp (contDiff_intoPath.prodMk contDiff_id)).fst
  mem y := by
    obtain ⟨h2, h72⟩ := intoPath_mem y
    rcases le_or_gt (1 - 53 / 10 * chartEps) y with h | h
    · rw [chartBend_of_ge h]
      norm_num
    have hw : warpWeight (intoPath y) ∈ Icc (0 : ℝ) 4 := by
      obtain ⟨a0, a1⟩ := plateau_mem_Icc 1 (intoPath y)
      obtain ⟨b0, b1⟩ := plateau_mem_Icc 3 (intoPath y)
      simp only [warpWeight, mem_Icc]
      constructor <;> linarith
    obtain ⟨g1, g2⟩ := warpGain_mem (y := y) (by linarith [chartEps_pos])
    show intoPath y + warpGain y * warpWeight (intoPath y) ∈ _
    refine ⟨?_, by nlinarith [mul_nonpos_of_nonpos_of_nonneg g2 hw.1]⟩
    rcases le_or_gt (intoPath y) (13 / 5) with hs | hs
    · rw [warpWeight_intoPath hs]
      linarith
    · rcases le_or_gt y (1 - 8 * chartEps) with hy | hy
      · rw [warpGain_eq_zero (Or.inl hy)]
        linarith
      · nlinarith [hw.1, hw.2, chartEps_le]
  high _ := chartBend_of_ge

theorem slitBend_of_le {y : ℝ} (h : y ≤ -8) : slitBend y = 2 := by
  rw [slitBend, smoothStep_of_le (by norm_num) h]
  ring

theorem slitBend_of_ge {y : ℝ} (h : -6 ≤ y) : slitBend y = 36 / 5 := by
  rw [slitBend, smoothStep_of_ge (by norm_num) h]
  ring

theorem isBend_slitBend : IsBend slitBend where
  contDiff := contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))
  mem y := by
    have h0 : 0 ≤ smoothStep (-8) (-6) y := smoothTransition.nonneg _
    have h1 : smoothStep (-8) (-6) y ≤ 1 := smoothTransition.le_one _
    simp only [slitBend, mem_Icc]
    constructor <;> linarith
  high y h := slitBend_of_ge (by linarith [chartEps_le])

end DefectTQFT.FRS
