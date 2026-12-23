import Canon.Lemmas.DefectTQFT.Gray.Drawing.Blocks
import Canon.Lemmas.DefectTQFT.Gray.Drawing.CompCell
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Whisker
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# Two bands along the first axis

A cell of the sequences of a Gray product is drawn in two bands across the surfaces, one for each
factor, with a family of maps separating the surfaces of the two words into the bands.

## Main definitions and results

* `DefectTQFT.Bands`: two bands in an interval with their separating maps.
* `DefectTQFT.exists_blockBands`: the bands of two blocks along the first axis.
-/

noncomputable section

open Function Set

namespace DefectTQFT

universe u

/-- Maps separating words of all lengths into the bands from `c₁` of width `w₁` and from `c₂` of
width `w₂` within `[lo, hi]`, and a height between the bands. -/
structure Bands where
  /-- The lower end. -/
  lo : ℝ
  /-- The upper end. -/
  hi : ℝ
  /-- The lower end of the back band. -/
  c₂ : ℝ
  /-- The width of the back band. -/
  w₂ : ℝ
  /-- The height between the bands. -/
  mid : ℝ
  /-- The lower end of the front band. -/
  c₁ : ℝ
  /-- The width of the front band. -/
  w₁ : ℝ
  /-- The separating map of words with `n₁` and `n₂` letters. -/
  split : ℕ → ℕ → ℝ → ℝ
  lo_le : lo ≤ c₂
  le_mid : c₂ + w₂ ≤ mid
  mid_le : mid ≤ c₁
  le_hi : c₁ + w₁ ≤ hi
  pos₁ : 0 < w₁
  pos₂ : 0 < w₂
  isSplit : ∀ n₁ n₂, IsSplit n₁ n₂ lo hi c₁ w₁ c₂ w₂ (split n₁ n₂)

/-- Bands of two blocks along the first axis. -/
theorem exists_blockBands : ∃ B : Bands, B.lo = -1 / 2 ∧ B.hi = 7 / 2 ∧ B.c₁ = 2 ∧ B.w₁ = 1 ∧
    B.c₂ = 0 ∧ B.w₂ = 1 ∧ B.mid = 3 / 2 := by
  choose J hJ using fun n₁ n₂ : ℕ => exists_isSplit (lo := -1 / 2) (hi := 7 / 2) (c₁ := 2)
    (w₁ := 1) (c₂ := 0) (w₂ := 1) n₁ n₂ (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
  exact ⟨⟨-1 / 2, 7 / 2, 0, 1, 3 / 2, 2, 1, J, by norm_num, by norm_num, by norm_num, by norm_num,
    one_pos, one_pos, hJ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DefectTQFT

end
