/-
Staircases of time with plateaus at the points of a grid.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Schedules of time

A smooth staircase over the grid of step `1 / N` rests near every point of the grid and is the
identity on a middle stretch of every cell.  A tent rises by one step over one cell and falls by it
over the next one, so the staircase lessened by a tent is level during the first cell and catches
up during the second.

## Main definitions

* `FloerLinks.EventValues.gridStep`, `FloerLinks.EventValues.stair`,
  `FloerLinks.EventValues.tent`.
-/

noncomputable section

open Set Finset
open scoped ContDiff

namespace FloerLinks.EventValues

/-- A smooth step from nought to one with plateaus at both ends, the identity in the middle. -/
def gridStep (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - 1 / 8) * 4) * (u + Real.smoothTransition ((u - 3 / 4) * 8) * (1 - u))

theorem contDiff_gridStep : ContDiff ℝ ∞ gridStep :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
    (contDiff_id.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul (contDiff_const.sub contDiff_id)))

theorem gridStep_of_le {u : ℝ} (h : u ≤ 1 / 8) : gridStep u = 0 := by
  rw [gridStep, Real.smoothTransition.zero_of_nonpos (show (u - 1 / 8) * 4 ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by norm_num)),
    zero_mul]

theorem gridStep_of_ge {u : ℝ} (h : 7 / 8 ≤ u) : gridStep u = 1 := by
  rw [gridStep, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem gridStep_mem (u : ℝ) : gridStep u ∈ Icc (0 : ℝ) 1 := by
  by_cases h : u ≤ 1 / 8
  · simp [gridStep_of_le h]
  by_cases h' : 7 / 8 ≤ u
  · simp [gridStep_of_ge h']
  push Not at h h'
  have a0 := Real.smoothTransition.nonneg ((u - 1 / 8) * 4)
  have a1 := Real.smoothTransition.le_one ((u - 1 / 8) * 4)
  have b0 := Real.smoothTransition.nonneg ((u - 3 / 4) * 8)
  have b1 := Real.smoothTransition.le_one ((u - 3 / 4) * 8)
  refine ⟨mul_nonneg a0 (by nlinarith), mul_le_one₀ a1 (by nlinarith) (by nlinarith)⟩

theorem gridStep_eq {u : ℝ} (h : 3 / 8 ≤ u) (h' : u ≤ 3 / 4) : gridStep u = u := by
  rw [gridStep, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h') (by norm_num))]
  ring

theorem gridStep_le_self {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 3 / 4) : gridStep u ≤ u := by
  rw [gridStep, Real.smoothTransition.zero_of_nonpos (show (u - 3 / 4) * 8 ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h') (by norm_num))]
  simpa using mul_le_of_le_one_left h (Real.smoothTransition.le_one ((u - 1 / 8) * 4))

theorem self_le_gridStep {u : ℝ} (h : 3 / 8 ≤ u) (h' : u ≤ 1) : u ≤ gridStep u := by
  rw [gridStep, Real.smoothTransition.one_of_one_le (show 1 ≤ (u - 1 / 8) * 4 by linarith)]
  have := Real.smoothTransition.nonneg ((u - 3 / 4) * 8)
  nlinarith

variable {N : ℕ}

/-- The staircase over the grid of step `1 / N`. -/
def stair (N : ℕ) (τ : ℝ) : ℝ := (∑ j ∈ range N, gridStep (τ * N - j)) / N

/-- The tent over the cells `i` and `i + 1`. -/
def tent (N i : ℕ) (τ : ℝ) : ℝ := (gridStep (τ * N - i) - gridStep (τ * N - i - 1)) / N

theorem contDiff_stair : ContDiff ℝ ∞ (stair N) :=
  (ContDiff.sum fun _ _ =>
    contDiff_gridStep.comp ((contDiff_id.mul contDiff_const).sub contDiff_const)).div_const _

theorem contDiff_tent (i : ℕ) : ContDiff ℝ ∞ (tent N i) :=
  ((contDiff_gridStep.comp ((contDiff_id.mul contDiff_const).sub contDiff_const)).sub
    (contDiff_gridStep.comp
      (((contDiff_id.mul contDiff_const).sub contDiff_const).sub contDiff_const))).div_const _

/-- A time of the unit interval lies in a cell. -/
theorem exists_cell (hN : 0 < N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ j < N, τ * N - j ∈ Icc (0 : ℝ) 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h0 : 0 ≤ τ * N := mul_nonneg hτ.1 hN'.le
  rcases (mul_le_of_le_one_left hN'.le hτ.2).eq_or_lt with h | h
  · refine ⟨N - 1, Nat.sub_lt hN one_pos, ?_⟩
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN.ne'), h]
    simp
  · refine ⟨⌊τ * N⌋₊, (Nat.floor_lt h0).2 h, ?_⟩
    constructor <;> linarith [Nat.floor_le h0, Nat.lt_floor_add_one (τ * N)]

/-- The staircase in a cell. -/
theorem stair_of_cell {τ : ℝ} {j : ℕ} (hj : j < N) (hτ : τ * N - j ∈ Icc (0 : ℝ) 1) :
    stair N τ = (j + gridStep (τ * N - j)) / N := by
  have h : ∀ i, i ≠ j → gridStep (τ * N - i) = if i < j then 1 else 0 := fun i hi => by
    split_ifs with hlt
    · refine gridStep_of_ge ?_
      linarith [hτ.1, (by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j)]
    · refine gridStep_of_le ?_
      linarith [hτ.2, (by exact_mod_cast (show j + 1 ≤ i by omega) : (j : ℝ) + 1 ≤ i)]
  rw [stair, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hj),
    Finset.sum_congr rfl fun i hi => h i (Finset.ne_of_mem_erase hi), Finset.sum_boole]
  have : ((range N).erase j).filter (· < j) = range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    omega
  rw [this, Finset.card_range, add_comm]

/-- Near a point of the grid the staircase rests. -/
theorem stair_of_near {τ : ℝ} {j : ℕ} (hj : j ≤ N) (hτ : |τ * N - j| ≤ 1 / 8) :
    stair N τ = j / N := by
  rw [abs_le] at hτ
  have h : ∀ i ∈ range N, gridStep (τ * N - i) = if i < j then 1 else 0 := fun i _ => by
    split_ifs with hlt
    · refine gridStep_of_ge ?_
      linarith [(by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j)]
    · refine gridStep_of_le ?_
      linarith [(by exact_mod_cast not_lt.1 hlt : (j : ℝ) ≤ i)]
  rw [stair, Finset.sum_congr rfl h, Finset.sum_boole]
  have : (range N).filter (· < j) = range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

/-- The staircase stays in the cell of the time. -/
theorem abs_stair_sub_le (hN : 0 < N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |stair N τ - τ| ≤ 1 / N := by
  obtain ⟨j, hj, hu⟩ := exists_cell hN hτ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs := gridStep_mem (τ * N - j)
  rw [stair_of_cell hj hu, div_sub' hN'.ne', abs_div, abs_of_pos hN']
  refine (div_le_div_iff_of_pos_right hN').2 (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [hs.1, hs.2, hu.1, hu.2]

/-- A tent is at most a step high. -/
theorem abs_tent_le (i : ℕ) (τ : ℝ) : |tent N i τ| ≤ 1 / N := by
  rw [tent, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right (abs_le.2 ?_) (Nat.cast_nonneg N)
  constructor <;> linarith [(gridStep_mem (τ * N - i)).1, (gridStep_mem (τ * N - i)).2,
    (gridStep_mem (τ * N - i - 1)).1, (gridStep_mem (τ * N - i - 1)).2]

/-- A tent stands over its two cells. -/
theorem tent_of_notMem {τ : ℝ} {i : ℕ} (h : τ * N - i ≤ 1 / 8 ∨ 15 / 8 ≤ τ * N - i) :
    tent N i τ = 0 := by
  rcases h with h | h
  · simp [tent, gridStep_of_le h, gridStep_of_le (show τ * N - i - 1 ≤ 1 / 8 by linarith)]
  · simp [tent, gridStep_of_ge (show 7 / 8 ≤ τ * N - i from le_trans (by norm_num) h),
      gridStep_of_ge (show 7 / 8 ≤ τ * N - i - 1 from le_sub_iff_add_le.2
          (le_trans (by norm_num) h))]

/-- A tent rises in its first cell. -/
theorem tent_of_first {τ : ℝ} {i : ℕ} (h : τ * N - i ≤ 1) :
    tent N i τ = gridStep (τ * N - i) / N := by
  simp [tent, gridStep_of_le (show τ * N - i - 1 ≤ 1 / 8 by linarith)]

/-- Near a point of the grid a tent rests. -/
theorem tent_of_near {τ : ℝ} {i j : ℕ} (hτ : |τ * N - j| ≤ 1 / 8) :
    tent N i τ = if j = i + 1 then (1 : ℝ) / N else 0 := by
  rw [abs_le] at hτ
  split_ifs with h
  · subst h
    push_cast at hτ
    rw [tent, gridStep_of_ge (by linarith), gridStep_of_le (by linarith), sub_zero]
  · rcases lt_or_gt_of_ne h with h | h
    · refine tent_of_notMem (.inl ?_)
      linarith [(by exact_mod_cast Nat.lt_succ_iff.1 h : (j : ℝ) ≤ i)]
    · refine tent_of_notMem (.inr ?_)
      linarith [(by exact_mod_cast h : (i : ℝ) + 1 + 1 ≤ j)]

end FloerLinks.EventValues

end
