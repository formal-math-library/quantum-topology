/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The staircase of a run of flips

In the unit of time `1 / F` of `F` flips the flip `k` is made about the time `k + 1 / 2`, where
everything stands still within `1 / 10`.  The motion before it takes place about the time `k`, the
first shortly after `0` and the last shortly before `F`.  Given depths for the motions, the depth
at a time is a smooth monotone staircase.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.progress`, `staircase`: how far a motion has got, and
  the depth at a time.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.InSpan`: the times of the motion between two flips, up
  to the ends of their windows.

## Main results

* `staircase_of_inSpan`, `staircase_of_window`: the depths between the windows and in them.
* `staircase_of_le`, `staircase_of_ge`, `monotone_staircase`, `contDiff_staircase`: the shape.
-/

open Set Finset
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

/-- The number of units of time in the interval. -/
def timeScale (F : ℕ) : ℝ :=
  max (F : ℝ) 1

/-- The beginning of a motion. -/
def startTime (F k : ℕ) : ℝ :=
  max (1 / 10) (min ((k : ℝ) - 1 / 10) (timeScale F - 3 / 10))

/-- How far the motion `k` has got at the time `t`. -/
def progress (F k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (5 * (timeScale F * t - startTime F k))

/-- The times from the window of the flip before the motion `j` to that of the flip after it. -/
def InSpan (F j : ℕ) (t : ℝ) : Prop :=
  (j = 0 ∨ (j : ℝ) - 3 / 5 ≤ F * t) ∧ (j = F ∨ (F : ℝ) * t ≤ j + 3 / 5)

/-- The depth at a time, for depths `s` of the ends of the motions. -/
def staircase (F : ℕ) (s : ℕ → ℝ) (t : ℝ) : ℝ :=
  s 0 + ∑ k ∈ range (F + 1), progress F k t * (s (k + 1) - s k)

variable {F j k : ℕ} {s : ℕ → ℝ} {t : ℝ}

theorem progress_mem (F k : ℕ) (t : ℝ) : progress F k t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_progress (F k : ℕ) : ContDiff ℝ ∞ (progress F k) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem monotone_progress (F k : ℕ) : Monotone (progress F k) :=
  Real.smoothTransition.monotone.comp fun a b h => by
    have := mul_le_mul_of_nonneg_left h
      (show (0 : ℝ) ≤ timeScale F from zero_le_one.trans (le_max_right _ _))
    linarith

/-- Shortly after the start nothing has moved. -/
theorem progress_of_le (h : timeScale F * t ≤ 1 / 10) : progress F k t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : (1 : ℝ) / 10 ≤ startTime F k := le_max_left _ _
    linarith)

/-- Shortly before the end everything has moved. -/
theorem progress_of_ge (h : timeScale F - 1 / 10 ≤ timeScale F * t) : progress F k t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h1 : (1 : ℝ) ≤ timeScale F := le_max_right _ _
    have : startTime F k ≤ timeScale F - 3 / 10 := max_le (by linarith) (min_le_right _ _)
    linarith)

theorem progress_zero (F k : ℕ) : progress F k 0 = 0 :=
  progress_of_le (by norm_num)

theorem progress_one (F k : ℕ) : progress F k 1 = 1 :=
  progress_of_ge (by linarith [mul_one (timeScale F)])

/-- How far a motion has got, on the interval. -/
def progressMap (F k : ℕ) : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun t => ⟨progress F k t, progress_mem ..⟩,
    ((contDiff_progress F k).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Later motions have not begun. -/
theorem progress_of_inSpan_lt (ht : InSpan F j t) (hjk : j < k) (hk : k ≤ F) :
    progress F k t = 0 := by
  obtain ⟨-, h | h⟩ := ht
  · omega
  have hk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have hF : (k : ℝ) ≤ F := by exact_mod_cast hk
  have hS : timeScale F = F := max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : (j : ℝ) + 3 / 5 ≤ startTime F k :=
    le_max_of_le_right (le_min (by linarith) (by rw [hS]; linarith))
  rw [hS]
  linarith

/-- Earlier motions are over. -/
theorem progress_of_lt_inSpan (ht : InSpan F j t) (hkj : k < j) (hj : j ≤ F) :
    progress F k t = 1 := by
  obtain ⟨h | h, -⟩ := ht
  · omega
  have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
  have hF : (j : ℝ) ≤ F := by exact_mod_cast hj
  have hS : timeScale F = F := max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : (1 : ℝ) ≤ j := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have : startTime F k + 1 / 5 ≤ (j : ℝ) - 3 / 5 := by
    have : startTime F k ≤ (j : ℝ) - 4 / 5 :=
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith
  rw [hS]
  linarith

/-- **Between two windows** the depth goes from the one end of the motion to the other. -/
theorem staircase_of_inSpan (hj : j ≤ F) (ht : InSpan F j t) :
    staircase F s t = s j + progress F j t * (s (j + 1) - s j) := by
  have key : ∀ m ≤ F + 1, ∑ k ∈ range m, progress F k t * (s (k + 1) - s k) =
      if m ≤ j then s m - s 0 else s j - s 0 + progress F j t * (s (j + 1) - s j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih (by omega)]
      rcases lt_trichotomy m j with h | rfl | h
      · rw [if_pos h.le, if_pos (show m + 1 ≤ j from h), progress_of_lt_inSpan ht h hj]
        ring
      · rw [if_pos le_rfl, if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), progress_of_inSpan_lt ht h (by omega)]
        ring
  rw [staircase, key _ le_rfl, if_neg (by omega)]
  ring

/-- The depth between two windows is between the ends of the motion. -/
theorem staircase_mem (hj : j ≤ F) (hs : s j ≤ s (j + 1)) (ht : InSpan F j t) :
    staircase F s t ∈ Set.Icc (s j) (s (j + 1)) := by
  rw [staircase_of_inSpan hj ht]
  have := progress_mem F j t
  constructor <;> nlinarith [this.1, this.2]

/-- A window is among the times of both motions next to it. -/
theorem inSpan_of_window (h : |(F : ℝ) * t - (k + 1 / 2)| ≤ 1 / 10) :
    InSpan F k t ∧ InSpan F (k + 1) t := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  exact ⟨⟨Or.inr (by linarith), Or.inr (by linarith)⟩,
    Or.inr (by push_cast; linarith), Or.inr (by push_cast; linarith)⟩

/-- **In a window** the depth stands at that of the flip. -/
theorem staircase_of_window (hk : k < F) (h : |(F : ℝ) * t - (k + 1 / 2)| ≤ 1 / 10) :
    staircase F s t = s (k + 1) := by
  obtain ⟨ht', ht⟩ := inSpan_of_window h
  rw [staircase_of_inSpan hk ht, progress_of_inSpan_lt ht' (Nat.lt_succ_self k) hk]
  ring

/-- Shortly after the start the depth is the first. -/
theorem staircase_of_le (h : timeScale F * t ≤ 1 / 10) : staircase F s t = s 0 := by
  simp [staircase, progress_of_le h]

/-- Shortly before the end the depth is the last. -/
theorem staircase_of_ge (h : timeScale F - 1 / 10 ≤ timeScale F * t) :
    staircase F s t = s (F + 1) := by
  simp only [staircase, progress_of_ge h, one_mul, sum_range_sub s, add_sub_cancel]

theorem monotone_staircase (hs : ∀ k ≤ F, s k ≤ s (k + 1)) : Monotone (staircase F s) :=
  fun _ _ h => add_le_add_right (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (monotone_progress F k h) (sub_nonneg.2 (hs k (Nat.le_of_lt_succ (mem_range.1 hk))))) _

theorem contDiff_staircase (F : ℕ) (s : ℕ → ℝ) : ContDiff ℝ ∞ (staircase F s) :=
  contDiff_const.add (ContDiff.sum fun k _ => (contDiff_progress F k).mul contDiff_const)

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
