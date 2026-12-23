/-
Smooth runs along polygons, and segments kept away from points.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.Segment

/-!
# Smooth runs along a polygon

A polygon is run smoothly, a segment for each unit of the parameter, standing still before the
first and after the last; the run never leaves the polygon.

## Main definitions and results

* `FarFloer.HaydenSundberg.polyRun`, `FarFloer.HaydenSundberg.polyRun_mem_segment`.
-/

open Finset Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E} {n : ℕ} {s : ℝ}

/-- The run along `v 0, …, v n` at the parameter `s`. -/
def polyRun (v : ℕ → E) (n : ℕ) (s : ℝ) : E :=
  v 0 + ∑ i ∈ range n, Real.smoothTransition (s - i) • (v (i + 1) - v i)

/-- The run is smooth. -/
theorem contDiff_polyRun : ContDiff ℝ ∞ (polyRun v n) :=
  contDiff_const.add (ContDiff.sum fun _ _ =>
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)

/-- Before the parameter `0` the run stands at the first point. -/
theorem polyRun_of_nonpos (hs : s ≤ 0) : polyRun v n s = v 0 := by
  rw [polyRun, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]),
    zero_smul]

/-- After the parameter `n` it stands at the last point. -/
theorem polyRun_of_le (hs : (n : ℝ) ≤ s) : polyRun v n s = v n := by
  induction n with
  | zero => simp [polyRun]
  | succ n ih =>
    push_cast at hs
    rw [polyRun, Finset.sum_range_succ, ← add_assoc, ← polyRun, ih (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]

/-- **The run stays on the polygon.** -/
theorem polyRun_mem_segment (hn : 0 < n) (s : ℝ) :
    ∃ i < n, polyRun v n s ∈ segment ℝ (v i) (v (i + 1)) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rw [polyRun, Finset.sum_range_succ, ← add_assoc, ← polyRun]
    rcases le_or_gt (n : ℝ) s with hs | hs
    · refine ⟨n, n.lt_succ_self, ?_⟩
      rw [polyRun_of_le hs, segment_eq_image']
      exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
      rcases n.eq_zero_or_pos with rfl | h
      · exact ⟨0, one_pos, by simpa [polyRun] using left_mem_segment ℝ (v 0) (v 1)⟩
      · obtain ⟨i, hi, hmem⟩ := ih h
        exact ⟨i, hi.trans n.lt_succ_self, hmem⟩

end FarFloer.HaydenSundberg

end
