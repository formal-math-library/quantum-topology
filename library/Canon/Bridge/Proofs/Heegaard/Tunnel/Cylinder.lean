/-
The cylinder about the segment of a tunnel.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cylinder about a tunnel

## Main definition

* `Bridge.tunnelCylinder`: the closed cylinder of radius one about the segment of the tunnel model.
-/

noncomputable section

open Metric Set

namespace Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed cylinder of radius one about the segment. -/
def tunnelCylinder : Set E3 := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ |y 2| ≤ 1}

/-- The cylinder lies in the cube. -/
theorem abs_le_one_of_mem_tunnelCylinder {y : E3} (hy : y ∈ tunnelCylinder) (k : Fin 3) :
    |y k| ≤ 1 := by
  fin_cases k
  · exact (sq_le_one_iff_abs_le_one _).1
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hy.1 : y 0 ^ 2 ≤ 1)
  · exact (sq_le_one_iff_abs_le_one _).1
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hy.1 : y 1 ^ 2 ≤ 1)
  · exact hy.2

/-- The cylinder is compact. -/
theorem isCompact_tunnelCylinder : IsCompact tunnelCylinder := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
    ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)) fun y hy => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
    Fin.sum_univ_three]
  have h := (sq_le_one_iff_abs_le_one _).2 hy.2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hy.1]

end Bridge

end
