import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.PrincipalGraph.IndexBelowFive
import Canon.PrincipalGraph.Norm
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The index and the legs of the graph 3311

The squared norm of the graph 3311 is the index `3 + √3` of the subfactor of Goodman, de la Harpe
and Jones, and its legs have the lengths in its name.

## Main statements

* `Checks.Ghj3311.graphNorm_sq`
* `Checks.Ghj3311.walks_centre`
-/

open PointedGraph

namespace Checks

namespace Ghj3311

/-- The squared norm of the graph 3311 is the index `3 + √3`. -/
theorem graphNorm_sq : ghj3311.graphNorm ^ 2 = ENNReal.ofReal (3 + √3) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  set d : ℝ := √(3 + √3) with hd
  have hd2 : d ^ 2 = 3 + √3 := Real.sq_sqrt (by positivity)
  have hpos : 0 < d := Real.sqrt_pos.2 (by positivity)
  have h1 : 0 < d ^ 2 - 1 := by
    rw [hd2]
    linarith [Real.sqrt_nonneg 3]
  have h2 : 0 < d ^ 2 - 2 := by
    rw [hd2]
    linarith [Real.sqrt_nonneg 3]
  have key : ghj3311.graphNorm = ENNReal.ofReal d := by
    refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v => (ghj3311.adj w v : ℝ)) _ rfl
      (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [ghj3311.adj_comm])
      ![1, d, d ^ 2 - 1, d * (d ^ 2 - 2), d ^ 2 - 1, d, 1, d ^ 2 - 2, d ^ 2 - 2]
      (fun v => ?_) (fun v => ?_)
    · fin_cases v <;> simp [hpos, h1, h2]
    · fin_cases v <;>
        simp [Fin.sum_univ_succ, ghj3311, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
        first
          | ring1
          | linear_combination (-(d ^ 2) + 3 - √3) * hd2 - h3
  rw [key, ← ENNReal.ofReal_pow hpos.le, hd2]

/-- The vertices are at the distances `3, 2, 1, 0, 1, 2, 3, 1, 1` from the centre, since the walks
from the centre to a vertex have the length of its distance, or more by an even number. With the
degrees, this says that legs of the lengths `3`, `3`, `1` and `1` meet at the centre, and that the
base vertex is the end of a leg of length `3`. -/
theorem walks_centre : ∀ (k : Fin 9) (v : Fin 9),
    (Matrix.of ghj3311.adj ^ k.val) 3 v ≠ 0 ↔
      ∃ j : Fin 5, k.val = ![3, 2, 1, 0, 1, 2, 3, 1, 1] v + 2 * j.val := by
  decide +kernel

end Ghj3311

end Checks
