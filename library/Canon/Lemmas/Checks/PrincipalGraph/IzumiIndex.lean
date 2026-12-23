import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.PrincipalGraph.IndexBelowFive
import Canon.PrincipalGraph.Norm
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The index and the legs of the graph 2221

The squared norm of the graph 2221 is the index `(5 + √21) / 2` of Izumi's subfactors, and its legs
have the lengths in its name.

## Main statements

* `Checks.Izumi2221.graphNorm_sq`
* `Checks.Izumi2221.walks_centre`
-/

open PointedGraph

namespace Checks

namespace Izumi2221

/-- The squared norm of the graph 2221 is the index `(5 + √21) / 2`. -/
theorem graphNorm_sq : izumi2221.graphNorm ^ 2 = ENNReal.ofReal ((5 + √21) / 2) := by
  have h21 : √21 ^ 2 = (21 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : (4 : ℝ) ≤ √21 := Real.le_sqrt_of_sq_le (by norm_num)
  set d : ℝ := √((5 + √21) / 2) with hd
  have hd2 : d ^ 2 = (5 + √21) / 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hroot : d ^ 4 = 5 * d ^ 2 - 1 := by
    have : d ^ 4 = (d ^ 2) ^ 2 := by ring
    rw [this, hd2]
    linear_combination (1 / 4 : ℝ) * h21
  have h1 : 0 < d ^ 2 - 1 := by
    rw [hd2]
    linarith
  have key : izumi2221.graphNorm = ENNReal.ofReal d := by
    refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v => (izumi2221.adj w v : ℝ)) _ rfl
      (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [izumi2221.adj_comm])
      ![d, d ^ 2, d * (d ^ 2 - 1), d ^ 2, d, d ^ 2, d, d ^ 2 - 1] (fun v => ?_) (fun v => ?_)
    · fin_cases v <;> simp [hpos, h1]
    · fin_cases v <;>
        simp [Fin.sum_univ_succ, izumi2221, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
        first
          | ring1
          | linear_combination -hroot
  rw [key, ← ENNReal.ofReal_pow hpos.le, hd2]

/-- The vertices are at the distances `2, 1, 0, 1, 2, 1, 2, 1` from the centre, since the walks from
the centre to a vertex have the length of its distance, or more by an even number. With the
degrees, this says that legs of the lengths `2`, `2`, `2` and `1` meet at the centre, and that the
base vertex is the end of a leg of length `2`. -/
theorem walks_centre : ∀ (k : Fin 8) (v : Fin 8),
    (Matrix.of izumi2221.adj ^ k.val) 2 v ≠ 0 ↔
      ∃ j : Fin 4, k.val = ![2, 1, 0, 1, 2, 1, 2, 1] v + 2 * j.val := by
  decide +kernel

end Izumi2221

end Checks
