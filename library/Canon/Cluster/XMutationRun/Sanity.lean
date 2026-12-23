import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.XMutationRun
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for composites of cluster Poisson mutations

Type `A₂`: the order of the mutations, the change of the matrix on the way, the pentagon
relation, and the tropical limit.
-/

namespace Cluster.XMutationRunSanity

/-- The quiver of type `A₂`. -/
def a2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- Two mutations at `0` and then `1` send `(2, 3)` to `(5, 1 / 9)`, by way of `(1 / 2, 9)`. -/
theorem composite_a2 :
    xMutationRun a2 [0] ![(2 : ℚ), 3] = ![1 / 2, 9] ∧
      xMutationRun a2 [0, 1] ![(2 : ℚ), 3] = ![5, 1 / 9] := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide +kernel

/-- The other order gives another point. -/
theorem composite_a2_order :
    xMutationRun a2 [1, 0] ![(2 : ℚ), 3] ≠ xMutationRun a2 [0, 1] ![(2 : ℚ), 3] := by
  intro h
  exact absurd (congrFun h 0) (by decide +kernel)

/-- The pentagon relation: five alternating mutations exchange the two coordinates. -/
theorem composite_pentagon : xMutationRun a2 [0, 1, 0, 1, 0] ![(2 : ℚ), 3] = ![3, 2] := by
  funext i
  fin_cases i <;> decide +kernel

/-- A mutation repeated gives the point back. -/
theorem composite_twice : xMutationRun a2 [1, 1] ![(2 : ℚ), 3] = ![2, 3] := by
  funext i
  fin_cases i <;> decide +kernel

/-- A composite of two sequences is the composite of their transformations. -/
theorem composite_append {I : Type*} [DecidableEq I] {K : Type*} [Field K] (ks ls : List I) :
    ∀ (ε : Matrix I I ℤ) (x : I → K), xMutationRun ε (ks ++ ls) x =
      xMutationRun (ks.foldl (matrixMutation id) ε) ls (xMutationRun ε ks x) := by
  induction ks with
  | nil => intros; rfl
  | cons k ks ih => intro ε x; exact ih _ _

/-- The cluster Donaldson–Thomas transformation of `A₂` sends `(1, 1)` to `(3, 1 / 2)`. -/
theorem composite_dt : IsClusterDTSequence a2 [0, 1] (Equiv.refl _) ∧
    xMutationRun a2 [0, 1] ![(1 : ℚ), 1] = ![3, 1 / 2] := by
  refine ⟨⟨fun i j => ?_, fun l i => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide +kernel
  · fin_cases i <;> fin_cases l <;> decide +kernel
  · funext i
    fin_cases i <;> decide +kernel

end Cluster.XMutationRunSanity
