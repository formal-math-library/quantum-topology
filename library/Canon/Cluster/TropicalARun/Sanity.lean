import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.FeedPoints
import Canon.Cluster.TropicalARun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for tropical points of cluster `A`-varieties

Values in type `A₂`, the pentagon, the agreement with the mutation of tropical points of a feed,
and the compatibility with the tropical monomial map to the cluster Poisson variety.
-/

namespace Cluster.TropicalARunSanity

/-- The quiver of type `A₂`. -/
def a2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- A cyclic quiver with three vertices and the weights `1`, `2` and `3`. -/
def cyclic : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, -3; -1, 0, 2; 3, -2, 0]

/-- The minimum: the point `(-1, -1)` goes to `(0, -1)` and `(0, -1)` to `(-1, -1)`. -/
theorem tropical_values :
    tropicalARun a2 [0] ![-1, -1] = ![0, -1] ∧ tropicalARun a2 [0] ![0, -1] = ![-1, -1] ∧
      tropicalARun a2 [0] ![2, 5] = ![-2, 5] ∧ tropicalARun a2 [1] ![-3, 4] = ![-3, -7] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide +kernel

/-- For a matrix that is not skew-symmetric the exponents are those in the row of the mutated
index. -/
theorem tropical_row : tropicalARun !![0, 1; -2, 0] [1] ![-3, 4] = ![-3, -10] := by
  funext i
  fin_cases i <;> decide +kernel

/-- The first mutation of the list comes first and the next one uses the mutated matrix. -/
theorem tropical_composite :
    tropicalARun cyclic [0] ![1, -2, 4] = ![-3, -2, 4] ∧
      tropicalARun cyclic [0, 1] ![1, -2, 4] = ![-3, -1, 4] ∧
      tropicalARun cyclic [1, 0] ![1, -2, 4] ≠ ![-3, -1, 4] := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> decide +kernel
  · funext i
    fin_cases i <;> decide +kernel
  · decide +kernel

/-- The pentagon: five alternating mutations exchange the coordinates of every one of these
points. -/
theorem tropical_pentagon :
    tropicalARun a2 [0, 1, 0, 1, 0] ![3, -7] = ![-7, 3] ∧
      tropicalARun a2 [0, 1, 0, 1, 0] ![-2, 5] = ![5, -2] ∧
      tropicalARun a2 [0, 1, 0, 1, 0] ![-1, -4] = ![-4, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide +kernel

/-- The tropical monomial map `x i = ∑ j, ε i j * a j` to the cluster Poisson variety carries
these points to points that follow the tropical Poisson mutations. -/
theorem tropical_ensembleMap :
    tropicalXRun a2 [0, 1] (a2.mulVec ![-3, 4]) =
        ([0, 1].foldl (matrixMutation id) a2).mulVec (tropicalARun a2 [0, 1] ![-3, 4]) ∧
      tropicalXRun cyclic [0, 2, 1] (cyclic.mulVec ![1, -2, 4]) =
        ([0, 2, 1].foldl (matrixMutation id) cyclic).mulVec
          (tropicalARun cyclic [0, 2, 1] ![1, -2, 4]) := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide +kernel

/-- One mutation is that of the points of the feed `A`-torus with values in the tropical
semifield of `ℤ` whose sum is the minimum. -/
theorem tropical_eq_mutateAPoint {I : Type} [Fintype I] [DecidableEq I] (g : RationalFeed I)
    (k : I) (a : I → ℤ) :
    tropicalARun g.ε [k] a = fun i => Tropical.untrop
      (RationalFeed.ensemblePoints.mutateAPoint g k (fun j => Tropical.trop (a j)) i) := by
  funext i
  simp only [tropicalARun, tropicalAMutation, RationalFeed.ensemblePoints.mutateAPoint,
    Function.update_apply]
  rcases eq_or_ne i k with rfl | h
  · simp [finprod_eq_prod_of_fintype, untrop_prod]
  · simp [h]

end Cluster.TropicalARunSanity
