/-
The Euler characteristic of a contractible space.
-/
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The Euler characteristic of a contractible space

## Main results

* `BordismB.eulerCharacteristic_eq_one_of_contractibleSpace`
-/

open AlgebraicTopology

noncomputable section

namespace BordismB

/-- A contractible space has Euler characteristic `1`: its zeroth Betti number is `1` and the
others vanish. -/
theorem eulerCharacteristic_eq_one_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : eulerCharacteristic X = 1 := by
  rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
    bettiNumber_of_contractibleSpace (Nat.one_le_iff_ne_zero.1 hn) X, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

end BordismB
