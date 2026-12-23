/-
The Euler characteristic of a space in the two parts of the library.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.SingularHomology.Betti
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# The Euler characteristic in the two parts of the library

`AlgebraicTopology.eulerCharacteristic` adds up Betti numbers with alternating signs, and
`Canon.eulerCharacteristic` is Mathlib's homological Euler characteristic of the integral singular
chain complex.  The two numbers are equal.

## Main results

* `AlgebraicTopology.toNat_bettiNumber_eq_finrank_other`: the Betti numbers of a space are the
  ranks of the homology groups of the other part of the library.
* `AlgebraicTopology.eulerCharacteristic_eq_other`: the two Euler characteristics agree.
-/

open CategoryTheory

namespace AlgebraicTopology

variable (X : Type) [TopologicalSpace X]

/-- The natural number of a Betti number is the rank of the homology group of the other
part of the library. -/
theorem toNat_bettiNumber_eq_finrank_other (n : ℕ) :
    (bettiNumber n X).toNat = Module.finrank ℤ (Canon.singularHomology n X) :=
  toNat_bettiNumber_eq_finrank_of_linearEquiv (otherHomologyEquiv n X)

/-- The alternating sum of the Betti numbers is the homological Euler characteristic of the
singular chain complex. -/
theorem eulerCharacteristic_eq_other :
    eulerCharacteristic X = Canon.eulerCharacteristic X :=
  finsum_congr fun n => by
    rw [toNat_bettiNumber_eq_finrank_other]
    rfl

end AlgebraicTopology
