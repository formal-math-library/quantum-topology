/-
The commutant of a set of bounded operators on a Hilbert space.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The commutant of a set of bounded operators

For a complex inner product space `H`, the bounded operators on `H` are the continuous linear
maps `H →L[ℂ] H`, with composition as product. A Hilbert space is the case where `H` is complete.

## Main definitions

* `ContinuousLinearMap.commutant S`: the operators that commute with every element of the set
  `S` of bounded operators.

No condition is put on `S`: it need not be an algebra, nor closed under adjoints. Completeness
of `H` plays no part in the definition and is not assumed.
-/

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The commutant `S'` of a set `S` of bounded operators on a complex inner product space `H`
(a Hilbert space when `H` is complete): the set of all bounded operators `x` on `H` such that
`x * y = y * x` for every `y` in `S`.

See more: muger-subfactors-categories-i p.51 -/
def commutant (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {x | ∀ y ∈ S, x * y = y * x}

end ContinuousLinearMap
