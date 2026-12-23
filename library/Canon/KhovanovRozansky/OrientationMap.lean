/-
Balanced orientation maps on a finite set.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Card

/-!
# Balanced orientation maps

An orientation map on a finite set `I` is a function from `I` to the set of the two signs `1`
and `-1`.  It is balanced when it takes the two signs equally often.

## Main definitions

* `KhovanovRozansky.IsBalancedOrientationMap s`: the orientation map `s` is balanced.
-/

namespace KhovanovRozansky

/-- The orientation map `s` on the finite set `I`, a function from `I` to the signs `1` and `-1`,
is *balanced*: the fibre of `s` over `1` and the fibre of `s` over `-1` have the same number of
elements.

See more: khovanov-rozansky-matrix-factorizations-i p.95
Convention: the set of the signs `1` and `-1` is the group `ℤˣ` of the units of the integers, which has exactly these two elements. -/
def IsBalancedOrientationMap {I : Type*} [Fintype I] (s : I → ℤˣ) : Prop :=
  Fintype.card {i // s i = 1} = Fintype.card {i // s i = -1}

end KhovanovRozansky
