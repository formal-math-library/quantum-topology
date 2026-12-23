/-
The iterated exponential function that bounds numbers of Reidemeister moves.
-/
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Logic.Function.Iterate

/-!
# The iterated exponential

Explicit upper bounds on the number of Reidemeister moves between two diagrams of a link are
towers of exponentials.  This file defines the tower.

## Main definitions

* `Diagram.iteratedExp k x`: the map `y ↦ 2 ^ y` applied `k` times to the natural number `x`.
-/

namespace Diagram

/-- The iterated exponential: `iteratedExp k x` is the result of applying the exponential function
`y ↦ 2 ^ y` to `x` successively `k` times.  So `iteratedExp 0 x = x` and
`iteratedExp (k + 1) x = 2 ^ iteratedExp k x`: a tower of `k` twos with `x` at the top.

See more: coward-lackenby-upper-bound p.1 -/
def iteratedExp (k x : ℕ) : ℕ :=
  (fun y : ℕ => 2 ^ y)^[k] x

end Diagram
