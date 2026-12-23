/-
The bulk and boundary state spaces of a two-dimensional open-closed topological field theory,
with their gradings by Grassmann parity.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory

/-!
# State spaces of a two-dimensional open-closed topological field theory

The closed string has one space of states, the bulk state space; the open string has one space
of states for every ordered pair of boundary sectors, the one at which it starts and the one at
which it ends.  Each is the direct sum of a bosonic part, of degree `0`, and a fermionic part,
of degree `1`.

* `OpenClosedTopologicalFieldTheory.gradedStateSpace T k`: the state space of the sector `k` of
  the theory `T`, graded by parity: the bulk space for `k = none`, the space of the open string
  from `a` to `b` for `k = some (a, b)`.
-/

universe u w

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The `ℤ/2`-graded bulk and boundary state spaces of an open-closed topological field theory
`T`.  For `k = none` the space `T.H none` is the bulk state space, the states of the closed
string; for `k = some (a, b)` the space `T.H (some (a, b))` is the boundary state space of the
oriented open string which runs from `a` to `b`.  The value is the decomposition of that space
into its bosonic states, `part 0`, and its fermionic states, `part 1`; the degree of a homogeneous
state is its Grassmann parity.

See more: lazaroiu-open-closed-tft-2d p.5
See more: lazaroiu-open-closed-tft-2d p.5
Convention: the theory is an `OpenClosedTopologicalFieldTheory`, which gives the spaces; no quantisation or configuration space is formalised. `k = none` gives the bulk space `H`, `k = some (a, b)` the space of the open string from `a` to `b`, the source's `H^b_a`. -/
def gradedStateSpace (T : OpenClosedTopologicalFieldTheory.{u} L) (k : Option (L × L)) :
    SuperVectorSpace ℂ (T.H k) :=
  T.grading k

end OpenClosedTopologicalFieldTheory
