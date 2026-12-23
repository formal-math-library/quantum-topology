import Mathlib.Data.List.Cycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Basic

/-!
# Gauss diagrams

A Gauss diagram records a link diagram combinatorially: one oriented circle for each component,
and for each crossing an arrow from the point of the upper branch to the point of the lower branch,
with the sign of the crossing.  Up to orientation-preserving homeomorphisms of the circles, all that
is left of the points on a circle is their cyclic order, so a circle is stored as a cyclic word in
the arrow ends.

## Main definitions

* `GaussDiagramB n`: Gauss diagrams on `n` labelled circles.
* `GaussDiagramB.tail`, `GaussDiagramB.head`: the two ends of an arrow.
* `GaussDiagramB.writhe`: the sum of the signs.
-/

/-- A Gauss diagram on `n` oriented circles, with `arrows` signed arrows.  An arrow end is a pair
`(a, b)`: the tail of arrow `a` for `b = false`, its head for `b = true`.  For each circle the
diagram stores the cyclic word of the ends met along it, which is what is left of a set of points
on an oriented circle up to orientation-preserving homeomorphism; every end lies on one circle,
once.

See more: cdm-vassiliev-book p.34
Convention: the circles are labelled by `Fin n`, any `n ≥ 0`, and may carry no arrow end; the knot case is `n = 1`; arrows are numbered by `Fin arrows`, with tail `(a, false)` and head `(a, true)`. -/
structure GaussDiagramB (n : ℕ) where
  /-- The number of arrows. -/
  arrows : ℕ
  /-- The cyclic word of arrow ends along each oriented circle. -/
  circle : Fin n → Cycle (Fin arrows × Bool)
  /-- No arrow end occurs twice on a circle. -/
  nodup : ∀ i, (circle i).Nodup
  /-- Every arrow end lies on exactly one circle. -/
  mem_iff : ∀ e, ∃ i, ∀ j, e ∈ circle j ↔ j = i
  /-- The sign of each arrow. -/
  sign : Fin arrows → ℤˣ

namespace GaussDiagramB

variable {n : ℕ}

/-- The tail of the arrow `a`. -/
def tail {m : ℕ} (a : Fin m) : Fin m × Bool := (a, false)

/-- The head of the arrow `a`. -/
def head {m : ℕ} (a : Fin m) : Fin m × Bool := (a, true)

/-- The writhe of a Gauss diagram: the sum of the signs of its arrows.

See more: cdm-vassiliev-book p.406 -/
def writhe (D : GaussDiagramB n) : ℤ :=
  ∑ a, (D.sign a : ℤ)

end GaussDiagramB
