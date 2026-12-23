/-
States of a Gauss diagram as assignments of a sign to every arrow.
-/
import Canon.GaussDiagram.Basic

/-!
# Sign states of a Gauss diagram

A state of a Gauss diagram gives each arrow one of the two values `1` and `-1`, and every such
assignment is a state; the signs that the arrows carry are one of them.

## Main definitions

* `GaussDiagramB.SignState`: the states of a Gauss diagram, as functions on its arrows.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- A state of a Gauss diagram `G`: any function from the arrows of `G` to the two values `1` and
`-1`, with no condition.

See more: cdm-vassiliev-book p.405
See more: cdm-vassiliev-book p.405
Convention: the diagram may lie on any number `n ≥ 0` of circles; the diagrams of knots are those with `n = 1`. -/
abbrev SignState (G : GaussDiagramB n) : Type := Fin G.arrows → ℤˣ

end GaussDiagramB
