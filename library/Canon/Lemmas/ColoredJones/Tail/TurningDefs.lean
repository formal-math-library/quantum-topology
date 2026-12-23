/-
Turnings of the arcs of a diagram code and of its cables.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Canon.Lemmas.Diagram.Cable

/-!
# The turnings of cables

Let `τ` be a turning of the arcs of a code (`CombinatorialMapB.IsTurning`, with the angle `-1` at
every corner).  A cable inherits a turning: the arcs inside the grids do not turn, and an arc
between two grids turns as much as the path of arcs of the diagram beside which it runs.

## Main definitions

* `Diagram.PD.strandTurn`: the turning of a component followed straight across its crossings.
* `Diagram.PD.pathTurn`, `Diagram.PD.cableTurn`: the inherited turning of a cable.
-/

open Finset

namespace Diagram

namespace PD

variable (D : PD)

/-- The turning of the component through `d`, followed from `d` straight across all crossings. -/
def strandTurn (τ : D.Dart → ℤ) (d : D.Dart) : ℤ :=
  ∑ e with (D.oppPerm * D.edgePerm).SameCycle d e, τ e

/-- The turning of the path from `d` to the next crossing kept in the cable, with a bound on the
number of crossings passed. -/
def pathTurnAux (m : D.Component → ℕ) (τ : D.Dart → ℤ) : ℕ → D.Dart → ℤ
  | 0, d => τ d
  | f + 1, d =>
    if D.InCable m (D.edge d).1 then τ d else τ d + pathTurnAux m τ f (D.opp (D.edge d))

/-- The turning of the path of arcs from the dart `d` to `Diagram.PD.nextInCable`. -/
def pathTurn (m : D.Component → ℕ) (τ : D.Dart → ℤ) (d : D.Dart) : ℤ :=
  D.pathTurnAux m τ (4 * D.numCrossings) d

/-- The turning that the cable inherits from a turning of the diagram: zero inside the grids and
that of the path beside the band between two grids. -/
def cableTurn (m : D.Component → ℕ) (τ : D.Dart → ℤ) (x : (D.cable m).Dart) : ℤ :=
  if (D.cableCoord m x).2.2 = 0 then D.pathTurn m τ (D.cableCoord m x).1 else 0

end PD

end Diagram
