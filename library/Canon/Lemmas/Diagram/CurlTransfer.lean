/-
Arcs from a crossing back to itself in connected sums and relabellings.
-/
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.Iso

/-!
# Loops at crossings under connected sums and relabellings

An arc of a summand that returns to its crossing and is not the arc cut by the connected sum is
such an arc of the sum; relabellings carry such arcs along.

## Main results

* `Diagram.PD.connectSum_edge_sumInl_fst`, `Diagram.PD.connectSum_edge_sumInr_fst`: loops of the
  summands away from the cut arcs.
* `Diagram.PD.IsIsoVia.edge_dartEquiv_fst`: relabellings.
-/

namespace Diagram

namespace PD

variable {D D' D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- A loop of the first summand away from the cut arc is a loop of the connected sum. -/
theorem connectSum_edge_sumInl_fst {d : D₁.Dart} (h : (D₁.edge d).1 = d.1) (h1 : d ≠ a)
    (h2 : d ≠ D₁.edge a) :
    ((D₁.connectSum a D₂ b).edge (sumInl a b d)).1 = (sumInl a b d).1 := by
  rw [connectSum_edge_sumInl_of_ne h1 h2]
  exact congrArg (Fin.castAdd D₂.numCrossings) h

/-- A loop of the second summand away from the cut arc is a loop of the connected sum. -/
theorem connectSum_edge_sumInr_fst {d : D₂.Dart} (h : (D₂.edge d).1 = d.1) (h1 : d ≠ b)
    (h2 : d ≠ D₂.edge b) :
    ((D₁.connectSum a D₂ b).edge (sumInr a b d)).1 = (sumInr a b d).1 := by
  rw [connectSum_edge_sumInr_of_ne h1 h2]
  exact congrArg (Fin.natAdd D₁.numCrossings) h

/-- A relabelling carries an arc that returns to its crossing to such an arc. -/
theorem IsIsoVia.edge_dartEquiv_fst {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) {d : D.Dart} (hd : (D.edge d).1 = d.1) :
    (D'.edge (h.dartEquiv d)).1 = (h.dartEquiv d).1 := by
  rw [h.edge_dartEquiv, IsIsoVia.dartEquiv_apply, IsIsoVia.dartEquiv_apply]
  exact congrArg e hd

end PD

end Diagram
