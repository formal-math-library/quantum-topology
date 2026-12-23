/-
A link diagram is connected exactly when its picture in the plane is.
-/
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Diagram.Reduced

/-!
# Connected diagrams and their pictures

The code of a link diagram is connected (`Diagram.PD.IsConnected`) exactly when the curves of the
plane diagram from which it is read off form a connected set.
-/

open Set

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}

/-- **A diagram is connected exactly when its picture is in one piece**: if the code `P` with the
orientation `o` is read off the plane diagram `D`, then `P` is connected if and only if the union of
the curves of `D` is a connected set. -/
theorem Presents.isConnected_iff (h : P.Presents o D) :
    P.IsConnected ↔ _root_.IsConnected (⋃ i, range (D i)) :=
  P.isConnected_iff_numPieces_add_loops.trans h.numPieces_add_loops_eq_one_iff

end Diagram.PD
