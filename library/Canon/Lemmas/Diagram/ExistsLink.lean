/-
Every oriented code is a diagram of a link, and of the same link when turned over.
-/
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PresentsTurnOver
import Canon.Lemmas.Reidemeister.Assembly

/-!
# An oriented code and the code turned over

Every oriented code is a diagram of a link (`Diagram.PD.exists_isDiagramOf`).  Seen from the other
side of its plane, the diagram is a diagram of the same link.  So an oriented code and the code
turned over are joined by Reidemeister moves.

## Main results

* `Diagram.PD.planarChain_turnOver`: an oriented code and the code turned over are joined by a
  chain of relabellings and oriented Reidemeister moves through planar codes.
-/

namespace Diagram

namespace PD

/-- **An oriented code and the code turned over are joined by Reidemeister moves**: they are
diagrams of one link, seen from above and from below. -/
theorem planarChain_turnOver (P : PD) (o : P.Orientation) :
    PlanarChain ⟨P, o⟩ ⟨P.turnOver, o.turnOver⟩ := by
  obtain ⟨k, L, hL⟩ := P.exists_isDiagramOf o
  exact hL.planarChain hL.turnOver

end PD

end Diagram
