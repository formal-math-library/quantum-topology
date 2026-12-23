/-
Proofs: unknot recognition is in NP and in co-NP.
-/
import Canon.Diagram.Unknotted.Proofs.Knottedness
import Canon.Diagram.Unknotted.Proofs.Recognition

/-!
# Unknot recognition is in NP and in co-NP

On knot diagrams the unknotting problem is in NP, and since knottedness is in NP it is in co-NP.

## Main results

* `Diagram.unknotRecognition_inNP_and_inCoNP_proved`.
-/

namespace Diagram

/-- **Unknot recognition is in NP and in co-NP.**

Route: as in the sources, the NP half is the theorem of Hass, Lagarias and Pippenger, the
unknotting problem restricted to knot diagrams measured by their crossings
(`Canon.Complexity.unknottingLanguage_mem_NP`, `Diagram.unknotRecognition_inNP`). It departs from
their proof in the exterior, which is that of a lattice layout of the diagram, and in the surfaces,
which are patterns of points and arcs (`Canon.IsLatticePolygon.exists_isVertexDisc`). The co-NP
half is knottedness in NP (`Diagram.knottedness_inNP_proved`), with the departures of that proof. -/
theorem unknotRecognition_inNP_and_inCoNP_proved :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
        (fun D => D.1.numCrossings) {D | D.1.IsUnknotted} ∧
      Complexity.InCoNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
        (fun D => D.1.numCrossings) {D | D.1.IsUnknotted} :=
  unknotRecognition_inNP_and_inCoNP_iff.2 knottedness_inNP_proved

end Diagram
