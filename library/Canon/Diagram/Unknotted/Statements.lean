/-
Statements: recognising the unknot from a diagram lies in NP and in co-NP.
-/
import Canon.Complexity.Decision
import Canon.Diagram.Code
import Canon.Diagram.CrossingMeasure
import Canon.Diagram.KnotDiagram
import Canon.Diagram.Unknotted

/-!
# The complexity of recognising the unknot

A link diagram is given to a machine as the word `Diagram.PD.code`; the knot diagrams are those
with one link component (`Diagram.PD.IsKnotDiagram`).
The theorems stated here say that a certificate, checked in polynomial time, exists for the
diagrams of the unknot (Hass, Lagarias and Pippenger) and for the diagrams of knotted knots
(Lackenby).
-/

namespace Diagram

/-- **The unknotting problem is in NP** (Hass, Lagarias, Pippenger).  The instances are the link
diagrams, measured by their crossing measure, and the answer is yes when the diagram is a knot
diagram and is unknotted.  There are a verifying machine and a polynomial `p` such that the
machine, run on a link diagram of crossing measure `n` and any certificate, stops within `p n`
steps, and the diagram is an unknotted knot diagram exactly when the machine accepts it with some
certificate.

Convention: a link diagram may have no component; the empty diagram has crossing measure -1 and is an instance of size 0, with answer no; on every other diagram the size is the crossing measure.

Catalogue: qt-thm-the-unknotting-problem-is-in-np
First proved or stated (we believe): Hass, Lagarias, Pippenger (1997), The computational complexity of knot and link problems. -/
theorem unknotting_inNP :
    Complexity.InNP (fun D : PD => D.code)
      (fun D => D.crossingMeasure.toNat) {D | D.IsKnotDiagram ∧ D.IsUnknotted} :=
  sorry

/-- **Knottedness is in NP** (Lackenby).  The instances are the knot diagrams, measured by their
number of crossings, and the answer is yes when the diagram is not unknotted, that is, when it
represents a non-trivial knot.

Catalogue: qt-thm-knottedness-is-in-np
First proved or stated (we believe): Lackenby (2016), The efficient certification of knottedness and Thurston norm. -/
theorem knottedness_inNP :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} :=
  sorry

/-- **Unknot recognition is in NP and in co-NP.**  The instances are the knot diagrams, measured
by their number of crossings, and the answer is yes when the diagram represents the unknot.

Catalogue: qt-cor-unknot-recognition-is-in-np-and-co-np
First proved or stated (we believe): Hass, Lagarias, Pippenger (1997), The computational complexity of knot and link problems; Lackenby (2016), The efficient certification of knottedness and Thurston norm. -/
theorem unknotRecognition_inNP_and_inCoNP :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
        (fun D => D.1.numCrossings) {D | D.1.IsUnknotted} ∧
      Complexity.InCoNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
        (fun D => D.1.numCrossings) {D | D.1.IsUnknotted} :=
  sorry

end Diagram
