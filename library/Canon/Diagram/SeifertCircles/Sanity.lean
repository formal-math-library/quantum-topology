/-
Tests for the number of Seifert circles.
-/
import Canon.Diagram.SeifertCircles
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.SeifertResolution.Sanity
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for `Diagram.PD.numSeifertCircles`

The trefoils and the Hopf link have two Seifert circles, the figure-eight knot three; a diagram
without crossings has one for each component; closed braid diagrams have one for each strand.
-/

namespace Diagram

namespace PD

namespace SeifertCirclesSanity

open Diagram.Example

/-- Value. The standard diagrams of the two trefoils have two Seifert circles, which is neither
the number of their components nor the number of circles of the other extreme state. -/
theorem numSeifertCircles_trefoil :
    trefoilLeft.numSeifertCircles trefoilLeftOrientation = 2 ∧
      trefoilRight.numSeifertCircles trefoilRightOrientation = 2 ∧
      trefoilLeft.numComponentsB = 1 ∧ trefoilLeft.numCircles (fun _ => false) = 3 := by
  decide

/-- Value. The standard diagram of the figure-eight knot has three Seifert circles. -/
theorem numSeifertCircles_figureEight :
    figureEight.numSeifertCircles figureEightOrientation = 3 := by
  decide

/-- Value. With either relative orientation the two-crossing diagram of the Hopf link has two
Seifert circles. -/
theorem numSeifertCircles_hopf :
    hopf.numSeifertCircles hopfOrientation = 2 ∧ hopf.numSeifertCircles hopfOrientationNeg = 2 := by
  decide

/-- Value. A kink of either sign adds a Seifert circle: the diagrams of the unknot with one
crossing have two, that with two crossings three. -/
theorem numSeifertCircles_unknot :
    kink.numSeifertCircles kinkOrientation = 2 ∧ kinkNeg.numSeifertCircles kinkNegOrientation = 2 ∧
      twoCrossingUnknot.numSeifertCircles twoCrossingUnknotOrientation = 3 := by
  decide

/-- Value. Every component without crossings is a Seifert circle, and the empty diagram has
none. -/
theorem numSeifertCircles_unlink :
    (Example.unlink 0).numSeifertCircles (unlinkOrientation 0 fun _ => true) = 0 ∧
      (Example.unlink 1).numSeifertCircles (unlinkOrientation 1 fun _ => true) = 1 ∧
      (Example.unlink 3).numSeifertCircles (unlinkOrientation 3 fun _ => false) = 3 := by
  decide

/-- Value. The closed braid diagram of `σ₁³` on two strands has two Seifert circles, that of
`σ₁ σ₂⁻¹` on three strands three, and that of `σ₁` on three strands three, one of which is a
component without crossings. -/
theorem numSeifertCircles_closureDiagram :
    (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]).numSeifertCircles
        (Braid.closureOrientation _) = 2 ∧
      (Braid.closureDiagram (n := 3) [(0, true), (1, false)]).numSeifertCircles
        (Braid.closureOrientation _) = 3 ∧
      (Braid.closureDiagram (n := 3) [(0, true)]).numSeifertCircles
        (Braid.closureOrientation _) = 3 := by
  decide

/-- Property. Reversing all strands does not change the number of Seifert circles. -/
theorem numSeifertCircles_reverse (D : PD) (o : D.Orientation) :
    D.numSeifertCircles (BasicTest.reverse o) = D.numSeifertCircles o := by
  unfold numSeifertCircles
  rw [SeifertResolutionSanity.seifertResolution_reverse]

end SeifertCirclesSanity

end PD

end Diagram
