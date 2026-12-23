/-
Standard link diagrams as codes.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar

/-!
# Standard link diagrams

The codes of a few standard diagrams, for use in tests: the empty diagram, the round circle and
the crossingless diagrams of the unlinks, the two diagrams of the unknot with one crossing, a
diagram of the unknot with two crossings which is not alternating, the Hopf link, the two
trefoils, the figure-eight knot, the Whitehead link and the knot `8_19`.
-/

namespace Diagram

namespace Example

/-- The empty diagram: no crossings and no components. -/
def empty : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 0⟩

/-- The crossingless diagram of the unlink with `k` components: `k` disjoint simple closed
curves. -/
def unlink (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩

/-- The round circle: the diagram of the unknot without crossings. -/
def unknot : PD := unlink 1

/-- The diagram of the unknot with one positive crossing. -/
def kink : PD := ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The diagram of the unknot with one negative crossing. -/
def kinkNeg : PD := ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩

/-- A diagram of the unknot with two crossings, one strand passing over the other at both. -/
def twoCrossingUnknot : PD :=
  ⟨2, twoCrossingUnknotEdge, twoCrossingUnknotEdge_edge, twoCrossingUnknotEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the Hopf link, with two crossings. -/
def hopf : PD := ⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the left-handed trefoil: three crossings, all negative. -/
def trefoilLeft : PD := ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the right-handed trefoil: three crossings, all positive. -/
def trefoilRight : PD := ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the figure-eight knot, with four crossings. -/
def figureEight : PD :=
  ⟨4, figureEightEdge, figureEightEdge_edge, figureEightEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the Whitehead link, with five crossings: two components, one of which
crosses itself once. -/
def whitehead : PD :=
  ⟨5, whiteheadEdge, whiteheadEdge_edge, whiteheadEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the knot `8_19`, with eight crossings, all positive. -/
def knot819 : PD := ⟨8, knot819Edge, knot819Edge_edge, knot819Edge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-! ### Orientations -/

/-- The directions in which, at every crossing `c`, the two strands leave at the darts `k c` and
`k c + 1`, and so arrive at the two other darts. -/
def outOf {n : ℕ} (k : Fin n → ZMod 4) (d : Fin n × ZMod 4) : Bool :=
  decide (d.2 = k d.1 ∨ d.2 = k d.1 + 1)

/-- The orientation of a crossingless diagram with prescribed directions of its circles. -/
def unlinkOrientation (k : ℕ) (dir : Fin k → Bool) : (unlink k).Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, dir⟩

/-- An orientation of the diagram of the unknot with one positive crossing. -/
def kinkOrientation : kink.Orientation :=
  ⟨outOf fun _ => 1, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the diagram of the unknot with one negative crossing. -/
def kinkNegOrientation : kinkNeg.Orientation :=
  ⟨outOf fun _ => 1, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the diagram of the unknot with two crossings. -/
def twoCrossingUnknotOrientation : twoCrossingUnknot.Orientation :=
  ⟨outOf fun c => if c.1 = 0 then 1 else 2, by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the Hopf link diagram for which both crossings are positive. -/
def hopfOrientation : hopf.Orientation :=
  ⟨outOf fun c => if c.1 = 0 then 1 else 3, by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the Hopf link diagram for which both crossings are negative: the
orientation `hopfOrientation` with one component reversed. -/
def hopfOrientationNeg : hopf.Orientation :=
  ⟨outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the diagram of the left-handed trefoil. -/
def trefoilLeftOrientation : trefoilLeft.Orientation :=
  ⟨outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- The opposite orientation of the diagram of the left-handed trefoil. -/
def trefoilLeftOrientationRev : trefoilLeft.Orientation :=
  ⟨outOf fun _ => 0, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the diagram of the right-handed trefoil. -/
def trefoilRightOrientation : trefoilRight.Orientation :=
  ⟨outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- The opposite orientation of the diagram of the right-handed trefoil. -/
def trefoilRightOrientationRev : trefoilRight.Orientation :=
  ⟨outOf fun _ => 0, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the diagram of the figure-eight knot. -/
def figureEightOrientation : figureEight.Orientation :=
  ⟨outOf fun c => if c.1 < 2 then 1 else 2, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the diagram of the knot `8_19`. -/
def knot819Orientation : knot819.Orientation :=
  ⟨outOf fun _ => 1, by decide, by decide, fun i => i.elim0⟩

end Example

end Diagram
