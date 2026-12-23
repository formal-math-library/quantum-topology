/-
Connected, reducible and reduced link diagrams.
-/
import Canon.Diagram.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Connected, reducible and reduced diagrams

Three properties of the picture drawn by the code of a link diagram.

## Main definitions

* `Diagram.PD.IsConnected`: the picture is in one piece.
* `Diagram.PD.IsReducible`: cutting out some crossing leaves a picture in several pieces; the
  diagrams without such a crossing are the ones called reduced in the cut sense.
* `Diagram.PD.IsNugatory`: a crossing at which fewer than four distinct faces meet.
* `Diagram.PD.IsReduced`: no crossing is nugatory.

For connected diagrams a crossing is nugatory exactly when cutting it out disconnects the
picture, so the two ways of saying that a diagram is reduced agree there; a diagram in several
pieces with a crossing is always reducible, and may well have no nugatory crossing.
-/

namespace Diagram

namespace PD

/-- A diagram is connected when its picture is in one piece: there is no component without
crossings and the graph whose vertices are the crossings, two of them adjacent when an arc joins
them, is connected; or there is no crossing at all and the diagram is a single closed curve.

See more: purcell-hyperbolic-knot-theory p.237
Convention: a component without crossings is a piece of its own, so the round circle is connected; the diagram with no component is not connected. -/
def IsConnected (D : PD) : Prop :=
  (D.numCrossings = 0 ∧ D.loops = 1) ∨
    (D.loops = 0 ∧
      (SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c').Connected)

instance (D : PD) : Decidable D.IsConnected := by
  unfold IsConnected
  infer_instance

/-- The crossings other than `c` that can be reached from `c'` along at most `k` arcs without
passing through `c`. -/
def ballAvoiding (D : PD) (c c' : D.Crossing) : ℕ → Finset D.Crossing
  | 0 => {c'}
  | k + 1 => D.ballAvoiding c c' k ∪
      ((D.ballAvoiding c c' k).biUnion fun x => Finset.univ.image fun i => (D.edge (x, i)).1).erase c

/-- The number of pieces of the picture that is left when a small disc about the crossing `c` is
cut out of the diagram: the pieces that still contain a crossing, the arcs that leave `c` and come
back to `c`, and the components without crossings. -/
def numPiecesWithout (D : PD) (c : D.Crossing) : ℕ :=
  ((Finset.univ.erase c).image fun c' => D.ballAvoiding c c' D.numCrossings).card +
    (Finset.univ.filter fun i : ZMod 4 => (D.edge (c, i)).1 = c).card / 2 + D.loops

/-- A diagram is reducible when cutting out a small disc about one of its crossings leaves a
picture that is not in one piece.  A diagram that is not reducible is called reduced in the
sources that use this test.

See more: cdm-vassiliev-book p.22
Convention: the source treats knot diagrams; for every diagram the test is that the picture left is not in one piece, so a diagram in several pieces is reducible as soon as it has a crossing. -/
def IsReducible (D : PD) : Prop := ∃ c, 1 < D.numPiecesWithout c

instance (D : PD) : Decidable D.IsReducible := by
  unfold IsReducible
  infer_instance

/-- A crossing is nugatory when fewer than four distinct faces of the diagram meet at it.  The four
corners at a crossing `c` correspond to its four darts: the dart `(c, i)` stands for the corner
between `(c, i - 1)` and `(c, i)`, and the cycle of the face permutation through `(c, i)` runs
along the boundary of the face that contains this corner.  So `c` is nugatory when two of its
darts lie on one such cycle.

See more: kindred-geometric-flyping p.4
Convention: the faces at a crossing are read off the cycles of the face permutation. -/
def IsNugatory (D : PD) (c : D.Crossing) : Prop :=
  ∃ i j : ZMod 4, i ≠ j ∧ (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j)

instance (D : PD) (c : D.Crossing) : Decidable (D.IsNugatory c) := by
  unfold IsNugatory
  infer_instance

/-- A diagram is reduced when none of its crossings is nugatory.

See more: kindred-geometric-flyping p.4 -/
def IsReduced (D : PD) : Prop := ∀ c, ¬ D.IsNugatory c

instance (D : PD) : Decidable D.IsReduced := by
  unfold IsReduced
  infer_instance

end PD

end Diagram
