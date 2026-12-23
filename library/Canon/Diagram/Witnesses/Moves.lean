/-
Link diagrams for tests of the Reidemeister moves.
-/
import Canon.Diagram.Witnesses.Standard
import Mathlib.Data.Fin.VecNotation

/-!
# Diagrams that differ by Reidemeister moves

Codes of small diagrams which differ from the standard ones by a single move, or which just fail
to: circles with two curls on the same side or on opposite sides, two overlapping circles, the
trefoil diagram with one crossing changed and the diagram with three curls into which a third
move turns it, and the arcs of a curve on the torus with a face with two sides, which no diagram
has.  Some of them are also given with a direction.
-/

namespace Diagram

namespace Example

/-- The arcs of a circle with two curls, one on each side: one arc joins the darts `0` and `1` of
the first crossing, one the darts `2` and `3` of the second, and two arcs join the crossings. -/
def oppositeCurlsEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (1, 0)
  | (0, 3) => (1, 1)
  | (1, 0) => (0, 2)
  | (1, 1) => (0, 3)
  | (1, 2) => (1, 3)
  | (1, 3) => (1, 2)

instance : Fact (Diagram.IsPlanarPairing oppositeCurlsEdge) := ⟨by decide⟩

/-- `oppositeCurlsEdge` exchanges the two ends of every arc. -/
theorem oppositeCurlsEdge_edge : ∀ d, oppositeCurlsEdge (oppositeCurlsEdge d) = d := by decide

/-- The two ends of an arc of `oppositeCurlsEdge` are different darts. -/
theorem oppositeCurlsEdge_ne : ∀ d, oppositeCurlsEdge d ≠ d := by decide

/-- The arcs of a triangle with a curl at each corner: at each crossing one arc joins the darts
`1` and `2`, and three arcs join the crossings in a ring. -/
def threeCurlsEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 3)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (1, 2)
  | (1, 2) => (1, 1)
  | (1, 3) => (2, 0)
  | (2, 0) => (1, 3)
  | (2, 1) => (2, 2)
  | (2, 2) => (2, 1)
  | (2, 3) => (0, 0)

instance : Fact (Diagram.IsPlanarPairing threeCurlsEdge) := ⟨by decide⟩

/-- `threeCurlsEdge` exchanges the two ends of every arc. -/
theorem threeCurlsEdge_edge : ∀ d, threeCurlsEdge (threeCurlsEdge d) = d := by decide

/-- The two ends of an arc of `threeCurlsEdge` are different darts. -/
theorem threeCurlsEdge_ne : ∀ d, threeCurlsEdge d ≠ d := by decide

/-- The arcs of a circle that passes twice through two crossings in the same order: two arcs
join the crossings and bound a face with two sides, but the table cannot be drawn on the
sphere. -/
def virtualBigonEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 2)
  | (0, 1) => (1, 1)
  | (0, 2) => (1, 3)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 1)
  | (1, 2) => (0, 0)
  | (1, 3) => (0, 2)

/-- `virtualBigonEdge` exchanges the two ends of every arc. -/
theorem virtualBigonEdge_edge : ∀ d, virtualBigonEdge (virtualBigonEdge d) = d := by decide

/-- The two ends of an arc of `virtualBigonEdge` are different darts. -/
theorem virtualBigonEdge_ne : ∀ d, virtualBigonEdge d ≠ d := by decide

/-- Two circles that overlap, one lying on top of the other: a diagram of the unlink of two
components with two crossings.  It has the arcs of the Hopf link diagram, with the second
crossing changed. -/
def splitPair : PD := ⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd ![true, false], PD.overOfOdd_rot _, 0⟩

/-- A circle with two positive curls on the same side: the arcs of `twoCrossingUnknot`, with the
second crossing changed. -/
def sameCurls : PD :=
  ⟨2, twoCrossingUnknotEdge, twoCrossingUnknotEdge_edge, twoCrossingUnknotEdge_ne, PD.overOfOdd ![true, false], PD.overOfOdd_rot _, 0⟩

/-- A circle with a negative curl on one side and a positive curl on the other side. -/
def oppositeCurls : PD :=
  ⟨2, oppositeCurlsEdge, oppositeCurlsEdge_edge, oppositeCurlsEdge_ne, PD.overOfOdd ![false, true], PD.overOfOdd_rot _, 0⟩

/-- A circle with two positive curls, one on each side.  Two arcs join its two crossings, and one
of them passes over at both ends, but the two arcs do not bound a face. -/
def oppositeCurlsPos : PD :=
  ⟨2, oppositeCurlsEdge, oppositeCurlsEdge_edge, oppositeCurlsEdge_ne, PD.overOfOdd ![true, true], PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the trefoil with its first crossing changed: a diagram of the unknot
with three crossings, in which no face has one side. -/
def trefoilChanged : PD := ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd ![false, true, true], PD.overOfOdd_rot _, 0⟩

/-- A triangle with a curl at each corner: the diagram of the unknot into which `trefoilChanged`
turns when one strand is moved across the crossing of the other two. -/
def threeCurls : PD :=
  ⟨3, threeCurlsEdge, threeCurlsEdge_edge, threeCurlsEdge_ne, PD.overOfOdd ![false, true, true], PD.overOfOdd_rot _, 0⟩

/-- The crossingless circle with the direction `b`. -/
def unknotOriented (b : Bool) : Σ D : PD, D.Orientation :=
  ⟨unknot, ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => b⟩⟩

/-- A direction on the arcs of `kinkEdge`: the strand leaves the crossing at the darts `0` and `3`. -/
def kinkOut : Fin 1 × ZMod 4 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (0, 2) => false
  | (0, 3) => true

/-- The diagram of the unknot with one positive crossing, with a direction. -/
def kinkOriented : Σ D : PD, D.Orientation := ⟨kink, ⟨kinkOut, by decide, by decide, fun i => i.elim0⟩⟩

/-- The diagram of the unknot with one negative crossing, with a direction. -/
def kinkNegOriented : Σ D : PD, D.Orientation :=
  ⟨kinkNeg, ⟨kinkOut, by decide, by decide, fun i => i.elim0⟩⟩

/-- A direction on the arcs of `twoCrossingUnknotEdge`. -/
def twoCrossingUnknotOut : Fin 2 × ZMod 4 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (0, 2) => false
  | (0, 3) => true
  | (1, 0) => true
  | (1, 1) => true
  | (1, 2) => false
  | (1, 3) => false

/-- The diagram of the unknot with two crossings, with a direction. -/
def twoCrossingUnknotOriented : Σ D : PD, D.Orientation :=
  ⟨twoCrossingUnknot, ⟨twoCrossingUnknotOut, by decide, by decide, fun i => i.elim0⟩⟩

/-- A direction on the arcs of `trefoilEdge`, and also of `threeCurlsEdge`: the strands leave each crossing at the darts `0` and `1`. -/
def trefoilOut : Fin 3 × ZMod 4 → Bool
  | (0, 0) => true
  | (0, 1) => true
  | (0, 2) => false
  | (0, 3) => false
  | (1, 0) => true
  | (1, 1) => true
  | (1, 2) => false
  | (1, 3) => false
  | (2, 0) => true
  | (2, 1) => true
  | (2, 2) => false
  | (2, 3) => false

/-- The trefoil diagram with its first crossing changed, with a direction. -/
def trefoilChangedOriented : Σ D : PD, D.Orientation :=
  ⟨trefoilChanged, ⟨trefoilOut, by decide, by decide, fun i => i.elim0⟩⟩

/-- The triangle with three curls, with a direction. -/
def threeCurlsOriented : Σ D : PD, D.Orientation :=
  ⟨threeCurls, ⟨trefoilOut, by decide, by decide, fun i => i.elim0⟩⟩

end Example


end Diagram
