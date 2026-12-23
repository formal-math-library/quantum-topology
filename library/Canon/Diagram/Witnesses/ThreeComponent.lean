/-
A diagram of a link with three components, with prescribed linking numbers and writhes.
-/
import Canon.Diagram.Witnesses.Standard

/-!
# A diagram of a framed link with three components

The code `Diagram.Example.threeComponent` draws a link with three components, for tests of linking
numbers and of framings read off a diagram.  Its first two components cross each other four
times, at positive crossings, and form the closure of a braid on two strands with four crossings.
The third component is a circle around two strands of the first which run in opposite directions:
it crosses the first component four times, at two positive and two negative crossings, and it
does not meet the second component.  The first component has moreover six positive curls and the
third one negative curl, so that the writhes of the three components are `6`, `0` and `-1`.

The crossings are numbered as follows: `0` to `3` are the crossings of the first two components,
`4` to `9` the curls of the first component, `10` to `13` the crossings of the first and the third
component, and `14` is the curl of the third component.  At every crossing the darts `0` and `2`
lie on the over strand, and a strand leaves the crossing at the dart `0`.
-/

namespace Diagram

namespace Example

/-- The arcs of the diagram `threeComponent`. -/
def threeComponentEdge : Fin 15 × ZMod 4 → Fin 15 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 2)
  | (0, 2) => (11, 3)
  | (0, 3) => (3, 0)
  | (1, 0) => (2, 3)
  | (1, 1) => (2, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (0, 0)
  | (2, 0) => (3, 3)
  | (2, 1) => (3, 2)
  | (2, 2) => (1, 1)
  | (2, 3) => (1, 0)
  | (3, 0) => (0, 3)
  | (3, 1) => (4, 2)
  | (3, 2) => (2, 1)
  | (3, 3) => (2, 0)
  | (4, 0) => (4, 3)
  | (4, 1) => (5, 2)
  | (4, 2) => (3, 1)
  | (4, 3) => (4, 0)
  | (5, 0) => (5, 3)
  | (5, 1) => (6, 2)
  | (5, 2) => (4, 1)
  | (5, 3) => (5, 0)
  | (6, 0) => (6, 3)
  | (6, 1) => (7, 2)
  | (6, 2) => (5, 1)
  | (6, 3) => (6, 0)
  | (7, 0) => (7, 3)
  | (7, 1) => (8, 2)
  | (7, 2) => (6, 1)
  | (7, 3) => (7, 0)
  | (8, 0) => (8, 3)
  | (8, 1) => (9, 2)
  | (8, 2) => (7, 1)
  | (8, 3) => (8, 0)
  | (9, 0) => (9, 3)
  | (9, 1) => (10, 3)
  | (9, 2) => (8, 1)
  | (9, 3) => (9, 0)
  | (10, 0) => (11, 2)
  | (10, 1) => (13, 2)
  | (10, 2) => (14, 3)
  | (10, 3) => (9, 1)
  | (11, 0) => (12, 1)
  | (11, 1) => (12, 0)
  | (11, 2) => (10, 0)
  | (11, 3) => (0, 2)
  | (12, 0) => (11, 1)
  | (12, 1) => (11, 0)
  | (12, 2) => (13, 0)
  | (12, 3) => (13, 3)
  | (13, 0) => (12, 2)
  | (13, 1) => (14, 2)
  | (13, 2) => (10, 1)
  | (13, 3) => (12, 3)
  | (14, 0) => (14, 1)
  | (14, 1) => (14, 0)
  | (14, 2) => (13, 1)
  | (14, 3) => (10, 2)

instance : Fact (Diagram.IsPlanarPairing threeComponentEdge) := ⟨by decide +kernel⟩

/-- `threeComponentEdge` exchanges the two ends of every arc. -/
theorem threeComponentEdge_edge : ∀ d, threeComponentEdge (threeComponentEdge d) = d := by decide

/-- The two ends of an arc of `threeComponentEdge` are different darts. -/
theorem threeComponentEdge_ne : ∀ d, threeComponentEdge d ≠ d := by decide

/-- A diagram with fifteen crossings of a link with three components: the first two components
cross four times, the third is a circle around two strands of the first, the first has six curls
and the third has one. -/
def threeComponent : PD :=
  ⟨15, threeComponentEdge, threeComponentEdge_edge, threeComponentEdge_ne,
    PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩

/-- The orientation of `threeComponent` in which the first two components run the same way
through their four crossings, which are then positive, and the curls of the first and of the
third component are positive and negative. -/
def threeComponentOrientation : threeComponent.Orientation :=
  ⟨outOf fun c => if c.1 = 11 ∨ c.1 = 12 ∨ c.1 = 14 then 3 else 0, by decide, by decide,
    fun i => i.elim0⟩

/-- The code `threeComponent` can be drawn on the sphere. -/
theorem threeComponent_isPlanar : threeComponent.IsPlanar := by decide +kernel

end Example

end Diagram
