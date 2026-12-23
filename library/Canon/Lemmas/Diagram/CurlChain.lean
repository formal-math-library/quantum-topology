/-
Diagrams with curls and sums of diagrams, for tests about the regions of a diagram.
-/
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Diagram.ConnectSum

/-!
# A chain of curls, a trefoil with a curl, a sum of two trefoils and two separate curls

Diagrams for tests about the regions of a diagram.  The first three are put together from the
standard codes by `Diagram.PD.connectSum`.

* `Diagram.Example.curlChain`: three curls in a row, a diagram of the unknot with three crossings
  in which no arc joins the middle crossing to itself.
* `Diagram.Example.curledTrefoil`: the standard diagram of the left-handed trefoil with a curl
  added on one arc; the curl is its last crossing.
* `Diagram.Example.squareKnot`: the connected sum of the standard diagrams of the left-handed and
  the right-handed trefoil, a diagram of the square knot with six crossings.
* `Diagram.Example.twoCurls`: two curls side by side, a diagram of the unlink of two components in
  two pieces, each with one crossing.
-/

namespace Diagram

namespace Example

open LinkPoly

/-- A chain of three curls: a diagram of the unknot with three crossings in a row.  The crossings
`0` and `2` each have a lobe of their own, an arc that leaves the crossing and comes back to it;
the middle crossing `1` is joined to each of the other two by two arcs. -/
def curlChain : PD :=
  (HomflyExample.kinkPos.connectSum (⟨0, Nat.one_pos⟩, 0) HomflyExample.kinkPos
    (⟨0, Nat.one_pos⟩, 0)).connectSum (⟨1, by decide⟩, 2) HomflyExample.kinkPos
    (⟨0, Nat.one_pos⟩, 0)

/-- The standard diagram of the left-handed trefoil with a curl added on one arc: a diagram of
the trefoil with four crossings, the crossings `0`, `1`, `2` of the trefoil and the crossing `3`
of the curl. -/
def curledTrefoil : PD :=
  HomflyExample.trefoilLeft.connectSum (⟨0, by decide⟩, 0) HomflyExample.kinkNeg
    (⟨0, Nat.one_pos⟩, 0)

/-- The chain of three curls has three crossings. -/
theorem curlChain_numCrossings : curlChain.numCrossings = 3 := rfl

/-- The chain of three curls is a planar code. -/
theorem curlChain_isPlanar : curlChain.IsPlanar := by decide +kernel

/-- The chain of three curls is a diagram with one component. -/
theorem curlChain_numComponents : curlChain.numComponentsB = 1 := by decide +kernel

/-- The outer crossings of the chain of three curls are joined to themselves by an arc, the middle
crossing is not. -/
theorem curlChain_edge_fst (c : curlChain.Crossing) :
    (∃ k : ZMod 4, (curlChain.edge (c, k)).1 = c) ↔ c.val ≠ 1 := by
  revert c
  decide +kernel

/-- The trefoil with a curl has four crossings. -/
theorem curledTrefoil_numCrossings : curledTrefoil.numCrossings = 4 := rfl

/-- The trefoil with a curl is a planar code. -/
theorem curledTrefoil_isPlanar : curledTrefoil.IsPlanar := by decide +kernel

/-- The trefoil with a curl is a diagram with one component. -/
theorem curledTrefoil_numComponents : curledTrefoil.numComponentsB = 1 := by decide +kernel

/-- The connected sum of the standard diagrams of the left-handed and of the right-handed trefoil:
a diagram of the square knot with six crossings, the crossings `0`, `1`, `2` of the first trefoil
and the crossings `3`, `4`, `5` of the second. -/
def squareKnot : PD :=
  HomflyExample.trefoilLeft.connectSum (⟨0, by decide⟩, 0) HomflyExample.trefoilRight
    (⟨0, by decide⟩, 0)

/-- The diagram of the square knot has six crossings. -/
theorem squareKnot_numCrossings : squareKnot.numCrossings = 6 := rfl

/-- The diagram of the square knot is a planar code. -/
theorem squareKnot_isPlanar : squareKnot.IsPlanar := by decide +kernel

/-- The diagram of the square knot has one component. -/
theorem squareKnot_numComponents : squareKnot.numComponentsB = 1 := by decide +kernel

/-- The arcs of two curls side by side: at each of the two crossings an arc joins the darts `0`
and `1` and another arc joins the darts `2` and `3`. -/
def twoCurlsEdge (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  (d.1, if d.2 = 0 then 1 else if d.2 = 1 then 0 else if d.2 = 2 then 3 else 2)

/-- `twoCurlsEdge` exchanges the two ends of every arc. -/
theorem twoCurlsEdge_edge : ∀ d, twoCurlsEdge (twoCurlsEdge d) = d := by decide

/-- The two ends of an arc of `twoCurlsEdge` are different darts. -/
theorem twoCurlsEdge_ne : ∀ d, twoCurlsEdge d ≠ d := by decide

/-- The arcs of two curls side by side are planar. -/
instance isPlanarPairing_twoCurlsEdge : Fact (IsPlanarPairing twoCurlsEdge) :=
  ⟨by decide⟩

/-- Two curls side by side: a diagram of the unlink of two components with two crossings, in two
pieces, each of them a diagram of the unknot with one crossing. -/
def twoCurls : PD :=
  ⟨2, twoCurlsEdge, twoCurlsEdge_edge, twoCurlsEdge_ne, PD.overOfOdd (fun _ => true),
    PD.overOfOdd_rot _, 0⟩

/-- Two curls side by side form a planar code in two pieces with two components. -/
theorem twoCurls_isPlanar :
    twoCurls.IsPlanar ∧ twoCurls.numPieces = 2 ∧ twoCurls.numComponentsB = 2 := by
  decide

end Example

end Diagram
