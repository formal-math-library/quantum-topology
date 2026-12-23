/-
The oriented planar arc diagram that an oriented tangle diagram is outside its crossings.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram
import Canon.BarNatan.OrientedTangleDiagram

/-!
# Oriented tangle diagrams outside their crossings

Outside small disks around its crossings an oriented tangle diagram is an oriented planar arc
diagram, and it is determined by this arc diagram together with the over strands and the
directions at the crossings.  Placing oriented tangle diagrams into the holes of an oriented
planar arc diagram therefore comes down to placing oriented planar arc diagrams into holes; this
file states it in that form, as a relation between records, for the proofs about composite
diagrams.

## Main definitions

* `BarNatan.OrientedTangleDiagram.outside`: the record of the oriented planar arc diagram that
  an oriented tangle diagram is outside small disks around its crossings.
* `BarNatan.OrientedTangleDiagram.ofOutside`: the oriented tangle diagram with a given oriented
  planar arc diagram outside its crossings.
* `BarNatan.OrientedPlanarArcCode.IsActOriented`: an oriented tangle diagram is, outside its
  crossings, a result of placing the oriented planar arc diagrams of given pieces into the
  holes of an oriented planar arc diagram.
-/

namespace BarNatan

/-- The string of in and out symbols read counterclockwise along a small circle around a
crossing, starting at the dart `0`, when `st p` tells whether the strand at the dart `p` is
directed away from the crossing: a strand enters the small disk where it arrives at the
crossing. -/
def dartString (st : Fin 4 → Bool) : List Bool := [!st 0, !st 1, !st 2, !st 3]

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- The directions that strings of in and out symbols prescribe at the marked points are the
directions of the strands of an oriented tangle diagram, when the strings along the small circles
around the crossings are read off from the diagram. -/
theorem isStart_dartString (T : OrientedTangleDiagram s)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :
    ArcDiagram.isStart (fun c => dartString fun p => T.start (Sum.inr ⟨c, p⟩)) s x =
      T.start x := by
  rcases x with q | ⟨c, p⟩
  · exact (T.start_outer q).symm
  · match p with
    | ⟨0, _⟩ => exact Bool.not_not _
    | ⟨1, _⟩ => exact Bool.not_not _
    | ⟨2, _⟩ => exact Bool.not_not _
    | ⟨3, _⟩ => exact Bool.not_not _

/-- The record of the oriented planar arc diagram that an oriented tangle diagram is outside
small disks around its crossings: its holes are these small disks, and the string read along
the boundary of each of them tells where the strands arrive at the crossing. -/
def outside (T : OrientedTangleDiagram s) :
    OrientedPlanarArcCode (Fin T.numCrossings)
      (fun c => dartString fun p => T.start (Sum.inr ⟨c, p⟩)) s :=
  .mk (.mk T.arcs T.regions T.region T.base T.sides T.isRegions) T.left T.left_mem
    (fun x => (T.isStart_dartString _).trans
      ((T.start_pair x).trans (congrArg (!·) (T.isStart_dartString x).symm)))

/-- The directions of the strands at the marked points of a diagram with `n` crossings whose
ends are directed as the string `s` says, the strand at the dart `p` of the crossing `c` being
directed away from the crossing iff `st c p`. -/
def dartStart {n : ℕ} (s : List Bool) (st : Fin n → Fin 4 → Bool) :
    ArcEnd (Fin n) (fun _ => 4) s.length → Bool :=
  Sum.elim (fun q => s.get q) (fun y => st y.1 y.2)

/-- The directions that strings of in and out symbols prescribe at the marked points, when the
strings along the small circles around the crossings are those of given directions at the
darts. -/
theorem isStart_dartString_eq {n : ℕ} (st : Fin n → Fin 4 → Bool)
    (x : ArcEnd (Fin n) (fun _ => 4) s.length) :
    ArcDiagram.isStart (fun c => dartString (st c)) s x = dartStart s st x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · match p with
    | ⟨0, _⟩ => exact Bool.not_not _
    | ⟨1, _⟩ => exact Bool.not_not _
    | ⟨2, _⟩ => exact Bool.not_not _
    | ⟨3, _⟩ => exact Bool.not_not _

/-- The oriented tangle diagram with `n` crossings which, outside small disks around its
crossings, is the oriented planar arc diagram with the record `F`; the strand at the dart `p` of
the crossing `c` is directed away from the crossing iff `st c p`, and the strand through the
darts `1` and `3` of `c` passes over iff `oddOver c`. -/
def ofOutside {n : ℕ} (st : Fin n → Fin 4 → Bool) (hst : ∀ c p, st c (p + 2) = !st c p)
    (F : OrientedPlanarArcCode (Fin n) (fun c => dartString (st c)) s) (oddOver : Fin n → Bool) :
    OrientedTangleDiagram s where
  numCrossings := n
  arcs := F.toPlanarArcCode.toArcDiagram
  oddOver := oddOver
  regions := F.toPlanarArcCode.regions
  region := F.toPlanarArcCode.region
  base := F.toPlanarArcCode.base
  sides := F.toPlanarArcCode.sides
  isRegions := F.toPlanarArcCode.isRegions
  start := dartStart s st
  start_pair := fun x => (isStart_dartString_eq st _).symm.trans
    ((F.oriented x).trans (congrArg (fun b => !b) (isStart_dartString_eq st x)))
  start_opp := hst
  start_outer := fun _ => rfl
  left := F.left
  left_mem := F.left_mem

end OrientedTangleDiagram

/-- The oriented tangle diagram `U` is, outside small disks around its crossings, a result of
placing into the holes of the oriented planar arc diagram with the record `D` the oriented planar
arc diagrams that the oriented tangle diagrams `T i` are outside their crossings
(`BarNatan.OrientedPlanarArcCode.IsSubst`), and its crossings are those of `T 0`, followed by
those of `T 1`, and so on, with their over strands and the directions of the strands at their
darts.  The records `BarNatan.OrientedPlanarArcCode.composite` of the diagram obtained by placing
the `T i` into the holes of `D` are of this form, and every `U` of this form is one of them up
to the numbering of its regions and of its closed curves without crossings. -/
def OrientedPlanarArcCode.IsActOriented {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (U : OrientedTangleDiagram s) : Prop :=
  ∃ F : OrientedPlanarArcCode (Fin (∑ i, (T i).numCrossings))
      (fun c => dartString fun p =>
        (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)) s,
    D.IsSubst (fun i => (T i).outside) finSigmaFinEquiv F ∧
    U = OrientedTangleDiagram.ofOutside (n := ∑ i, (T i).numCrossings)
      (fun c p => (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩))
      (fun c p => (T (finSigmaFinEquiv.symm c).1).start_opp (finSigmaFinEquiv.symm c).2 p) F
      (fun c => (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2)

end BarNatan
