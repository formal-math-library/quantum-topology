/-
Placing tangle diagrams into the holes of a planar arc diagram.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.BarNatan.TangleDiagram

/-!
# Tangle diagrams in the holes of a planar arc diagram

A planar arc diagram with `d` holes acts on tangle diagrams: tangle diagrams `T 0`, ...,
`T (d - 1)`, of which `T i` has as many ends as the hole `i` has marked points, are placed into
the holes, base point on base point, and the arcs of the planar arc diagram join their ends.  The
result is a tangle diagram in the output disk.  Nothing is directed here: the diagrams are those
of `BarNatan.TangleDiagram`, and the planar arc diagrams those of `BarNatan.PlanarArcDiagram`,
given by their records.

## Main definitions

* `BarNatan.TangleDiagram.Iso`: two records are records of one tangle diagram.
* `BarNatan.PlanarArcCode.IsPlacement`: a tangle diagram is the result of placing tangle diagrams
  into the holes of a planar arc diagram.

## Implementation notes

Oriented tangle diagrams in the holes of an oriented planar arc diagram are
`BarNatan.OrientedPlanarArcCode.IsActOriented`; forgetting the directions turns that relation
into the one of this file.
-/

namespace BarNatan

namespace TangleDiagram

variable {k : ℕ}

/-- Two records of one tangle diagram: they differ by a renumbering `e` of the crossings
together with a rotation `r c` of the numbering of the four darts at each crossing `c`, by a
renumbering `eL` of the closed curves without crossings and by a renumbering `eR` of the
regions, which carry arcs to arcs, over strands to over strands, the regions at the marked
points and at the base point of the disk to the regions there, and the closed curves to closed
curves with the same sides. -/
def Iso (T T' : TangleDiagram k) : Prop :=
  ∃ (e : Fin T.numCrossings ≃ Fin T'.numCrossings) (r : Fin T.numCrossings → Fin 4)
    (eL : Fin T.arcs.loops ≃ Fin T'.arcs.loops) (eR : Fin T.regions ≃ Fin T'.regions),
    (∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x)) ∧
    (∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
    (∀ x, T'.region (relabel e r x) = eR (T.region x)) ∧
    T'.base none = eR (T.base none) ∧
    ∀ l, T'.sides (eL l) = (T.sides l).map eR

/-- The record of the planar arc diagram that a tangle diagram is outside small disks around its
crossings: its holes are these small disks, each with the four darts of its crossing as marked
points. -/
def outside (T : TangleDiagram k) : PlanarArcCode (Fin T.numCrossings) (fun _ => 4) k :=
  .mk T.arcs T.regions T.region T.base T.sides T.isRegions

/-- The tangle diagram with `n` crossings which, outside small disks around its crossings, is
the planar arc diagram with the record `F`; the strand through the darts `1` and `3` of the
crossing `c` passes over iff `oddOver c`. -/
def ofOutside {n : ℕ} (F : PlanarArcCode (Fin n) (fun _ => 4) k) (oddOver : Fin n → Bool) :
    TangleDiagram k where
  numCrossings := n
  arcs := F.toArcDiagram
  oddOver := oddOver
  regions := F.regions
  region := F.region
  base := F.base
  sides := F.sides
  isRegions := F.isRegions

end TangleDiagram

/-- The tangle diagram `U` is the result of placing the tangle diagram `T i` into the hole `i`
of the planar arc diagram with the record `D`, for every `i`, base point on base point: the ends
of `T i` are joined, in their order from the base point, to the arcs of `D` that meet the
boundary of the hole `i`.  The crossings of `U` are those of `T 0`, followed by those of `T 1`,
and so on, with their over strands; and outside small disks around the crossings `U` is the
result of placing into the holes of `D` the planar arc diagrams that the `T i` are outside
their crossings: its arcs are the curves made of arcs of `D` and of the `T i` joined along the
boundaries of the holes, its regions are the regions of `D` and of the `T i` glued along these
boundaries, and its closed curves without crossings are those of `D`, those of the `T i` and
the closed curves made of arcs of `D` and of the `T i` (`BarNatan.PlanarArcCode.IsSubst`).
Every family of pieces has a result, and two results are records of one diagram. -/
def PlanarArcCode.IsPlacement {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcCode (Fin d) ks k)
    (T : ∀ i, TangleDiagram (ks i)) (U : TangleDiagram k) : Prop :=
  ∃ F : PlanarArcCode (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k,
    D.IsSubst (fun i => (T i).outside) finSigmaFinEquiv F ∧
    U = TangleDiagram.ofOutside F
      (fun c => (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2)

end BarNatan
