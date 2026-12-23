/-
Tangle diagrams in a disk: crossings, the arcs between them and the regions of the disk.
-/
import Canon.BarNatan.PlanarArcDiagram
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tangle diagrams in a disk

A tangle diagram in a based disk is a picture of strands that cross each other in finitely many
points, with an over strand chosen at each crossing, taken up to planar isotopy.  Outside small
disks around the crossings the picture is a planar arc diagram whose holes are these small
disks, each with four marked points.  A picture is recorded here by its crossings, by the planar
arc diagram outside them, which is the pairing of the marked points by the arcs, the number of
closed curves without crossings and the regions into which the arcs cut the disk, and by the
over strands.

## Main definitions

* `BarNatan.TangleDiagram`: records of unoriented tangle diagrams with `k` ends in a based disk.
* `BarNatan.TangleDiagram.ofTable`: the diagram without closed curves given by the table of its
  arcs and the table of its regions.
-/

namespace BarNatan

/-- A record of an unoriented tangle diagram in a based disk with `k` ends on the boundary.  Drawing
a record is a bijection from the records up to renumbering onto the tangle diagrams in the disk up
to planar isotopy (`BarNatan.TangleDiagram.exists_equiv_isotopy_classes`).  The ends are numbered
counterclockwise starting at the base point.  The crossings are numbered, and the four ends of
strands at a crossing `c`, listed counterclockwise around it, are its darts `0`, `1`, `2`, `3`; the
darts `0` and `2` lie on one strand through `c` and the darts `1` and `3` on the other.  The bit
`oddOver c` tells which strand is the overcrossing at `c`: the strand through the darts `1` and `3`
if it is true, the strand through the darts `0` and `2` otherwise.

Convention: a diagram is given by a record, which determines it up to planar isotopy and which it determines up to the numbering of the crossings, of the darts at each crossing from a choice of the dart `0`, of the closed curves and of the regions; darts `0` to `3` counterclockwise, `oddOver c` iff the strand through the darts `1` and `3` passes over.

Outside small disks around the crossings the diagram is a planar arc diagram whose holes are
these small disks, the hole of `c` carrying the four darts of `c` as its marked points, with its
base point between the darts `3` and `0`.  The record holds a record of this planar arc diagram:
its wiring diagram `arcs`, which pairs the two ends of each arc between marked points and
counts the closed curves without crossings, and the regions into which the arcs cut the disk
with the small disks removed, numbered in any order.  Here `region x` is the region bordering
the piece of circle that ends at the marked point `x`, the small circles being run through
counterclockwise and the boundary of the disk clockwise; `base none` is the region at the base
point of the disk and `base (some c)` the region at the base point of the hole of `c`; and
`sides l` are the two regions that the closed curve `l` separates.  The law `isRegions` says
that these are the regions of a picture in the disk (`BarNatan.ArcDiagram.IsRegions`).  The
regions place the pieces of the diagram that are not joined to the rest: a closed curve, or a
group of crossings not joined to the boundary, lies in one region of the rest of the diagram.

See more: bar-natan-tangles-cobordisms p.22 -/
structure TangleDiagram (k : ℕ) where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The wiring diagram of the arcs outside small disks around the crossings. -/
  arcs : ArcDiagram (Fin numCrossings) (fun _ => 4) k
  /-- Whether the strand through the darts `1` and `3` is the overcrossing. -/
  oddOver : Fin numCrossings → Bool
  /-- The number of regions into which the arcs cut the disk with the small disks removed. -/
  regions : ℕ
  /-- The region that borders the piece of circle ending at a marked point. -/
  region : ArcEnd (Fin numCrossings) (fun _ => 4) k → Fin regions
  /-- The region at the base point of the disk, and at the base points of the small disks. -/
  base : Option (Fin numCrossings) → Fin regions
  /-- The two regions on the two sides of a closed curve without crossings. -/
  sides : Fin arcs.loops → Sym2 (Fin regions)
  /-- The regions are the regions of a picture in the disk. -/
  isRegions : arcs.IsRegions regions region base sides

namespace TangleDiagram

variable {k : ℕ}

/-- The crossings of a tangle diagram. -/
abbrev Crossing (T : TangleDiagram k) : Type := Fin T.numCrossings

/-- A state of a tangle diagram assigns to every crossing one of its two smoothings: `false` is
the `0`-smoothing and `true` the `1`-smoothing. -/
abbrev State (T : TangleDiagram k) : Type := T.Crossing → Bool

/-- The marked points of a tangle diagram with `k` ends and `n` crossings, numbered in one list:
first the ends, then the four darts of the first crossing, of the second crossing, and so on. -/
def pointEquiv (k n : ℕ) : ArcEnd (Fin n) (fun _ => 4) k ≃ Fin (k + n * 4) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sigmaEquivProd (Fin n) (Fin 4)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- The arcs given by a table: the marked points being numbered in one list, first the `k` ends
and then the four darts of each of the `n` crossings in turn, the arc at the point number `x`
ends at the point number `f x`.  There are no closed arcs. -/
def tableArcs (k n : ℕ) (f : Fin (k + n * 4) → Fin (k + n * 4)) (hf : ∀ x, f (f x) = x)
    (hf' : ∀ x, f x ≠ x) : ArcDiagram (Fin n) (fun _ => 4) k where
  pair := fun x => (pointEquiv k n).symm (f (pointEquiv k n x))
  pair_pair := fun x => by rw [Equiv.apply_symm_apply, hf, Equiv.symm_apply_apply]
  pair_ne := fun x h => hf' _ ((Equiv.symm_apply_eq _).1 h)
  loops := 0

/-- The regions at the base points given by a table of the regions at the marked points and by
the region at the base point of the disk: the base point of the small disk around a crossing
lies on the piece of its boundary that ends at the dart `0`. -/
def tableBase (k n : ℕ) {m : ℕ} (r : Fin (k + n * 4) → Fin m) (outer : Fin m) :
    Option (Fin n) → Fin m :=
  fun c => c.elim outer fun c => r (pointEquiv k n (Sum.inr ⟨c, 0⟩))

/-- The tangle diagram without closed curves whose arcs and regions are given by tables: the
marked points being numbered in one list, first the `k` ends and then the four darts of each of
the `n` crossings in turn, the arc at the point number `x` ends at the point number `f x`; there
are `m` regions, the piece of circle that ends at the point number `x` borders the region `r x`,
and the base point of the disk lies in the region `outer`.  The tables have to describe a
picture in the disk. -/
def ofTable (k n : ℕ) (f : Fin (k + n * 4) → Fin (k + n * 4)) (oddOver : Fin n → Bool) (m : ℕ)
    (r : Fin (k + n * 4) → Fin m) (outer : Fin m)
    (hf : ∀ x, f (f x) = x := by decide) (hf' : ∀ x, f x ≠ x := by decide)
    (hr : (tableArcs k n f hf hf').IsRegions m (fun x => r (pointEquiv k n x))
      (tableBase k n r outer) Fin.elim0 := by
        unfold BarNatan.ArcDiagram.IsRegions
        decide +kernel) : TangleDiagram k where
  numCrossings := n
  arcs := tableArcs k n f hf hf'
  oddOver := oddOver
  regions := m
  region := fun x => r (pointEquiv k n x)
  base := tableBase k n r outer
  sides := Fin.elim0
  isRegions := hr

/-- The relabelling of the marked points of a tangle diagram attached to a renumbering `e` of its
crossings and to rotations `r c` of the numbering of the darts at each crossing `c`. -/
def relabel {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (x : ArcEnd (Fin n) (fun _ => 4) k) : ArcEnd (Fin n') (fun _ => 4) k :=
  Sum.map id (fun y => ⟨e y.1, y.2 + r y.1⟩) x

end TangleDiagram

end BarNatan
