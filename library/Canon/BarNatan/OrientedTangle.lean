/-
Oriented tangles in a disk: oriented tangle diagrams up to the Reidemeister moves.
-/
import Canon.BarNatan.TangleComposite

/-!
# Oriented tangles in a disk

An oriented tangle in a based disk is drawn by an oriented tangle diagram, and two diagrams draw
the same tangle when they differ by Reidemeister moves.  The three moves are recorded as pairs of
pictures in small disks; a move inside a larger diagram replaces one of these pictures by the
other in a hole of an oriented planar arc diagram whose other holes contain the rest of the
diagram.

## Main definitions

* `BarNatan.OrientedTangleDiagram.RMove`: one Reidemeister move performed inside an oriented
  tangle diagram; the moves take place between the oriented pictures `strand`, `kink`,
  `parallel`, `bigon`, `triangle`, `triangle'` in small disks.
* `BarNatan.OrientedTangle`: oriented tangles, that is oriented tangle diagrams in the disk up
  to the moves.
-/

namespace BarNatan

namespace TangleDiagram

/-- A single strand across a disk with two ends.  The region `0` lies on the side of the strand
that borders the piece of the boundary from the end `0` to the end `1`, counterclockwise, and the
region `1` on the side of the base point. -/
def strand : TangleDiagram 2 := ofTable 2 0 ![1, 0] Fin.elim0 2 ![0, 1] 1

/-- A strand with a curl: the strand enters at the end `0`, runs through the crossing from the
dart `0` to the dart `2`, comes back to it at the dart `1` and leaves at the dart `3` towards the
end `1`.  The bit tells which passage is over.  The regions `0` and `1` are those of `strand`,
the curl lies in the region `0`, and the region `2` is its inside. -/
def kink (b : Bool) : TangleDiagram 2 :=
  ofTable 2 1 ![2, 5, 0, 4, 3, 1] (fun _ => b) 3 ![0, 1, 1, 0, 2, 0] 1

/-- Two parallel strands across a disk with four ends: one joins the ends `0` and `3`, the other
the ends `1` and `2`.  The region `0` lies between the strands, the region `1` beyond the second
strand and the region `2` beyond the first, where the base point is. -/
def parallel : TangleDiagram 4 := ofTable 4 0 ![3, 2, 1, 0] Fin.elim0 3 ![0, 1, 0, 2] 2

/-- Two strands across a disk with four ends, the first joining the ends `0` and `3`, the second
the ends `1` and `2`, of which the first passes over the second and back: two crossings, with the
first strand on top at both.  The region `4` is the bigon between the two crossings, and the
base point lies in the region `3`. -/
def bigon : TangleDiagram 4 :=
  ofTable 4 2 ![4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] ![false, true] 5
    ![0, 1, 2, 3, 3, 0, 1, 4, 3, 4, 1, 2] 3

/-- Three strands across a disk with six ends, the `i`-th joining the ends `i` and `i + 3`, which
cross each other in three points around a triangle; the crossings are numbered in the order:
strands `0` and `1`, strands `0` and `2`, strands `1` and `2`.  The strand `0` meets the strand
`2` before the strand `1` on its way from the end `0`.  The strands lie at the heights `h 0`,
`h 1`, `h 2`, the higher strand passing over the lower one.  The region `6` is the triangle, and
the base point lies in the region `5`. -/
def triangle (h : Equiv.Perm (Fin 3)) : TangleDiagram 6 :=
  ofTable 6 3 ![10, 14, 15, 8, 9, 13, 12, 16, 3, 4, 0, 17, 6, 5, 1, 2, 7, 11]
    ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] 7
    ![0, 1, 2, 3, 4, 5, 4, 6, 2, 3, 5, 0, 6, 4, 0, 1, 2, 6] 5

/-- The three strands of `BarNatan.TangleDiagram.triangle` after one of them has been moved across
the crossing of the other two: the strand `0` now meets the strand `1` before the strand `2` on
its way from the end `0`.  The region `6` is the triangle, and the base point lies in the region
`5`. -/
def triangle' (h : Equiv.Perm (Fin 3)) : TangleDiagram 6 :=
  ofTable 6 3 ![6, 7, 11, 12, 16, 17, 0, 1, 10, 14, 8, 2, 3, 15, 9, 13, 4, 5]
    ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] 7
    ![0, 1, 2, 3, 4, 5, 5, 0, 1, 6, 6, 1, 2, 3, 5, 6, 3, 4] 5

end TangleDiagram

namespace OrientedTangleDiagram

/-- A single strand across a disk with two ends, directed from the end `0` to the end `1` if `a`
is true and from the end `1` to the end `0` otherwise. -/
def strand (a : Bool) : OrientedTangleDiagram [a, !a] where
  toTangleDiagram := TangleDiagram.strand
  start := tableStart 2 0 ![a, !a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A strand with a curl, `BarNatan.TangleDiagram.kink`, directed from the end `0` to the end `1`
if `a` is true and from the end `1` to the end `0` otherwise. -/
def kink (b a : Bool) : OrientedTangleDiagram [a, !a] where
  toTangleDiagram := TangleDiagram.kink b
  start := tableStart 2 1 ![a, !a, !a, !a, a, a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Two parallel strands across a disk with four ends, `BarNatan.TangleDiagram.parallel`: the
strand between the ends `0` and `3` is directed away from the end `0` iff `a`, and the strand
between the ends `1` and `2` away from the end `1` iff `c`. -/
def parallel (a c : Bool) : OrientedTangleDiagram [a, c, !c, !a] where
  toTangleDiagram := TangleDiagram.parallel
  start := tableStart 4 0 ![a, c, !c, !a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Two strands of which the first passes over the second and back,
`BarNatan.TangleDiagram.bigon`: the strand between the ends `0` and `3` is directed away from
the end `0` iff `a`, and the strand between the ends `1` and `2` away from the end `1` iff
`c`. -/
def bigon (a c : Bool) : OrientedTangleDiagram [a, c, !c, !a] where
  toTangleDiagram := TangleDiagram.bigon
  start := tableStart 4 2 ![a, c, !c, !a, !a, !c, a, c, !c, !a, c, a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The table of the directions of the strands of three strands that cross around a triangle,
the strands between the ends `0` and `3`, `1` and `4`, `2` and `5` being directed away from the
ends `0`, `1`, `2` iff `a`, `b`, `c`. -/
def triangleStart (a b c : Bool) : ArcEnd (Fin 3) (fun _ => 4) 6 → Bool :=
  tableStart 6 3 ![a, b, c, !a, !b, !c, !a, !b, a, b, !a, !c, a, c, !b, !c, b, c]

/-- Three strands that cross around a triangle, `BarNatan.TangleDiagram.triangle`, at the
heights `h`: the strand between the ends `i` and `i + 3` is directed away from the end `i` iff
`a`, `b`, `c` for `i = 0`, `1`, `2`. -/
def triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    OrientedTangleDiagram [a, b, c, !a, !b, !c] where
  toTangleDiagram := TangleDiagram.triangle h
  start := triangleStart a b c
  start_pair := by
    change ∀ x, triangleStart a b c ((TangleDiagram.triangle 1).arcs.pair x) = _
    decide +revert
  start_opp := by
    change ∀ (c' : Fin 3) (p : Fin 4), _
    decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The three strands of `triangle` after one of them has been moved across the crossing of the
other two, `BarNatan.TangleDiagram.triangle'`, with the same heights and directions. -/
def triangle' (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    OrientedTangleDiagram [a, b, c, !a, !b, !c] where
  toTangleDiagram := TangleDiagram.triangle' h
  start := triangleStart a b c
  start_pair := by
    change ∀ x, triangleStart a b c ((TangleDiagram.triangle' 1).arcs.pair x) = _
    decide +revert
  start_opp := by
    change ∀ (c' : Fin 3) (p : Fin 4), _
    decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The oriented tangle diagram `T'` arises from the oriented tangle diagram `T` by a single
Reidemeister move performed inside the disk, the ends being fixed.  The three moves take place
in a small disk, between oriented pictures with the same directions at its ends: the first
removes a curl of a strand, the second separates two strands of which one passes over the other
and back, and the third moves a strand across the crossing of two other strands, the three
strands lying at three different heights; the strands are directed in any way.  A move may be
performed backwards, and it may be performed inside a larger diagram: the small disk is a hole
of an oriented planar arc diagram whose other holes contain the rest of the diagram, which is
not changed, and the two diagrams are obtained by placing the pieces into its holes
(`BarNatan.OrientedPlanarArcCode.composite`), their regions and their closed curves being
numbered in any way.  Records of one diagram are not distinguished.  The small disk may be
placed in any position: for instance the curl on the other side of its strand and the second
move with the other strand on top are the pictures here in a disk turned by a half turn.

See more: bar-natan-tangles-cobordisms p.22 -/
inductive RMove : ∀ {s : List Bool}, OrientedTangleDiagram s → OrientedTangleDiagram s → Prop
  | r1 (b a : Bool) : RMove (kink b a) (strand a)
  | r2 (a c : Bool) : RMove (bigon a c) (parallel a c)
  | r3 (h : Equiv.Perm (Fin 3)) (a b c : Bool) : RMove (triangle h a b c) (triangle' h a b c)
  | symm {s : List Bool} {T T' : OrientedTangleDiagram s} : RMove T T' → RMove T' T
  | relabel {s : List Bool} {T T' T'' : OrientedTangleDiagram s} :
      RMove T T' → T'.Iso T'' → RMove T T''
  | act {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcCode (Fin d) ss s) (T T' : ∀ i, OrientedTangleDiagram (ss i))
      (i : Fin d) {m m' : ℕ} (J : D.PieceRegion T → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
      (J' : D.PieceRegion T' → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') (hJ' : D.IsRegionGluing T' J') :
      RMove (T i) (T' i) → (∀ j, j ≠ i → T j = T' j) →
      RMove (D.composite T J ν hJ) (D.composite T' J' ν' hJ')

end OrientedTangleDiagram

/-- The oriented tangles in a based disk whose ends are incoming or outgoing as prescribed by the
string `s`: the oriented tangle diagrams in the disk, two records of one diagram being the same
diagram, up to Reidemeister moves.

See more: bar-natan-tangles-cobordisms p.22 -/
def OrientedTangle (s : List Bool) : Type :=
  Quot fun T T' : OrientedTangleDiagram s => T.Iso T' ∨ OrientedTangleDiagram.RMove T T'

/-- The oriented tangle drawn by an oriented tangle diagram. -/
def OrientedTangle.mk {s : List Bool} (T : OrientedTangleDiagram s) : OrientedTangle s :=
  Quot.mk _ T

end BarNatan
