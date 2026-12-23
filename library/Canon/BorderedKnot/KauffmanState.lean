/-
Marked sliced knot diagrams, their regions and their Kauffman states.
-/
import Canon.BorderedKnot.Crossing
import Canon.BorderedKnot.Maximum
import Canon.Diagram.Presents
import Canon.LinkPoly.RowKauffman

/-!
# Kauffman states of marked sliced diagrams

A sliced knot diagram is a word of rows with one crossing, maximum or minimum each.  Its marked
edge passes through the minimum of the last row.  The regions of the complement are the classes
of the intervals of the lines between the rows, glued through the rows; a Kauffman state picks a
corner at each crossing so that every region away from the marked edge is picked once.

## Main definitions

* `BorderedKnot.MarkedSlicedDiagram`, with `IsDiagramOf`.
* `BorderedKnot.MarkedSlicedDiagram.Region`: the regions.
* `BorderedKnot.MarkedSlicedDiagram.IsKauffmanState`, `stateMaslov`, `stateAlexander`: the
  Kauffman states and the sums of their local gradings.
-/

open scoped Manifold

namespace BorderedKnot

open Diagram

/-- The position, from the left and from `1`, of the piece of a row that is not a vertical
strand: the number of the first strand that meets it. -/
def pieceIndex (s : List Elementary) : ℕ :=
  s.findIdx (fun e => decide (e ≠ Elementary.id)) + 1

/-- The piece of a row that is not a vertical strand. -/
def pieceKind (s : List Elementary) : Elementary :=
  (s.find? fun e => decide (e ≠ Elementary.id)).getD Elementary.id

/-- The upward points of a line with the given directions. -/
def upwardPoints (l : List Bool) : Finset ℕ :=
  (Finset.Icc 1 l.length).filter fun t => l.getD (t - 1) false = true

/-- A decorated sliced diagram of a knot: rows, from the top down, with one crossing, maximum or
minimum each, an orientation, and a single component.  The marked point lies on the minimum of
the last row, which is the global minimum.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.98
Convention: the diagram is given up to isotopy within the slabs, as a word of `Diagram.Elementary` pieces; lines are numbered from the top down. -/
structure MarkedSlicedDiagram : Type where
  /-- The rows, from the top down. -/
  word : List (List Elementary)
  /-- The directions of the strands on the lines between the rows, upwards being `true`. -/
  dir : List (List Bool)
  closed : IsClosedRowDiagram word
  oriented : Sliced.IsOrientation word dir
  oneComponent : (Sliced.leaders word).length = 1

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The oriented code of the sliced diagram, with the directions of its strands, is a diagram of
the oriented knot `K` in the 3-sphere.

See more: ozsvath-szabo-kauffman-states-bordered p.98 -/
def IsDiagramOf (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Prop :=
  ∃ o : (Sliced.toPD D.word).Orientation,
    (∀ c i, o.out (c, i) = !Sliced.along D.dir
      ((Sliced.dartEnds D.word).getD (4 * c.val + i.val) (0, false, 0))) ∧
    (Sliced.toPD D.word).IsDiagramOfSphere o K

/-- The row numbers of the crossings, in reading order. -/
def crossingRows : List ℕ :=
  (List.range D.word.length).filter fun j => (pieceKind (Sliced.layer D.word j)).isCross

/-- The number of crossings.

See more: ozsvath-szabo-kauffman-states-bordered p.4 -/
def numCrossings : ℕ := D.crossingRows.length

/-- An interval `t` of the line `j`, the line above the row `j`. -/
def LineInterval : Type :=
  {p : ℕ × ℕ // p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true}

/-- Two intervals of neighbouring lines bound the same region of the row between them, not
counting the four corners of a crossing. -/
def IsGlued (p q : D.LineInterval) : Prop :=
  let j := p.1.1
  let s := Sliced.layer D.word j
  let c := pieceIndex s
  j < D.word.length ∧ q.1.1 = j + 1 ∧ ∃ t, t ≠ c ∧
    match pieceKind s with
    | .max => q.1.2 = t ∧ p.1.2 = mergeInterval c t
    | .min => p.1.2 = t ∧ q.1.2 = mergeInterval c t
    | _ => p.1.2 = t ∧ q.1.2 = t

/-- The regions of the complement of the diagram: the intervals of all lines, glued through the
rows.

See more: ozsvath-szabo-kauffman-states-bordered p.52 -/
def Region : Type :=
  Quot D.IsGlued

/-- The region of an interval; intervals off the diagram count to the unbounded region. -/
def regionOf (p : ℕ × ℕ) : D.Region :=
  if h : p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true then
    Quot.mk _ ⟨p, h⟩
  else Quot.mk _ ⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩

/-- The two regions at the marked edge: the unbounded one, and the one above the global
minimum.

See more: ozsvath-szabo-kauffman-states-bordered p.4 -/
def markedRegions : Set D.Region :=
  {D.regionOf (0, 0), D.regionOf (D.word.length - 1, 1)}

/-- The region at a corner of the crossing in the row `j`. -/
def cornerRegion (j : ℕ) : Corner → D.Region
  | .north => D.regionOf (j, pieceIndex (Sliced.layer D.word j))
  | .south => D.regionOf (j + 1, pieceIndex (Sliced.layer D.word j))
  | .west => D.regionOf (j, pieceIndex (Sliced.layer D.word j) - 1)
  | .east => D.regionOf (j, pieceIndex (Sliced.layer D.word j) + 1)

/-- A Kauffman state: one corner at each crossing, listed in reading order, such that no corner
lies in a region at the marked edge and every other region holds exactly one of them.

See more: ozsvath-szabo-kauffman-states-bordered p.4 -/
def IsKauffmanState (q : List Corner) : Prop :=
  q.length = D.numCrossings ∧
    (∀ i : Fin D.numCrossings,
      D.cornerRegion (D.crossingRows.getD i 0) (q.getD i .north) ∉ D.markedRegions) ∧
    ∀ r : D.Region, r ∉ D.markedRegions →
      ∃! i : Fin D.numCrossings, D.cornerRegion (D.crossingRows.getD i 0) (q.getD i .north) = r

/-- The Maslov grading of a Kauffman state: the sum of the local contributions of its corners.

See more: ozsvath-szabo-kauffman-states-bordered p.53
Convention: `q` is a Kauffman state (`IsKauffmanState`): one corner for each crossing in reading order, in distinct unmarked regions. Other lists are outside the source's domain: there a missing corner counts as north and further ones are ignored. -/
def stateMaslov (q : List Corner) : ℤ :=
  ∑ i : Fin D.numCrossings,
    let j := D.crossingRows.getD i 0
    let c := pieceIndex (Sliced.layer D.word j)
    let v := (q.getD i .north).maslov (upwardPoints (D.dir.getD (j + 1) [])) c
    if pieceKind (Sliced.layer D.word j) = .crossNeg then -v else v

/-- The Alexander grading of a Kauffman state: the sum of the local contributions of its corners.

See more: ozsvath-szabo-kauffman-states-bordered p.53
Convention: `q` is a Kauffman state (`IsKauffmanState`): one corner for each crossing in reading order, in distinct unmarked regions. Other lists are outside the source's domain: there a missing corner counts as north and further ones are ignored. -/
def stateAlexander (q : List Corner) : ℚ :=
  ∑ i : Fin D.numCrossings,
    let j := D.crossingRows.getD i 0
    let c := pieceIndex (Sliced.layer D.word j)
    let v := (q.getD i .north).alexander (upwardPoints (D.dir.getD (j + 1) [])) c
    if pieceKind (Sliced.layer D.word j) = .crossNeg then -v else v

end MarkedSlicedDiagram

end BorderedKnot
