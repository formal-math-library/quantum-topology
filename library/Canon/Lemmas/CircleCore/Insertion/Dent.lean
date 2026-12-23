/-
A sheet with a dent.
-/
import Canon.Lemmas.CircleCore.Insertion.Cells

/-!
# A sheet with a dent

A sheet has a dent over a disc. At the level of the bounding circle of this disc it consists of the
circle and of a line beside it. Above the next level it has no more singular points. It is cut along
four lines: the two outer ones, which do not meet the disc, and two inner ones. The second of them
cuts the disc, so that there the sheet consists of the falling and the rising side of the dent and
of the sheet beside it; the first one only meets one part of the sheet above the upper level. The
cells of this structure are these bordisms and their parts, or their values under a field theory.

## Main definitions

* `AdditionalLemmas.CircleCore.DentCells`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- **A sheet with a dent.** The levels are the bottom, that of the circle, the upper one and the
top. -/
structure DentCells where
  /-- The falling side, the rising side and the sheet beside them, on the second inner line, at the
  level of the circle. -/
  points : Cell A 3 0 0
  /-- The line and the circle beside it, cut by the second inner line. -/
  row : Cell A 2 2 0
  /-- The plain sheet and the bowl beside it, up to the level of the circle. -/
  low : Cell A 2 1 1
  /-- The whole sheet. -/
  total : Cell A 1 1 3
  /-- The sheet between the level of the circle and the upper level, cut by the second inner line.
  -/
  middle : Cell A 1 2 1
  /-- The falling side and the rest of the sheet, on the second inner line. -/
  edge : Cell A 2 0 1
  /-- The upper level, cut by both inner lines. -/
  upper : Cell A 1 3 0
  /-- The falling side and the rest of the upper level, between the inner lines. -/
  arc : Cell A 2 1 0
  row_points : row.face (gridFace 2 ![1, 2] ![1] ![0]) =
    points.face (gridFace 2 ![2, 2, 1] ![0] ![0])
  low_row : low.face (gridFace 2 ![1, 2] ![0, 1] ![1]) = row.face (gridFace 2 ![1, 2] ![0, 2] ![0])
  total_low : total.face (gridFace 1 ![1] ![0, 1] ![0, 1]) =
    low.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1])
  total_middle : total.face (gridFace 1 ![1] ![0, 1] ![1, 2]) =
    middle.face (gridFace 1 ![1] ![0, 2] ![0, 1])
  middle_row : middle.face (gridFace 1 ![1] ![0, 1, 2] ![0]) =
    row.face (gridFace 1 ![1, 1] ![0, 1, 2] ![0])
  middle_edge : middle.face (gridFace 1 ![1] ![1] ![0, 1]) =
    edge.face (gridFace 1 ![1, 1] ![0] ![0, 1])
  middle_upper : middle.face (gridFace 1 ![1] ![0, 1, 2] ![1]) =
    upper.face (gridFace 1 ![1] ![0, 2, 3] ![0])
  edge_points : edge.face (gridFace 2 ![1, 2] ![0] ![0]) =
    points.face (gridFace 2 ![1, 2, 2] ![0] ![0])
  edge_arc : edge.face (gridFace 2 ![1, 2] ![0] ![1]) = arc.face (gridFace 2 ![1, 2] ![1] ![0])
  upper_arc : upper.face (gridFace 1 ![1] ![1, 2] ![0]) =
    arc.face (gridFace 1 ![1, 1] ![0, 1] ![0])
  /-- On the first inner line there is only the falling side. -/
  arc_side : arc.face (gridFace 2 ![1, 2] ![0] ![0]) = arc.face (gridFace 2 ![1, 0] ![0] ![0])

end AdditionalLemmas.CircleCore

end
