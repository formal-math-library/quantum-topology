/-
The sheet on the first rim of a grid diagram of the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.PicturedUnknot
import Canon.Diagram.MoveBound.Proofs.HalvedVertex
import Canon.Diagram.MoveBound.Proofs.Pieces
import Canon.Diagram.MoveBound.Proofs.PatternSheet.DiscSheet
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Disc
import Canon.Diagram.MoveBound.Proofs.RimVertexCount
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Rim

/-!
# The first sheet

In the exterior of a grid diagram of the unknot a rim without twist bounds an acyclic pattern with
coordinates at most exponential in the number of tetrahedra.  Its pieces in the pages and on the
boundary give a sheet whose weight is at most its number of points.

## Main results

* `LowDimensionalTopology.exists_first_sheet`: the sheet that the first state needs.
-/

open Canon Canon.TetraComplex Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching GridPicture

/-- **The first sheet.**  A rim without twist of a grid diagram reached from a diagram of the unknot
has a connected spherical sheet of weight at most `2 ^ (600 N ^ 2)`. -/
theorem exists_first_sheet
    {D : PlaneDiagram 1} (hD : D.IsDiagramOf Knot.unknot) {c C : ℕ} {N : ℕ} [NeZero N]
    {H : Grid.Diagram N} {R : Rim N} {D' : PlaneDiagram 1} (hN : 3 ≤ N) (hR : R.IsRimOf H)
    (htw : GridJoin.twist H R = 0) (hpic : IsPictured H D')
    (hs : SimplifiesWithin C (pictureBound (8 * c)) D D') :
    ∃ S : Sheet R, S.IsSpherical ∧ S.IsConnected ∧ S.weight ≤ 2 ^ (600 * N ^ 2) := by
  obtain ⟨i, hper, -⟩ := id hpic
  have hknot : R.IsKnot := hR.isKnot hper
  obtain ⟨P, hred, hacyc, hin, hout, hcoord⟩ := GridJoin.exists_vertex_pattern hN hR hknot htw
    (GridJoin.presents_unknot_of_simplifiesWithin hD hs hpic)
  obtain ⟨E, hnc⟩ := GridJoin.exists_sheetPieces hN hR P hin hout
  obtain ⟨S, hS, hconn, hw⟩ := E.exists_sheet hacyc hnc hknot
  exact ⟨S, hS, hconn, hw.trans (GridJoin.card_pts_le_two_pow H hred hcoord)⟩

end LowDimensionalTopology
