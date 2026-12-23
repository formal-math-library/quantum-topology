/-
The pieces of a pattern on the exterior of a grid diagram, without interleaving chords.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Boundary
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Instance
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.PageSide
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Noncrossing

/-!
# A pattern on the exterior gives the pieces of a sheet

A pattern on the exterior of a grid diagram with one point on each edge crossed by the standard rim
and none on the other boundary edges gives pieces on that rim whose chords do not interleave.

## Main results

* `LowDimensionalTopology.GridJoin.exists_sheetPieces`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern Finset LowDimensionalTopology.Matching

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}

/-- A pattern on the exterior with the rim of the diagram gives pieces without interleaving. -/
theorem exists_sheetPieces
    (hn : 3 ≤ n) (hR : R.IsRimOf G) (P : (exterior G).tetraComplex.Pattern)
    (hrim : ∀ e ∈ rimEdges G R, P.count e = 1)
    (hout : ∀ e, (exterior G).tetraComplex.IsBoundaryEdge e → e ∉ rimEdges G R → P.count e = 0) :
    ∃ D : SheetPieces P R, D.IsNoncrossing := by
  have hout' : ∀ e ∈ (exterior G).tetraComplex.edges, (∀ v ∈ e, (vertexPair G v).1 ≠ ∅) →
      e ∉ rimEdges G R → P.count e = 0 := fun e he ha =>
    hout e (isBoundaryEdge_exterior hn he fun v hv => nonempty_iff_ne_empty.2 (ha v hv))
  let D := sheetPieces (mem_triangles_exterior hn) hn
    (isBoundaryTriangle_exterior_iff_arcs hn) hR hrim hout'
  exact ⟨D, D.isNoncrossing_of_sides fun k p q hp hq hpi hqi c hc hcs hb =>
    exists_pageSide hn hR (mem_triangles_exterior hn) hrim hout' hp hpi hq hqi hc
      (fun F hF x => hcs F x hF) hb⟩

end LowDimensionalTopology.GridJoin
