/-
Patterned complexes placed in a vector space with convex cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Pattern
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Placed complexes

A patterned complex is placed by a point for the tail of every dart.  The edges are then segments,
the regions convex polygons and the cells convex polytopes, whose proper faces are the regions and
edges.  Two regions share an inner point only when they are one or are glued, and glued regions
have the same corners, run through the other way.

## Main definitions

* `LowDimensionalTopology.Tower.IsPlaced`: the conditions on the points.
-/

open Set NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : PatternedComplex)
  (pos : Fin Q.size → E)

/-- The open segment of a dart. -/
def openEdge (d : Fin Q.size) : Set E :=
  openSegment ℝ (pos d) (pos (Q.flip d))

/-- The corners of the region of a dart. -/
def regionCorners (d : Fin Q.size) : Set E :=
  pos '' {e | Q.SameRegion d e}

/-- The closed polygon of the region of a dart. -/
def facet (d : Fin Q.size) : Set E :=
  convexHull ℝ (regionCorners Q pos d)

/-- The corners of the cell of a dart. -/
def cellCorners (d : Fin Q.size) : Set E :=
  pos '' {e | Q.cellSetoid d e}

/-- The closed polytope of the cell of a dart. -/
def cellBody (d : Fin Q.size) : Set E :=
  convexHull ℝ (cellCorners Q pos d)

/-- The polyhedron of all cells. -/
def placedSpace : Set E :=
  ⋃ d, cellBody Q pos d

/-- The corners of a patterned complex in space make convex cells that meet in their faces. -/
structure IsPlaced : Prop where
  /-- The darts at one tail have one point. -/
  pos_rot : ∀ d, pos (Q.rot d) = pos d
  /-- A glued dart runs the other way. -/
  pos_glue : ∀ d, Q.kind d = .glued → pos (Q.glue d) = pos (Q.flip d)
  /-- An edge has two ends. -/
  pos_flip_ne : ∀ d, pos (Q.flip d) ≠ pos d
  /-- A region spans a plane. -/
  finrank_region : ∀ d, Module.finrank ℝ (vectorSpan ℝ (regionCorners Q pos d)) = 2
  /-- A cell spans a space of three dimensions. -/
  finrank_cell : ∀ d, Module.finrank ℝ (vectorSpan ℝ (cellCorners Q pos d)) = 3
  /-- A region is a face of its cell. -/
  exists_support : ∀ d, ∃ f : E →ᴬ[ℝ] ℝ, (∀ x ∈ cellBody Q pos d, f x ≤ 0) ∧
    ∀ x ∈ cellBody Q pos d, f x = 0 ↔ x ∈ facet Q pos d
  /-- An edge is a face of its region. -/
  exists_side : ∀ d, ∃ f : E →ᴬ[ℝ] ℝ, (∀ x ∈ facet Q pos d, f x ≤ 0) ∧
    ∀ x ∈ facet Q pos d, f x = 0 ↔ x ∈ segment ℝ (pos d) (pos (Q.flip d))
  /-- The frontier of a cell is made of its regions. -/
  frontier_cell : ∀ d, intrinsicFrontier ℝ (cellBody Q pos d) ⊆
    ⋃ e ∈ {e | Q.cellSetoid d e}, facet Q pos e
  /-- The rim of a region is made of its edges. -/
  frontier_region : ∀ d, intrinsicFrontier ℝ (facet Q pos d) ⊆
    ⋃ e ∈ {e | Q.SameRegion d e}, segment ℝ (pos e) (pos (Q.flip e))
  /-- An edge meets only itself in the rim of its region. -/
  eq_of_mem_openEdge : ∀ d e, Q.SameRegion d e →
    (openEdge Q pos d ∩ segment ℝ (pos e) (pos (Q.flip e))).Nonempty → d = e
  /-- An edge of a cell lies in two regions of it. -/
  region_of_mem_openEdge : ∀ d e, Q.cellSetoid d e →
    (openEdge Q pos d ∩ facet Q pos e).Nonempty → Q.SameRegion d e ∨ Q.SameRegion (Q.flip d) e
  /-- The two regions at an edge of a cell differ. -/
  not_sameRegion_flip : ∀ d, ¬ Q.SameRegion d (Q.flip d)
  /-- Regions with a common inner point are one or are glued. -/
  region_of_mem_inner : ∀ d e,
    (intrinsicInterior ℝ (facet Q pos d) ∩ facet Q pos e).Nonempty →
      Q.SameRegion d e ∨ Q.kind d = .glued ∧ Q.SameRegion (Q.glue d) e
  /-- Cells with a common inner point are one. -/
  cell_of_mem_inner : ∀ d e,
    (intrinsicInterior ℝ (cellBody Q pos d) ∩ cellBody Q pos e).Nonempty → Q.cellSetoid d e

end LowDimensionalTopology.Tower
