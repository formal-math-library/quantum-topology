/-
The oriented planar diagram of a disc with a chambering graph.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.Cap
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.Segment

/-!
# The planar diagram of a disc with a chambering graph

The vertical segment below the Morse point of the disc is a chambering graph for its graphic.

## Main definitions

* `ComplementaryLemmas.Disc.diagram`: the oriented planar diagram.

## Main results

* `ComplementaryLemmas.Disc.isBoundaryAdapted`: it is adapted to the boundary of the square.
-/

open GenericMap Set

noncomputable section

namespace ComplementaryLemmas.Disc

/-- The segment lies below the arch. -/
theorem disjoint_edge_locus : Disjoint Segment.edge Cap.graphic.locus := by
  rw [Cap.graphic_locus]
  refine disjoint_left.2 fun y hy h => ?_
  have h1 : y 1 = Cap.arch (y 0) := h.1
  rw [hy.1, Cap.arch] at h1
  linarith [hy.2.2]

/-- **The oriented planar diagram of a disc** that lies over the square with one Morse point, with a
chambering graph below the Morse point. -/
def diagram : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1) :=
  Cap.orientedDiagram (Segment.chambering _ disjoint_edge_locus)

/-- The planar diagram of the disc is adapted to the boundary of the square. -/
theorem isBoundaryAdapted : diagram.IsBoundaryAdapted :=
  Cap.isBoundaryAdapted (Segment.disjoint_chambering_sides _)

end ComplementaryLemmas.Disc
