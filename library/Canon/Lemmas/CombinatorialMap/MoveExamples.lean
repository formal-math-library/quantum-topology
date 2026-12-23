import Canon.Lemmas.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.MoveMaps

/-!
# Moves between small maps

The small maps of the sphere are joined by moves: erasing one of the four edges between two
vertices leaves the theta graph, erasing one of its three edges leaves two edges, and erasing
one of the two vertices then leaves a loop. Erasing the middle vertex of a subdivided edge of
the theta graph gives the theta graph back.
-/

namespace CombinatorialMapB

/-- Erasing the edge of the dart `3` of four edges between two vertices gives the theta graph
on the sphere. -/
theorem quadSphere_isEdgeErasure_thetaSphere :
    quadSphere.IsEdgeErasure thetaSphere ![0, 1, 2, 4, 5, 6] 3 :=
  IsEdgeErasure.of_checks _ _ _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Erasing the edge of the dart `2` of the theta graph on the sphere gives two edges between
two vertices. -/
theorem thetaSphere_isEdgeErasure_bigonSphere :
    thetaSphere.IsEdgeErasure bigonSphere ![0, 1, 3, 4] 2 :=
  IsEdgeErasure.of_checks _ _ _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Erasing the vertex `1` of two edges between two vertices gives a loop on the sphere. -/
theorem bigonSphere_isVertexErasure_loopSphere :
    bigonSphere.IsVertexErasure loopSphere ![0, 1] 2 :=
  IsVertexErasure.of_checks _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Erasing the middle vertex of the subdivided edge of the theta graph gives the theta graph
on the sphere. -/
theorem subdividedThetaSphere_isVertexErasure_thetaSphere :
    subdividedThetaSphere.IsVertexErasure thetaSphere ![0, 1, 2, 3, 4, 5] 6 :=
  IsVertexErasure.of_checks _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end CombinatorialMapB
