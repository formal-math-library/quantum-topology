/-
Three vertices on a circle on the sphere, and the erasure of one of them.
-/
import Canon.Lemmas.CombinatorialMap.MoveExamples

/-!
# Three vertices on a circle

The cell decomposition of the sphere with three vertices, three edges that form a circle and
two faces of three sides each, given by tables: the two edges between two vertices of
`CombinatorialMapB.bigonSphere`, one of them cut in two by a third vertex. Erasing the third
vertex gives the two edges between two vertices back, a map whose two vertices can be erased
in turn.
-/

namespace CombinatorialMapB

/-- Three vertices on a circle on the sphere, with three edges and two faces of three sides
each: the two edges between two vertices of `bigonSphere` with a new vertex `2` in the middle
of the edge `1`. The darts `0, …, 3` are those of `bigonSphere`; the darts `4, 5` are at the
new vertex, `4` on the edge of `1` and `5` on the edge of `3`. The faces have darts
`{0, 3, 4}` and `{1, 5, 2}`. -/
def trigonSphere : CombinatorialMapB (Fin 6) (Fin 3) (Fin 3) (Fin 2) :=
  ofTables ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
    ⟨![2, 4, 0, 5, 1, 3], ![2, 4, 0, 5, 1, 3], by decide, by decide⟩
    ![0, 0, 1, 1, 2, 2] ![0, 1, 0, 2, 1, 2] ![0, 1, 1, 0, 0, 1] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Erasing the vertex `2` of three vertices on a circle gives two edges between two vertices
of the sphere. -/
theorem trigonSphere_isVertexErasure_bigonSphere :
    trigonSphere.IsVertexErasure bigonSphere ![0, 1, 2, 3] 4 :=
  IsVertexErasure.of_checks _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- When the vertex `2` of three vertices on a circle is erased, the two edges `1` and `2` at
it become the edge `1` of the two edges between two vertices, and the edge `0` stays. -/
theorem trigonSphere_edgeMap :
    trigonSphere_isVertexErasure_bigonSphere.edgeMap 0 = 0 ∧
      trigonSphere_isVertexErasure_bigonSphere.edgeMap 1 = 1 ∧
      trigonSphere_isVertexErasure_bigonSphere.edgeMap 2 = 1 :=
  ⟨trigonSphere_isVertexErasure_bigonSphere.edgeMap_edge 0,
    trigonSphere_isVertexErasure_bigonSphere.edgeMap_edge 1,
    trigonSphere_isVertexErasure_bigonSphere.edgeMap_edge 3⟩

/-- The two vertices that stay when the vertex `2` of three vertices on a circle is erased. -/
theorem trigonSphere_vertMap :
    trigonSphere_isVertexErasure_bigonSphere.vertMap 0 = 0 ∧
      trigonSphere_isVertexErasure_bigonSphere.vertMap 1 = 1 :=
  ⟨trigonSphere_isVertexErasure_bigonSphere.vertMap_vert 0,
    trigonSphere_isVertexErasure_bigonSphere.vertMap_vert 2⟩

end CombinatorialMapB
