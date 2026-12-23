/-
The cusp triangulation of an oriented ideal triangulation.
-/
import Canon.KnotResurgence.CuspLoop.CuspTriangulation
import Canon.Lemmas.ComparisonTheorems.OneCusped.CuspTriangles

/-!
# Oriented ideal triangulations have cusp triangulations

## Main results

* `ComparisonTheorems.OneCusped.exists_cuspTriangulation`: the truncation triangles, glued as the faces of
  the tetrahedra are, triangulate the boundary.
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace ComparisonTheorems.OneCusped

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The cusp triangulation**: the truncation triangles of an oriented ideal triangulation
triangulate the boundary, and different ends of edges are different vertices. -/
theorem exists_cuspTriangulation (hT : T.IsOrientedIdeal) :
    ∃ C : CuspTriangulation T (TriangleSide T),
      C.triangulation.side = triangleSide T ∧ Function.Injective C.vertex ∧
      ∀ q x, (C.triangulation.toHomeomorph (.mk _ q x) : M) =
        surfaceMap T ⟨q, Peripheral.toTriangle q.2 x⟩ := by
  obtain ⟨C, hC, he⟩ := exists_triangulation hT
  refine ⟨⟨vertexPoint hT, C, fun ⟨t, a⟩ => ?_, hT.1, hT.not_hasReversedEdge⟩, hC,
    injective_vertexPoint hT, he⟩
  obtain ⟨π, rfl, hk⟩ := exists_perm_slot a
  refine ⟨π, rfl, fun x => ⟨⟨_, trianglePoints_subset_truncated _ _ (Peripheral.toTriangle _ x).2⟩,
    toTriangle_comp rfl hk x, he _ x⟩, fun k => Subtype.ext ?_⟩
  simp only [hk]
  exact (he _ _).trans (vertexPoint_vertexAt hT (t, π 0) k).symm

end ComparisonTheorems.OneCusped
