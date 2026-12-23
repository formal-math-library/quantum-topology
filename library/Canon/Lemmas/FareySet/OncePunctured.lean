/-
Edges of triangulations of surfaces without boundary.
-/
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.Surface.OncePuncturedTriangulation

/-!
# Triangulations of a surface without boundary

On a surface without boundary no side of a triangulation is left unglued, so every edge of a
triangulation on its Farey set is inner.

* `FareySet.IdealTriangulation.isInnerEdge_of_isOfType`: every edge is inner.
-/

namespace FareySet.IdealTriangulation

variable {C G ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {g : ℕ}

/-- On a surface without boundary every edge is inner. -/
theorem isInnerEdge_of_isOfType {q : ℕ} (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsOfType S g 0 q) (i : ι) : T.IsInnerEdge i := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  rw [h.isInnerEdge_iff]
  rintro ⟨c, hc, huniq⟩
  exact T₀.not_isBoundarySide_of_isOfType hS c.1 c.2 fun r hr => huniq r (hr.trans hc)

end FareySet.IdealTriangulation
