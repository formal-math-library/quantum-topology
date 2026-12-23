import Canon.Lemmas.FareySet.SurfaceBoundary
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# Inner edges of an ideal triangulation

An ideal triangulation with finitely many edges covers a triangulation of the surface glued from
finitely many triangles. The inner edges are those that are not boundary edges of this surface.

## Main results

* `FareySet.IdealTriangulation.isInnerEdge_iff_not_isBoundaryEdge`
* `FareySet.IdealTriangulation.exists_surface_forall_isInnerEdge_iff`
-/

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} (T : IdealTriangulation G p cusp ι)

/-- **The inner edges are the edges that do not lie in the boundary of the surface.** Let the
triangulation `T` cover a triangulation `T₀` of a surface glued from triangles: the map `π` from the
corners of the lifted triangles onto the corners of the triangles keeps the edges and identifies
exactly the corners in one orbit of the group. Then an edge is an inner edge of `T` if and only if
it is no boundary edge of `T₀`. -/
theorem isInnerEdge_iff_not_isBoundaryEdge {n : ℕ} {side : Fin n → Fin 3 → ι}
    (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3) (hside : T₀.side = side)
    (hπ : ∀ i j c, c ∈ T.cornerSet i j →
      side (π c).1 (π c).2 = i ∧ side (π c).1 ((π c).2 + 2) = j)
    (hinv : ∀ i j c (g : G), c ∈ T.cornerSet i j → π (g • c) = π c)
    (hsurj : ∀ a, ∃ i j, ∃ c ∈ T.cornerSet i j, π c = a)
    (hinj : ∀ i j i' j' c c', c ∈ T.cornerSet i j → c' ∈ T.cornerSet i' j' → π c = π c' →
      ∃ g : G, g • c = c') (i : ι) : T.IsInnerEdge i ↔ ¬ T₀.IsBoundaryEdge i :=
  have := T.isFareyAction
  T.forall_exists_sbtw_iff_not_isBoundaryEdge T₀ π hside hπ hinv hsurj hinj i

/-- A triangulation with finitely many edges covers a triangulation of a glued surface, whose edges
off the boundary are its inner edges. -/
theorem exists_surface_forall_isInnerEdge_iff [Finite ι] [DecidableEq ι] :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι)
      (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3), T₀.side = side ∧
      (∀ i j c, c ∈ T.cornerSet i j →
        side (π c).1 (π c).2 = i ∧ side (π c).1 ((π c).2 + 2) = j) ∧
      (∀ i j c (g : G), c ∈ T.cornerSet i j → π (g • c) = π c) ∧
      (∀ a, ∃ i j, ∃ c ∈ T.cornerSet i j, π c = a) ∧
      (∀ i j i' j' c c', c ∈ T.cornerSet i j → c' ∈ T.cornerSet i' j' → π c = π c' →
        ∃ g : G, g • c = c') ∧
      ∀ i, T.IsInnerEdge i ↔ ¬ T₀.IsBoundaryEdge i := by
  have := T.isFareyAction
  obtain ⟨n, side, T₀, π, hside, -, hπ, hinv, -, hsurj, hinj, -⟩ := T.exists_surface_lift
  exact ⟨n, side, T₀, π, hside, hπ, hinv, hsurj, hinj,
    T.isInnerEdge_iff_not_isBoundaryEdge T₀ π hside hπ hinv hsurj hinj⟩

end FareySet.IdealTriangulation
