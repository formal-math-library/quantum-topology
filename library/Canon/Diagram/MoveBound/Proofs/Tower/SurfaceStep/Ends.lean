/-
The copies over the boundary in the cut of a lettered surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Sides

/-!
# The ends of a cut surface

Over a boundary vertex the cut has both copies when the vertex is a midpoint and one copy when it
is none.  So a match of boundaries matches the ends.

## Main results

* `LowDimensionalTopology.Tower.IsLetteredSurface.isEndLift_iff`: the ends.
* `LowDimensionalTopology.Tower.IsBoundaryMatch.isEndLift_iff`: **a match keeps the ends**.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {S : Finset (Finset α)} {W : Finset α}
  {ψ : α → α → FreeGroup (β × β)} {lab : α → β × β} {L : α → β → ZMod 2}

/-- A midpoint on the boundary is on an arc. -/
theorem mem_arcVertices_of_boundary {v : α} (hvW : v ∈ W) (hv : v ∈ vertices (boundary S)) :
    v ∈ arcVertices S W := by
  classical
  exact Finset.mem_filter.2 ⟨hvW, v, hvW, hv, .refl⟩

/-- **The ends**: both copies over a midpoint on the boundary, one over another boundary vertex. -/
theorem IsLetteredSurface.isEndLift_iff (hA : IsLetteredSurface S W ψ lab L)
    {z : α × Option Bool} :
    IsEndLift S W ψ z ↔ z.1 ∈ vertices (boundary S) ∧ (z.2 = none ↔ z.1 ∉ W) := by
  obtain ⟨v, o⟩ := z
  constructor
  · rintro ⟨hz, hv⟩
    obtain ⟨u, hu, hzu⟩ := TriangleSurface.mem_vertices.1 hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hzu
    refine ⟨hv, ?_⟩
    unfold cutLift at hx
    split_ifs at hx with hxa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hx
    · simp [arcVertices_subset hxa]
    · simpa using fun h => hxa (mem_arcVertices_of_boundary h hv)
  · rintro ⟨hv, ho⟩
    refine ⟨?_, hv⟩
    suffices ∃ t ∈ S, v ∈ t ∧ cutLift S W ψ t v = (v, o) by
      obtain ⟨t, ht, hvt, h⟩ := this
      exact TriangleSurface.mem_vertices.2
        ⟨_, Finset.mem_image_of_mem _ ht, Finset.mem_image.2 ⟨v, hvt, h⟩⟩
    simp only at hv ho
    by_cases hvW : v ∈ W
    · obtain ⟨σ, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => ho.1 h hvW
      obtain ⟨e, he⟩ : ((edges S).filter fun e => v ∈ e ∧ e ⊆ W).Nonempty := Finset.card_pos.1
        (by rw [hA.marked.card_curve_at hA.surface hA.zero hvW, if_pos hv]; omega)
      obtain ⟨he, hve, heW⟩ := Finset.mem_filter.1 he
      obtain ⟨t, ht, het, hside⟩ :=
        exists_cutSide_eq hA.surface hA.cocycle hA.marked hA.zero he heW σ
      exact ⟨t, ht, het hve,
        by rw [cutLift, if_pos (mem_arcVertices_of_boundary hvW hv), hside v hve]⟩
    · obtain ⟨t, ht, hvt⟩ := TriangleSurface.mem_vertices.1 (vertices_boundary_subset hv)
      exact ⟨t, ht, hvt, by rw [cutLift, if_neg fun h => hvW (arcVertices_subset h), ho.2 hvW]⟩

/-- **A match keeps the ends**, with their sides. -/
theorem IsBoundaryMatch.isEndLift_iff {α' : Type*} [DecidableEq α'] {S' : Finset (Finset α')}
    {W' : Finset α'} {ψ' : α' → α' → FreeGroup (β × β)} {lab' : α' → β × β}
    {L' : α' → β → ZMod 2} {h : α → α'} (hh : IsBoundaryMatch S W ψ lab L S' W' ψ' lab' L' h)
    (hA : IsLetteredSurface S W ψ lab L) (hB : IsLetteredSurface S' W' ψ' lab' L')
    {z : α × Option Bool} (hz : z.1 ∈ vertices (boundary S)) :
    IsEndLift S' W' ψ' (h z.1, z.2) ↔ IsEndLift S W ψ z := by
  rw [hA.isEndLift_iff, hB.isEndLift_iff]
  simp [hz, Finset.mem_coe.1 (hh.bijOn.mapsTo hz), hh.mark z.1 hz]

end LowDimensionalTopology.Tower
