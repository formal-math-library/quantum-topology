/-
Rounding a triangulated surface at its vertices into a layered surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.BoxSides
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Layers
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Fill

/-!
# The rounded layering

A triangulated closed surface with vertices at different heights is, outside small boxes round the
vertices, the body of the layering of its sections.  On the boundary of a box the body is a
polyhedron of bounded size that changes only where the surface meets the boundary.

## Main statements

* `LowDimensionalTopology.Tower.exists_roundedLayering`.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Diagram Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The bound of the boundary of a box. -/
theorem boxSide_bound_le (n : ℕ) : iteratedExp 2 (8 + n + 20) ≤ iteratedExp 5 (n + 20) := by
  have key : ∀ x, 20 ≤ x → x + 8 ≤ 2 ^ x := fun x hx => by
    induction x, hx using Nat.le_induction with
    | base => norm_num
    | succ x _ ih => rw [pow_succ]; omega
  have hx : 8 + n + 20 ≤ iteratedExp 1 (n + 20) := by
    rw [iteratedExp_succ, iteratedExp_zero]
    have := key _ (Nat.le_add_left 20 n)
    omega
  refine (iteratedExp_mono_right 2 hx).trans ?_
  rw [← iteratedExp_add]
  exact iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- **A closed surface with vertices at different heights rounds into a layering**: outside small
boxes round the vertices it is the body of a layering of bounded size, which takes on the boundary
of each box one side of the surface. -/
theorem exists_roundedLayering {T : Finset (Finset Space3)}
    (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅) (hne : T.Nonempty)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3)) :
    ∃ (D : Layering) (P Y Y' : Space3 → Set Space3) (facet : Space3 → Fin 5 → Space3 →ᵃ[ℝ] ℝ),
      D.size ≤ (T.card + 20) ^ 12 ∧
      (∀ v ∈ vertices T, P v = {x | ∀ i, facet v i x ≤ 0} ∧ IsCompact (P v) ∧
        v ∈ interior (P v)) ∧
      (∀ v ∈ vertices T, ∀ w ∈ vertices T, v ≠ w → Disjoint (P v) (P w)) ∧
      (∀ t ∈ T, ∀ v ∈ vertices T, v ∉ t → Disjoint (P v) (convexHull ℝ (t : Set Space3))) ∧
      (∀ v ∈ vertices T, IsClosed (Y' v) ∧
        IsPolyhedronWith (iteratedExp 5 (T.card + 20)) (Y v) ∧
        Y v ∪ Y' v = frontier (P v) ∧
        Y v ∩ Y' v = frontier (P v) ∩ ⋃ t ∈ T, convexHull ℝ (t : Set Space3) ∧
        (Y v \ Y' v).Nonempty ∧ (Y' v \ Y v).Nonempty) ∧
      D.body D.fullSpan =
        ((⋃ t ∈ T, convexHull ℝ (t : Set Space3)) \ ⋃ v ∈ vertices T, interior (P v)) ∪
          ⋃ v ∈ vertices T, Y v := by
  obtain ⟨c, ρ, η, hR⟩ := exists_isRounding_windows hind hint hS.card_eq hheight
  set S := ⋃ t ∈ T, convexHull ℝ (t : Set Space3) with hU
  obtain ⟨N, v, D, hv, -, hsize, h⟩ :=
    exists_sectionLayering hind hint hS hb hne hheight hR hU
  have hflatS : ∀ s, (∀ x ∈ vertices T, x 2 ≠ s) → ∃ F : Set ℂ, F.Finite ∧
      ∀ z ∈ sliceSet S s, z ∉ F → ∃ d : ℂ, d ≠ 0 ∧
        ∀ᶠ y in 𝓝 z, (y ∈ sliceSet S s) ↔ ∃ r : ℝ, y - z = r • d := fun s =>
    exists_flat_slice hind hint hS hheight hU
  set B := D.body D.fullSpan
  have hB : IsClosed B := IsCompact.isClosed (by
    simpa [B, Layering.body_eq] using
      Layering.isCompact_rest (D := D) (σ := D.fullSpan) (fun _ => True) univ)
  have hmem : ∀ x ∈ vertices T, ∃ j, v j = x := fun x hx => by
    rwa [← Finset.mem_coe, ← hv] at hx
  refine ⟨D, box c ρ η, fun x => frontier (box c ρ η x) ∩ B,
    fun x => closure (frontier (box c ρ η x) \ B), boxFacet c ρ η, hsize,
    fun x _ => ⟨box_eq, isCompact_box hR.ne_zero, mem_interior_box.2
      ⟨planeProj_mem_interior_window hR.ne_zero hR.width_pos, by simpa using hR.height_pos⟩⟩,
    fun x hx w hw hne => hR.disjoint_box hx hw hne,
    fun t ht x hx hxt => hR.disjoint_box_convexHull ht hx hxt, fun x hx => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hmem x hx
    have hinter := h.frontier_inter_closure hR hU hv hflatS j
    obtain ⟨⟨y, hy, hyb, hyS⟩, y', hy', hyb'⟩ :=
      h.exists_mem_frontier hR hU hv hflatS hS hheight j
    refine ⟨isClosed_closure, ?_, ?_, hinter, ⟨y, ⟨hy, hyb⟩, fun hyc => hyS ?_⟩,
      y', subset_closure ⟨hy', hyb'⟩, fun h' => hyb' h'.2⟩
    · obtain ⟨H, hH, hHfr⟩ :=
        exists_hulls_frontier_box (v := v j) hR.ne_zero hR.width_pos hR.height_pos
      refine IsPolyhedronWith.mono (isPolyhedronWith_side (T := T) hH
        (fun t ht => (hS.card_eq t ht).le) (isClosed_frontier.inter hB) ?_ ?_ ?_) ?_
      · rw [hHfr]
        exact inter_subset_left
      · rw [hHfr, ← hinter]
        exact fun a ha => ha.1
      · rw [hHfr, sdiff_self_inter, inter_comm, hinter]
        exact inter_subset_right
      · exact boxSide_bound_le T.card
    · refine Subset.antisymm (union_subset inter_subset_left
        (closure_minimal sdiff_subset isClosed_frontier)) fun a ha => ?_
      exact (em (a ∈ B)).imp (fun h' => ⟨ha, h'⟩) fun h' => subset_closure ⟨ha, h'⟩
    · exact (hinter.subset ⟨⟨hy, hyb⟩, hyc⟩).2
  · ext x
    simp only [mem_union, Set.mem_sdiff, mem_iUnion, exists_prop, mem_inter_iff, not_exists,
      not_and]
    refine ⟨fun hx => ?_, ?_⟩
    · rcases h.mem_of_mem_body hR hU hv hflatS hx with ⟨hxS, hout⟩ | ⟨i, hi⟩
      · refine .inl ⟨hxS, fun w hw => ?_⟩
        obtain ⟨i, rfl⟩ := hmem w hw
        exact hout i
      · exact .inr ⟨v i, Finset.mem_coe.1 (hv ▸ mem_range_self i), hi, hx⟩
    · rintro (⟨hxS, hout⟩ | ⟨w, -, -, hx⟩)
      · exact h.mem_body_of_mem hR hU hv hxS
          fun i => hout _ (Finset.mem_coe.1 (hv ▸ mem_range_self i))
      · exact hx

end LowDimensionalTopology.Tower
