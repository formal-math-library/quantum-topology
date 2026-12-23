/-
The complexes of the boundary tori of a triangulated piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceEnds
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Boundary components of a triangulated piece

If the simplices on the frontier of a triangulated piece in space cover the frontier and its
components are tori, then each component of the boundary is the subcomplex of the simplices in it
and has a vertex.

## Main results

* `LowDimensionalTopology.Tower.exists_boundary_complex`
-/

noncomputable section

open Set Topology TopManifold

namespace LowDimensionalTopology.Tower

/-- **A boundary component is a subcomplex.** -/
theorem exists_boundary_complex {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsTopologicalManifold 3 P) (hcl : IsClosed P)
    {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (c : ConnectedComponents ↥(boundary 3 P)) :
    ∃ (Tc : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (U : Set (EuclideanSpace ℝ (Fin 3)))
      (e : BoundaryPart c ≃ₜ U),
      Tc ⊆ T ∧ U = ⋃ s ∈ Tc, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∧
      U ⊆ frontier P ∧ (∀ a, (e a).1 = a.1.1.1) ∧ Nonempty (U ≃ₜ Circle × Circle) ∧
      ∃ v : U, ∃ s ∈ Tc, v.1 ∈ s := by
  classical
  have hbd := boundary_eq_preimage_frontier hM
  have hfP : frontier P ⊆ P := hcl.frontier_subset
  let f : BoundaryPart c → EuclideanSpace ℝ (Fin 3) := fun a => a.1.1.1
  have hemb : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hmem : ∀ a : BoundaryPart c, f a ∈ frontier P := fun a => by
    have h : a.1.1 ∈ boundary 3 P := a.1.2
    exact (Set.ext_iff.1 hbd _).1 h
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe c
  set x : EuclideanSpace ℝ (Fin 3) := z.1.1
  have hx : x ∈ frontier P := hmem ⟨z, hz⟩
  -- the component of the boundary is that of the frontier
  have hrange : range f = connectedComponentIn (frontier P) x := by
    refine Subset.antisymm ((isPreconnected_range hemb.continuous).subset_connectedComponentIn
      ⟨⟨z, hz⟩, rfl⟩ (range_subset_iff.2 hmem)) fun y hy => ?_
    let κ : frontier P → ↥(boundary 3 P) := fun w => ⟨⟨w.1, hfP w.2⟩, (Set.ext_iff.1 hbd _).2 w.2⟩
    have hκ : Continuous κ := (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hyF : y ∈ frontier P := connectedComponentIn_subset _ _ hy
    rw [connectedComponentIn_eq_image hx] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨⟨κ w, ?_⟩, rfl⟩
    have h := hκ.image_connectedComponent_subset ⟨x, hx⟩ (mem_image_of_mem κ hw)
    show ConnectedComponents.mk (κ w) = c
    rw [← hz]
    exact ConnectedComponents.coe_eq_coe'.2 h
  set Tc := T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) =>
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ range f
  have hU : range f = ⋃ s ∈ Tc, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2)
    have hyF : y ∈ frontier P := range_subset_iff.2 hmem hy
    obtain ⟨s, hs, hsF, hys⟩ := hfr y hyF
    refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, ?_⟩, hys⟩
    have h := (convex_convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).isPreconnected
      |>.subset_connectedComponentIn hys hsF
    rw [connectedComponentIn_eq (hrange ▸ hy : y ∈ connectedComponentIn (frontier P) x)]
      at hrange
    rwa [hrange]
  obtain ⟨y, hy⟩ : (range f).Nonempty := ⟨x, ⟨z, hz⟩, rfl⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (hU ▸ hy :
    y ∈ ⋃ s ∈ Tc, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
  obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨_, hys⟩
  exact ⟨Tc, range f, hemb.toHomeomorph, Finset.filter_subset _ _, hU, range_subset_iff.2 hmem,
    fun a => rfl, hrange ▸ htor x hx,
    ⟨v, (Finset.mem_filter.1 hs).2 (subset_convexHull ℝ _ hv)⟩, s, hs, hv⟩

end LowDimensionalTopology.Tower

end
