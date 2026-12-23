import Canon.Bridge.Proofs.Export.Manifold.RegularIsotopy
import Canon.Bridge.Proofs.Export.Waldhausen.PinchedCrossingOlder
import Canon.Bridge.Proofs.Export.Waldhausen.SurfaceCharts
import Canon.Export.Waldhausen.PushEdge.Statements

/-!
# Pushing a surface across a pinched product region: proof
-/

open Set

namespace Export

open TopManifold

-- the order on sets is reached by the paths that the statement uses
attribute [local instance 10000] ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot

/-- Proof of `Export.exists_push_edge`.

Route: the crossing restricts to one of the other part of the library by `Export.SurfaceCrossing.toOther`, and
the product region is a filled pinch of it with the same image by
`Export.SurfaceCrossing.ProductRegion.toOther`,
`Export.SurfaceCrossing.ProductRegion.isFilling_fill` and
`Export.SurfaceCrossing.ProductRegion.image_fill`; the charts are
`Export.hasPlaneCharts_of_boundary_eq_empty` and `Export.hasSpaceChartsOn_of_boundary_eq_empty`;
the push is `Canon.Crossing.Pinch.IsFilling.exists_push_edge`; its isotopy is read as a homotopy
through homeomorphisms by `Export.Manifold3.homotopicWith_of_isIsotopicToIdRel`, hence as
membership in `Homeomorph.isotopicToOne` of the fixing subgroup by
`Homeomorph.mem_isotopicToOne`; the new surface is second countable as a subspace of the
3-manifold, and its crossing extends to the line by `Export.SurfaceCrossing.ofOther`.  If `T`
misses `O` the identity does. -/
theorem exists_push_edge_proved {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X}
    (hOo : IsOpen O) (hO : IsTopologicalManifold 3 O) (hO₀ : boundary 3 O = ∅)
    (h : C(X, ℝ)) {C : SurfaceCrossing S T O} (hC : C.IsTransverseRelEdge h)
    (P : C.ProductRegion) (hside : ∀ x ∈ range P.map, 0 ≤ h x)
    (hedge : ∀ x ∈ range P.map, h x = 0 → ∃ p ∈ P.rim, (p : X) = x)
    {N : Set X} (hN : IsOpen N) (hWN : range P.map ⊆ N) :
    ∃ (K : Set X) (ψ : X ≃ₜ X), IsCompact K ∧ K ⊆ N ∩ O ∧
      (∃ hψ : ψ ∈ fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0}),
        (⟨ψ, hψ⟩ : fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0})) ∈
          Homeomorph.isotopicToOne (fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0}))) ∧
      S ∩ ψ '' T ∩ O ∩ {x | 0 < h x} = (S ∩ T ∩ O ∩ {x | 0 < h x}) \ range P.map ∧
      ∃ (T₁ : Set X) (C' : SurfaceCrossing S T₁ O), C'.IsTransverseRelEdge h ∧
        IsTopologicalManifold 2 (T₁ ∩ O : Set X) ∧ boundary 2 (T₁ ∩ O : Set X) = ∅ ∧
        T₁ ∩ {x | 0 ≤ h x} = ψ '' (T ∩ {x | 0 ≤ h x}) ∧
        S ∩ T₁ ∩ O = (S ∩ T ∩ O) \ (range P.map ∩ {x | h x ≠ 0}) := by
  rcases isEmpty_or_nonempty (T ∩ O : Set X) with hT | hT
  · have hW : range P.map = ∅ :=
      range_eq_empty_iff.2 ⟨fun q => hT.false ⟨P.map (q.1, 1), P.map_one _⟩⟩
    refine ⟨∅, 1, isCompact_empty, empty_subset _, ⟨one_mem _, one_mem _⟩, ?_, T, C, hC,
      C.isSurface_right, C.boundary_right, (image_id _).symm, ?_⟩
    · rw [show ((1 : X ≃ₜ X) : X → X) = id from rfl, image_id, hW, sdiff_empty]
    · rw [hW, empty_inter, sdiff_empty]
  have hr := P.image_fill
  obtain ⟨K, ψ, hK, hKN, hψ, hmeet, T₁, C', hC', hT₁, hside', hmeet'⟩ :=
    P.isFilling_fill.exists_push_edge
      (hasPlaneCharts_of_boundary_eq_empty C.isSurface_left C.boundary_left)
      (hasPlaneCharts_of_boundary_eq_empty C.isSurface_right C.boundary_right) hOo
      (hasSpaceChartsOn_of_boundary_eq_empty hOo hO hO₀) h.continuous hC.toOther
      (hr ▸ hside) (hr ▸ hedge) hN (hr ▸ hWN)
  rw [hr] at hmeet hmeet'
  have := hO.secondCountableTopology
  have : SecondCountableTopology (T₁ ∩ O : Set X) :=
    (Topology.IsEmbedding.inclusion (inter_subset_right : T₁ ∩ O ⊆ O)).secondCountableTopology
  have hint := manifoldInterior_eq_univ_of_hasPlaneCharts hT₁
  have hmf := IsTopologicalManifold.ofOther
    (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint)
  have hmf₀ : boundary 2 (T₁ ∩ O : Set X) = ∅ := by
    rw [hmf.boundary_eq_other, Canon.manifoldBoundary, hint, compl_univ]
  have hiso : ∃ hψ' : ψ ∈ fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0}),
      (⟨ψ, hψ'⟩ : fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0})) ∈
        Homeomorph.isotopicToOne (fixingSubgroup (X ≃ₜ X) (Kᶜ ∪ {x | h x = 0})) := by
    obtain ⟨F⟩ := (Manifold3.homotopicWith_of_isIsotopicToIdRel hψ).symm
    refine ⟨(mem_fixingSubgroup_iff _).2 fun y hy => ?_,
      Homeomorph.mem_isotopicToOne.2 ⟨{ F.toHomotopy with prop' := fun t => ?_ }⟩⟩
    · simpa using (F.prop 0).2 hy
    · exact ⟨(F.prop t).1.homeomorph,
        (mem_fixingSubgroup_iff _).2 fun y hy => (F.prop t).2 hy, rfl⟩
  refine ⟨K, ψ, hK, hKN, hiso, hmeet, T₁,
    .ofOther C' C.isSurface_left C.boundary_left hmf hmf₀,
    SurfaceCrossing.isTransverseRelEdge_ofOther hC', hmf, hmf₀, hside', ?_⟩
  rw [hmeet']
  ext x
  simp only [mem_ofPred_eq, mem_sdiff, mem_inter_iff, ne_eq]
  tauto

end Export
