/-
Lemmas only: the signs of the closed components of a curve.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum

/-!
# The signs of the closed components of a curve

## Main results

* `BareCurves.closedSign_apply`: the sign of a component of an open and closed part.
* `BareCurves.finprod_closedSign_sum`: the sign of a disjoint union is the product.
-/

open AlgebraicTopology Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Component

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {f : S → T}
  (hf : IsClosedEmbedding f) (hf' : IsOpenMap f)
include hf hf'

/-- The components of an open and closed part. -/
theorem image_component_of_isClosedEmbedding (p : S) :
    f '' connectedComponent p = connectedComponent (f p) := by
  refine (hf.continuous.image_connectedComponent_subset p).antisymm fun q hq => ?_
  have h1 : connectedComponent (f p) ⊆ range f :=
    IsClopen.connectedComponent_subset ⟨hf.isClosed_range, hf'.isOpen_range⟩ ⟨p, rfl⟩
  obtain ⟨r, rfl⟩ := h1 hq
  exact mem_image_of_mem f ((isPreconnected_connectedComponent.preimage_of_isOpenMap hf.injective
    hf' h1).subset_connectedComponent mem_connectedComponent hq)

/-- The components of an open and closed part are components of the whole. -/
theorem injective_mapComponents : Injective hf.continuous.connectedComponentsMap := by
  intro K K' h
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe K'
  have h1 : f p ∈ connectedComponent (f q) := ConnectedComponents.coe_eq_coe'.1 h
  rw [← image_component_of_isClosedEmbedding hf hf'] at h1
  obtain ⟨r, hr, hrp⟩ := h1
  exact ConnectedComponents.coe_eq_coe'.2 (hf.injective hrp ▸ hr)

variable [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) T]
  (hb : ∀ p, f p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary S)
include hb

/-- **The sign of a component** of an open and closed part. -/
theorem closedSign_apply (p : S) : closedSign (f p) = closedSign p := by
  have h1 := eulerCharacteristic_eq_of_homeomorph
    (hf.isEmbedding.homeomorphImage (connectedComponent p))
  rw [closedSign, closedSign, ← image_component_of_isClosedEmbedding hf hf', ← h1]
  classical exact if_congr (by simp [Set.Nonempty, hb]) rfl rfl

/-- The signs of the components of an open and closed part. -/
theorem finprod_mem_range_closedSign :
    ∏ᶠ K ∈ range hf.continuous.connectedComponentsMap, closedSign (Quotient.out K) =
      ∏ᶠ K : ConnectedComponents S, closedSign (Quotient.out K) := by
  have h1 {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 2) U] (p : U) :
      closedSign (Quotient.out (ConnectedComponents.mk p)) = closedSign p := by
    rw [closedSign, closedSign, connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1
      (Quotient.out_eq (ConnectedComponents.mk p)))]
  rw [finprod_mem_range (injective_mapComponents hf hf')]
  refine finprod_congr fun K => ?_
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
  exact (h1 (f p)).trans ((closedSign_apply hf hf' hb p).trans (h1 p).symm)

end Component

/-- **The sign of a disjoint union** is the product of the signs. -/
theorem finprod_closedSign_sum {X : Type} [TopologicalSpace X] {L : Set X} (u v : BareMap L) :
    ∏ᶠ K : ConnectedComponents (u.sum v).carrier, closedSign (Quotient.out K) =
      (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) *
        ∏ᶠ K : ConnectedComponents v.carrier, closedSign (Quotient.out K) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (u.carrier ⊕ v.carrier)
  have : Finite (ConnectedComponents (u.carrier ⊕ v.carrier)) := finite_of_compact_of_discrete
  have hl : IsClosedEmbedding (Sum.inl : u.carrier → u.carrier ⊕ v.carrier) := .inl
  have hr : IsClosedEmbedding (Sum.inr : v.carrier → u.carrier ⊕ v.carrier) := .inr
  have h1 : range hl.continuous.connectedComponentsMap ∪
      range hr.continuous.connectedComponentsMap = univ := eq_univ_of_forall fun K => by
    obtain ⟨p | p, rfl⟩ := ConnectedComponents.surjective_coe K
    exacts [.inl ⟨.mk p, rfl⟩, .inr ⟨.mk p, rfl⟩]
  have h2 : Disjoint (range hl.continuous.connectedComponentsMap)
      (range hr.continuous.connectedComponentsMap) := by
    rw [disjoint_left]
    rintro _ ⟨K, rfl⟩ ⟨K', h⟩
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe K'
    have h3 : (Sum.inr q : u.carrier ⊕ v.carrier) ∈ connectedComponent (Sum.inl p) :=
      ConnectedComponents.coe_eq_coe'.1 h
    rw [← image_component_of_isClosedEmbedding hl isOpenMap_inl] at h3
    exact Sum.inl_ne_inr h3.choose_spec.2
  rw [← finprod_mem_range_closedSign hl isOpenMap_inl
      (by simp [ModelWithCorners.boundary_disjointUnion]),
    ← finprod_mem_range_closedSign hr isOpenMap_inr
      (by simp [ModelWithCorners.boundary_disjointUnion]),
    ← finprod_mem_union h2 (toFinite _) (toFinite _), h1, finprod_mem_univ]
  rfl

end BareCurves
