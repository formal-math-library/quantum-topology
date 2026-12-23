/-
Topology of disjoint unions: paracompactness and spaces of maps.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Constructions.SumProd

/-!
# Disjoint unions: paracompactness and spaces of continuous maps

* `FactorizationHomology.paracompactSpace_sum`: the disjoint union of two paracompact spaces is
  paracompact.
* `FactorizationHomology.isInducing_comp_pair`: when a space `W` is covered by the images of
  two closed embeddings, the compact-open topology on the maps out of `W` is induced by the
  restrictions along the two embeddings.
-/

open Set Topology

namespace FactorizationHomology

universe v

/-- The disjoint union of two paracompact spaces is paracompact. -/
theorem paracompactSpace_sum {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ParacompactSpace X] [ParacompactSpace Y] : ParacompactSpace (X ⊕ Y) := by
  refine ⟨fun α s ho hc => ?_⟩
  obtain ⟨v₁, h₁o, h₁c, h₁f, h₁s⟩ := precise_refinement (fun a => Sum.inl ⁻¹' s a)
    (fun a => (ho a).preimage continuous_inl) (by rw [← preimage_iUnion, hc, preimage_univ])
  obtain ⟨v₂, h₂o, h₂c, h₂f, h₂s⟩ := precise_refinement (fun a => Sum.inr ⁻¹' s a)
    (fun a => (ho a).preimage continuous_inr) (by rw [← preimage_iUnion, hc, preimage_univ])
  refine ⟨α, fun a => Sum.inl '' v₁ a ∪ Sum.inr '' v₂ a, fun a => ?_, ?_, ?_, fun a => ⟨a, ?_⟩⟩
  · exact (isOpenMap_inl _ (h₁o a)).union (isOpenMap_inr _ (h₂o a))
  · refine eq_univ_of_forall ?_
    rintro (x | y)
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (h₁c ▸ mem_univ x)
      exact mem_iUnion.2 ⟨a, Or.inl ⟨x, ha, rfl⟩⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (h₂c ▸ mem_univ y)
      exact mem_iUnion.2 ⟨a, Or.inr ⟨y, ha, rfl⟩⟩
  · rintro (x | y)
    · obtain ⟨U, hU, hfin⟩ := h₁f x
      refine ⟨Sum.inl '' U, isOpenMap_inl.image_mem_nhds hU, hfin.subset ?_⟩
      rintro a ⟨_, hz, ⟨z, hzU, rfl⟩⟩
      rcases hz with ⟨z', hz', h⟩ | ⟨z', -, h⟩
      · exact ⟨z, Sum.inl_injective h ▸ hz', hzU⟩
      · exact absurd h Sum.inr_ne_inl
    · obtain ⟨U, hU, hfin⟩ := h₂f y
      refine ⟨Sum.inr '' U, isOpenMap_inr.image_mem_nhds hU, hfin.subset ?_⟩
      rintro a ⟨_, hz, ⟨z, hzU, rfl⟩⟩
      rcases hz with ⟨z', -, h⟩ | ⟨z', hz', h⟩
      · exact absurd h Sum.inl_ne_inr
      · exact ⟨z, Sum.inr_injective h ▸ hz', hzU⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact h₁s a hx
    · exact h₂s a hy

/-- Let a space `W` be covered by the images of two closed embeddings `a` and `b`.  Then the
compact-open topology on the continuous maps out of `W` is induced by the two restrictions,
along `a` and along `b`. -/
theorem isInducing_comp_pair {W W₁ W₂ Z : Type*} [TopologicalSpace W] [TopologicalSpace W₁]
    [TopologicalSpace W₂] [TopologicalSpace Z] (a : C(W₁, W)) (b : C(W₂, W))
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) (hab : range a ∪ range b = univ) :
    IsInducing fun g : C(W, Z) => (g.comp a, g.comp b) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · exact continuous_iff_le_induced.1
      ((ContinuousMap.continuous_precomp a).prodMk (ContinuousMap.continuous_precomp b))
  · rw [ContinuousMap.compactOpen_eq]
    refine le_generateFrom ?_
    rintro _ ⟨K, hK, U, hU, rfl⟩
    have h1 : IsCompact (a ⁻¹' K) := ha.isCompact_preimage hK
    have h2 : IsCompact (b ⁻¹' K) := hb.isCompact_preimage hK
    have h3 : {g : C(W, Z) | MapsTo g K U} = (fun g : C(W, Z) => (g.comp a, g.comp b)) ⁻¹'
        ({g : C(W₁, Z) | MapsTo g (a ⁻¹' K) U} ×ˢ {g : C(W₂, Z) | MapsTo g (b ⁻¹' K) U}) := by
      ext g
      constructor
      · intro hg
        exact ⟨fun x hx => hg hx, fun x hx => hg hx⟩
      · rintro ⟨hg1, hg2⟩ w hw
        rcases (hab ▸ mem_univ w : w ∈ range a ∪ range b) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact hg1 hw
        · exact hg2 hw
    change IsOpen[TopologicalSpace.induced (fun g : C(W, Z) => (g.comp a, g.comp b))
      instTopologicalSpaceProd] {g : C(W, Z) | MapsTo g K U}
    rw [h3]
    exact isOpen_induced ((ContinuousMap.isOpen_setOfPred_mapsTo h1 hU).prod
      (ContinuousMap.isOpen_setOfPred_mapsTo h2 hU))

/-- The compact-open topology on the continuous maps out of a disjoint union is induced by the
restrictions to the two summands. -/
theorem isInducing_comp_inl_inr (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] :
    IsInducing fun g : C(X ⊕ Y, Z) =>
      (g.comp ⟨Sum.inl, continuous_inl⟩, g.comp ⟨Sum.inr, continuous_inr⟩) :=
  isInducing_comp_pair ⟨Sum.inl, continuous_inl⟩ ⟨Sum.inr, continuous_inr⟩
    IsClosedEmbedding.inl IsClosedEmbedding.inr (by
      refine eq_univ_of_forall ?_
      rintro (x | y)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩)

/-- The compact-open topology on the continuous maps out of the product of a disjoint union
with a space is induced by the restrictions to the products of the two summands with the
space. -/
theorem isInducing_comp_inl_inr_prod (X Y T Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [TopologicalSpace Z] :
    IsInducing fun g : C((X ⊕ Y) × T, Z) =>
      (g.comp ⟨Prod.map Sum.inl id, continuous_inl.prodMap continuous_id⟩,
        g.comp ⟨Prod.map Sum.inr id, continuous_inr.prodMap continuous_id⟩) :=
  isInducing_comp_pair ⟨Prod.map Sum.inl id, continuous_inl.prodMap continuous_id⟩
    ⟨Prod.map Sum.inr id, continuous_inr.prodMap continuous_id⟩
    (IsClosedEmbedding.inl.prodMap IsClosedEmbedding.id)
    (IsClosedEmbedding.inr.prodMap IsClosedEmbedding.id) (by
      refine eq_univ_of_forall ?_
      rintro ⟨x | y, t⟩
      · exact Or.inl ⟨(x, t), rfl⟩
      · exact Or.inr ⟨(y, t), rfl⟩)

end FactorizationHomology
