/-
A surgery along a tree clasper with two nodes which gives the space back.
-/
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph

/-!
# A trivial surgery along a clasper with two nodes

In an open piece of any space there is a connected graph clasper with two nodes and four
unknotted, unlinked leaves, and surgery along it rel anything outside the piece gives the space
back.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- In a non-empty open piece of a space there is a connected allowable clasper with two nodes,
and surgery along it, rel anything outside the piece, gives the space back. -/
theorem exists_trivial_hTree_of_isOpenEmbedding {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {X M : Type} [TopologicalSpace M] [T2Space M] {ι : W.carrier → M} (hι : IsOpenEmbedding ι)
    (m : X → M) (hm : ∀ x, m x ∉ range ι) (w : W.carrier) :
    ∃ (G : Clasper.GraphClasper W.orientation (∅ : Set W.carrier))
      (U : Set W.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → W.carrier),
      IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = 2 ∧ G.IsSurgeryTube U κ ∧
        IsSurgeryRelBoundary (fun i => ι ∘ κ i) m m := by
  obtain ⟨j, hj, hinj, hor, -⟩ := Clasper.exists_modelEmbedding W.orientation w
  have hint : ∀ x, j x ∈ (𝓡 3).interior W.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hT := Clasper.isSurgeryTube_hTree.map (o' := W.orientation) hj hinj hor hint
    (γ' := (∅ : Set W.carrier)) (fun _ => Iff.rfl)
  obtain ⟨ν, F, K, h⟩ := Clasper.exists_isSupportedExchange_hTube
  have hcon : IsConnected (Clasper.hTree.map W.orientation (∅ : Set W.carrier) j hj hinj hor hint
      (fun _ => Iff.rfl)).carrier := by
    rw [Clasper.GraphClasper.carrier_map]
    exact Clasper.isConnected_hTree_carrier.image _ hj.continuous.continuousOn
  refine ⟨_, _, _, hcon, (Clasper.GraphClasper.isAllowable_iff_of_isConnected hcon).2
    ⟨rfl, Nat.zero_lt_two⟩, rfl, hT, ?_⟩
  have hjo : IsOpenEmbedding j :=
    (Clasper.isOpenEmbedding_domRestrict_of_injOn isOpen_univ hj.continuous.continuousOn
      hinj.injOn).comp (Homeomorph.Set.univ (ℝ × ℂ)).symm.isOpenEmbedding
  have hc := Clasper.isSurgeryTube_hTree.isCompact_tubeCores
  have hF := h.exchange
  have hjF := Clasper.isOpenEmbedding_domRestrict_of_injOn (χ := j ∘ F) hc.isClosed.isOpen_compl
    (hj.continuous.comp_continuousOn hF.1.continuousOn)
    (hinj.injOn.comp hF.2.1 (mapsTo_univ _ _))
  have : IsManifold (𝓡 3) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  exact isSurgeryRelBoundary_self_of_exchange hF hc h.isCompact h.apply_of_notMem
    (hι.comp hjo) (hι.comp hjF) (isOpenSolidTori_comp_of_isFramedTubes hT.isFramedTubes hι)
    (isOpenSolidTori_comp_of_isTubeExchange hF hj.continuous hinj hι) m fun x hx => hm x (range_comp_subset_range _ _ hx)

end FiniteTypeFoundations
