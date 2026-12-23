/-
The complexity of a compact surface with an orientation in local homology.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.FurtherTheorems.AlexanderNorm.Proofs.FibreSurface
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The complexity of a compact surface

The connected components of a compact topological surface with orientable interior are surfaces of
finite type, so the surface has a complexity `χ₋`, the sum of the numbers `max (-χ) 0` of its
components with the Euler characteristic `χ` of singular homology.

## Main result

* `ComparisonTheorems.ThurstonNorm.hasChiMinus_negEulerCharacteristic`: the complexity.
-/

open AlgebraicTopology Set Topology TopManifold

namespace ComparisonTheorems.ThurstonNorm

/-- **The complexity of a compact surface** with orientable interior is the sum of the numbers
`max (-χ) 0` of its connected components. -/
theorem hasChiMinus_negEulerCharacteristic {S : Type} [TopologicalSpace S] [CompactSpace S]
    (hS : IsTopologicalManifold 2 S) (ν : ROrientation ℤ 2 ↥(boundary 2 S)ᶜ) :
    Surface.HasChiMinus S (negEulerCharacteristic S) := by
  have := hS.t2Space
  have := hS.locallyPathConnectedSpace
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  let C : ConnectedComponents S → Set S := fun K => ConnectedComponents.mk ⁻¹' {K}
  have hC : ∀ K, IsClopen (C K) := fun K =>
    (isClopen_discrete {K}).preimage ConnectedComponents.continuous_coe
  have htype : ∀ K, ∃ g n, Surface.IsOfType ↥(C K) g n 0 := fun K => by
    have : CompactSpace ↥(C K) := isCompact_iff_compactSpace.1 (hC K).1.isCompact
    have : ConnectedSpace ↥(C K) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      have h : IsConnected (C x) := by
        rw [show C x = connectedComponent x from connectedComponents_preimage_singleton]
        exact isConnected_connectedComponent
      exact isConnected_iff_connectedSpace.1 h
    have hb : ∀ x : ↥(C K), x ∈ boundary 2 ↥(C K) ↔ (x : S) ∈ boundary 2 S := fun x =>
      (mem_boundary_iff_of_isOpenEmbedding (hC K).2.isOpenEmbedding_subtypeVal x).symm
    have hcl : IsClosed (boundary 2 S) :=
      isClosed_boundary_of_forall_exists_chart hS.exists_halfSpace_chart
    have hcl' : IsClosed (boundary 2 ↥(C K)) := by
      rw [boundary_subtype_of_isOpen (hC K).2]
      exact hcl.preimage continuous_subtype_val
    let i : ↥(boundary 2 ↥(C K))ᶜ → ↥(boundary 2 S)ᶜ := fun x => ⟨x.1.1, fun h => x.2 ((hb _).2 h)⟩
    have hi : IsOpenEmbedding i := by
      refine IsOpenEmbedding.of_comp _ hcl.isOpen_compl.isOpenEmbedding_subtypeVal ?_
      exact (hC K).2.isOpenEmbedding_subtypeVal.comp hcl'.isOpen_compl.isOpenEmbedding_subtypeVal
    obtain ⟨μ, -⟩ := ROrientation.exists_map_eq i hi ν
    exact FurtherTheorems.AlexanderNorm.exists_isOfType_of_rOrientation_compl_boundary
      (hS.of_isOpen (hC K).2) μ
  choose g n htype using htype
  have h : negEulerCharacteristic S = ∑ K, Surface.chiMinusOfType (g K) (n K) := by
    rw [negEulerCharacteristic, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [(htype K).eulerCharacteristic_eq_of_compact.2, Surface.chiMinusOfType]
    omega
  rw [h]
  exact Surface.hasChiMinus_of_fintype C g n (fun K => (hC K).2)
    (fun K L hKL => (disjoint_singleton.2 hKL).preimage _)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, rfl⟩) htype

end ComparisonTheorems.ThurstonNorm
