/-
Bases of neighbourhoods for branched coverings.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Hausdorff

/-!
# Small components of preimages

## Main results

* `BranchedCover.hasBasis_connectedComponentIn_preimage`: for a closed map with finite fibres
  from a locally connected Hausdorff space, the components of the preimages of the
  neighbourhoods of `p x` form a basis of neighbourhoods of `x`.
* `BranchedCover.hasBasis_nhds_preimage`: a basis of open neighbourhoods that are connected inside
  a set goes to such a basis under a homeomorphism.
* `BranchedCover.dense_preimage_compl`: the complement of a set is dense if the points of the set
  have such bases.
-/

open Set Topology

namespace BranchedCover

/-- For a closed continuous map `p` with finite fibres from a locally connected Hausdorff space,
the components at `x` of the preimages of the open neighbourhoods of `p x` form a basis of
neighbourhoods of `x`. -/
theorem hasBasis_connectedComponentIn_preimage {M S : Type*} [TopologicalSpace M]
    [TopologicalSpace S] [T2Space M] [LocallyConnectedSpace M] {p : M → S} (hp : Continuous p)
    (hcl : IsClosedMap p) (x : M) (hfin : (p ⁻¹' {p x}).Finite) :
    (𝓝 x).HasBasis (fun U : Set S => IsOpen U ∧ p x ∈ U)
      (fun U => connectedComponentIn (p ⁻¹' U) x) := by
  refine ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
  · -- separate `x` from the rest of its fibre
    have hdisj : Disjoint ({x} : Set M) (p ⁻¹' {p x} \ {x}) :=
      disjoint_left.2 fun y hy hy' => hy'.2 hy
    obtain ⟨A, B, hA, hB, hxA, hFB, hAB⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton
        (hfin.subset sdiff_subset).isCompact hdisj
    have hxA' : x ∈ A := hxA rfl
    set A' : Set M := A ∩ interior N with hA'
    have hA'o : IsOpen A' := hA.inter isOpen_interior
    have hxA'' : x ∈ A' := ⟨hxA', mem_interior_iff_mem_nhds.2 hN⟩
    have hA'B : Disjoint A' B := hAB.mono_left inter_subset_left
    set U : Set S := (p '' (A' ∪ B)ᶜ)ᶜ with hU
    have hUo : IsOpen U := (hcl _ (hA'o.union hB).isClosed_compl).isOpen_compl
    have hxU : p x ∈ U := by
      rintro ⟨y, hy, hyx⟩
      by_cases hyx' : y = x
      · exact hy (Or.inl (hyx' ▸ hxA''))
      · exact hy (Or.inr (hFB ⟨hyx, hyx'⟩))
    have hsub : p ⁻¹' U ⊆ A' ∪ B := by
      intro y hy
      by_contra hcon
      exact hy ⟨y, hcon, rfl⟩
    refine ⟨U, ⟨hUo, hxU⟩, ?_⟩
    have hC : connectedComponentIn (p ⁻¹' U) x ⊆ A' :=
      IsPreconnected.subset_left_of_subset_union hA'o hB hA'B
        ((connectedComponentIn_subset _ _).trans hsub)
        ⟨x, mem_connectedComponentIn hxU, hxA''⟩ isPreconnected_connectedComponentIn
    exact hC.trans (inter_subset_right.trans interior_subset)
  · rintro ⟨U, ⟨hUo, hxU⟩, hUN⟩
    exact Filter.mem_of_superset
      ((hUo.preimage hp).connectedComponentIn.mem_nhds (mem_connectedComponentIn hxU)) hUN

/-- Arbitrarily small open neighbourhoods that are connected inside a set are carried along
homeomorphisms. -/
theorem hasBasis_nhds_preimage {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (h : M' ≃ₜ M) {A : Set M} {x : M'}
    (hb : (𝓝 (h x)).HasBasis (fun V : Set M => IsOpen V ∧ h x ∈ V ∧ IsConnected (V ∩ A)) id) :
    (𝓝 x).HasBasis (fun V : Set M' => IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ h ⁻¹' A)) id := by
  rw [h.nhds_eq_comap x]
  refine (hb.comap h).to_hasBasis (fun V hV => ?_) fun W hW => ?_
  · refine ⟨h ⁻¹' V, ⟨hV.1.preimage h.continuous, hV.2.1, ?_⟩, subset_rfl⟩
    rw [← preimage_inter, ← h.image_symm]
    exact hV.2.2.image _ h.symm.continuous.continuousOn
  · refine ⟨h '' W, ⟨h.isOpenMap _ hW.1, ⟨x, hW.2.1, rfl⟩, ?_⟩,
      (preimage_image_eq W h.injective).subset⟩
    rw [← image_inter_preimage]
    exact hW.2.2.image _ h.continuous.continuousOn

/-- If the points over `L` have arbitrarily small neighbourhoods with connected, and so nonempty,
part off `L`, then the part off `L` is dense. -/
theorem dense_preimage_compl {M S : Type*} [TopologicalSpace M] {p : M → S} {L : Set S}
    (hb : ∀ x ∈ p ⁻¹' L,
      (𝓝 x).HasBasis (fun V : Set M => IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ p ⁻¹' Lᶜ)) id) :
    Dense (p ⁻¹' Lᶜ) := fun x => by
  by_cases hx : p x ∈ L
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨V, ⟨-, -, hV⟩, hVN⟩ := (hb x hx).mem_iff.1 hN
    exact hV.nonempty.mono (inter_subset_inter_left _ hVN)
  · exact subset_closure hx

end BranchedCover
