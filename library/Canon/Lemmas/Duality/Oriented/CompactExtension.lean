/-
Extending cocycles with compact support along an open embedding, with control of the difference.
-/
import Canon.Lemmas.Duality.Oriented.OpenEmbedding

/-!
# Extension by zero, keeping the support

An open embedding `ι : Y → M` into a Hausdorff space lets one extend a cocycle of `Y` which
vanishes off a compact set `K` to one of `M` which vanishes off `ι '' K`; the pull-back of the
extension differs from the given cocycle by the coboundary of a cochain which itself vanishes off
`K`.

## Main results

* `AlgebraicTopology.exists_isVanishingOn_compl_image_extension`.
* `AlgebraicTopology.Oriented.cupPairing_pullback`: the pairing on an open set which contains the
  image, computed on the source.
-/

open Set Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {k : ℕ} {ι : C(Y, M)}

/-- **Extension by zero, with the support.**  A cocycle vanishing off a compact `K` is, up to the
coboundary of a cochain vanishing off `K`, the pull-back of one vanishing off the image of `K`. -/
theorem exists_isVanishingOn_compl_image_extension [T2Space M] (hι : IsOpenEmbedding ι)
    {K : Set Y} (hK : IsCompact K) {φ' : singularCochain Y ℚ (k + 1)}
    (hφK : IsVanishingOn φ' Kᶜ) (hφ : singularCoboundary ℚ Y ℚ (k + 1) φ' = 0) :
    ∃ φ : singularCochain M ℚ (k + 1), IsVanishingOn φ (ι '' K)ᶜ ∧
      singularCoboundary ℚ M ℚ (k + 1) φ = 0 ∧
      ∃ η : singularCochain Y ℚ k, IsVanishingOn η Kᶜ ∧
        singularCochainMap ℚ ℚ (k + 1) ι φ = φ' + singularCoboundary ℚ Y ℚ k η := by
  have hK' : IsCompact (ι '' K) := hK.image ι.continuous
  have hpre : ι ⁻¹' (ι '' K)ᶜ = Kᶜ := by rw [preimage_compl, preimage_image_eq _ hι.injective]
  have hmem : φ' ∈ relativeCocycles ℚ Y ℚ (ι ⁻¹' (ι '' K)ᶜ) (k + 1) := by
    rw [hpre]
    exact ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ⟩
  have hUV : interior (range ι) ∪ interior (ι '' K)ᶜ = univ := by
    rw [hι.isOpen_range.interior_eq, hK'.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
    exact fun x => (em (x ∈ ι '' K)).imp (fun h => image_subset_range _ _ h) id
  obtain ⟨c, hc⟩ := (relativeCohomology.bijective_map_excision ℚ ℚ ι hι.isEmbedding (ι '' K)ᶜ hUV
    (k + 1) (mapsTo_preimage ι _)).2 (Submodule.Quotient.mk ⟨φ', hmem⟩)
  obtain ⟨⟨φ, hφ'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hc
  obtain ⟨η, hη, hη'⟩ := mem_relativeCoboundaries_succ_iff.1 hc
  refine ⟨φ, mem_relativeCochains_iff_isVanishingOn.1 hφ'.1, hφ'.2, η, ?_, ?_⟩
  · have h := mem_relativeCochains_iff_isVanishingOn.1 hη
    rwa [hpre] at h
  · rw [hη', add_sub_cancel]
    rfl

namespace Oriented

variable {n : ℕ} {O' : singularChain Y n → Y → Prop} {O : singularChain M n → M → Prop}

/-- **The cup pairing on an open set containing the image of an open embedding.**  For a cocycle
on `W` and a cocycle vanishing off a compact subset of the image, the pairing on `W` is the
pairing of the pull-backs on the source. -/
theorem cupPairing_pullback [T2Space Y] [T2Space M] (hι : IsOpenEmbedding ι)
    (hO' : IsOrientation O') (hO : IsOrientation O) (hor : MapsOrientation ι O' O) {W : Set M}
    (hW : IsOpen W) (hιW : range ι ⊆ W) {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain M ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles (range ι) q) :
    cupPairing O W ψ φ =
      cupPairing O' univ (singularCochainMap ℚ ℚ j ι ψ) (singularCochainMap ℚ ℚ q ι φ) := by
  obtain ⟨K, hK, hKι, hφK⟩ := hφ.1
  have hKc : IsCompact (ι ⁻¹' K) := hι.isInducing.isCompact_preimage' hK hKι
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hKc
  have hpush := hz.singularChainPush hι.injective hor
  rw [image_preimage_eq_of_subset hKι] at hpush
  have hall : z ∈ singularChainsIn Y univ n :=
    (mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _
  have hmem : singularChainPush n ι z ∈ singularChainsIn M W n :=
    singularChainPush_mem_singularChainsIn_of_forall n ι (fun y => hιW (mem_range_self y)) z
  have hψ' : singularCochainMap ℚ ℚ j ι ψ ∈ cocyclesOn (univ : Set Y) j := by
    rw [show (univ : Set Y) = ι ⁻¹' W from
      (eq_univ_of_forall (s := ι ⁻¹' W) fun y => hιW (mem_range_self y)).symm]
    exact singularCochainMap_mem_cocyclesOn ι hψ
  rw [cupPairing_eq hO hW hjq hψ hφ.2 hK (hKι.trans hιW) hφK hmem hpush,
    cupPairing_eq hO' isOpen_univ hjq hψ'
      (singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ).2 hKc (subset_univ _)
      (IsVanishingOn.singularCochainMap ℚ ι hφK) hall hz,
    ← singularCochainMap_cochainCupAux, ← linearCombination_singularCochainMap_eq (R := ℚ)]

end Oriented

end AlgebraicTopology
