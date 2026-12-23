/-
The height system of a space over the complement of a closed subset of a compact space.
-/
import Canon.Lemmas.Duality.Height
import Canon.Lemmas.Duality.HeightSupport

/-!
# The height system of a cover of a complement

Let `Z` be a subset of a compact Hausdorff space `X`, let `p : E → ↥Zᶜ` be a continuous map, for
instance an infinite cyclic cover of the complement of `Z`, and let `h : E → ℝ` be a continuous
function such that `(p, h)` is proper: the part of bounded height of the preimage of a compact
subset of the complement is compact.

* `AlgebraicTopology.endNhds p`: the preimages in `E` of the punctured neighbourhoods `N ∖ Z` of
  `Z`, for `N` open in `X` and containing `Z`.
* `AlgebraicTopology.isHeightSystem_endNhds`: `h` and these sets form a height system
  (`AlgebraicTopology.IsHeightSystem`).
* `AlgebraicTopology.preimage_eq_of_mem_endNhds`: the members of `endNhds p` are invariant under
  the maps of `E` over the complement, in particular under deck transformations.
* `AlgebraicTopology.isHeightSystem_endNhds_of_isHeight`: the case of an infinite cyclic cover
  `p` of the complement (`IsAddQuotientCoveringMap p ℤ`) with a height function
  (`CyclicCovering.IsHeight h`), and `AlgebraicTopology.vadd_mem_iff_of_mem_endNhds`: the deck
  transformations preserve the members of `endNhds p`.
-/

universe u v

open Set

namespace AlgebraicTopology

variable {X : Type v} [TopologicalSpace X] {Z : Set X} {E : Type u} [TopologicalSpace E]

/-- The neighbourhoods in `E` of the end along `Z`, for a map `p` from `E` to the complement of
`Z`: the preimages of the sets `N ∖ Z`, where `N` is an open subset of `X` containing `Z`. -/
def endNhds (p : E → ↥Zᶜ) : Set (Set E) :=
  {G | ∃ N : Set X, IsOpen N ∧ Z ⊆ N ∧ G = p ⁻¹' (Subtype.val ⁻¹' N)}

omit [TopologicalSpace E] in
/-- The members of `endNhds p` are invariant under every map `f` of `E` into itself that
commutes with `p`. -/
theorem preimage_eq_of_mem_endNhds {p : E → ↥Zᶜ} {G : Set E} (hG : G ∈ endNhds p) {f : E → E}
    (hf : ∀ x, p (f x) = p x) : f ⁻¹' G = G := by
  obtain ⟨N, -, -, rfl⟩ := hG
  ext x
  simp only [mem_preimage, hf x]

/-- Let `Z` be a subset of a compact Hausdorff space, `p` a continuous map from `E` to the
complement of `Z`, and `h` a continuous function on `E` such that the points of height at most
`a` in absolute value over a compact subset of the complement form a compact set, for every `a`.
Then `h` and the preimages of the punctured neighbourhoods of `Z` form a height system. -/
theorem isHeightSystem_endNhds [T2Space X] [CompactSpace X] {p : E → ↥Zᶜ} {h : E → ℝ}
    (hp : Continuous p) (hh : Continuous h)
    (hproper : ∀ C : Set ↥Zᶜ, IsCompact C → ∀ a : ℝ, IsCompact (p ⁻¹' C ∩ {x | |h x| ≤ a})) :
    IsHeightSystem h (endNhds p) where
  continuous := hh
  nonempty := ⟨univ, univ, isOpen_univ, subset_univ _, rfl⟩
  isOpen := by
    rintro G ⟨N, hN, -, rfl⟩
    exact (hN.preimage continuous_subtype_val).preimage hp
  directed := by
    rintro G₁ ⟨N₁, hN₁, hZ₁, rfl⟩ G₂ ⟨N₂, hN₂, hZ₂, rfl⟩
    exact ⟨_, ⟨N₁ ∩ N₂, hN₁.inter hN₂, subset_inter hZ₁ hZ₂, rfl⟩, subset_rfl⟩
  isCompact := by
    rintro G ⟨N, hN, hZ, rfl⟩ a
    have hC : IsCompact (Subtype.val ⁻¹' Nᶜ : Set ↥Zᶜ) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
      have h1 : Zᶜ ∩ Nᶜ = Nᶜ := inter_eq_right.2 (compl_subset_compl.2 hZ)
      rw [h1]
      exact hN.isClosed_compl.isCompact
    exact hproper _ hC a
  exists_disjoint := by
    intro K hK
    have hK' : IsCompact (Subtype.val '' (p '' K) : Set X) :=
      (hK.image hp).image continuous_subtype_val
    refine ⟨_, ⟨(Subtype.val '' (p '' K))ᶜ, hK'.isClosed.isOpen_compl, ?_, rfl⟩, ?_⟩
    · rintro z hz ⟨y, -, rfl⟩
      exact y.2 hz
    · rw [Set.disjoint_left]
      intro x hxK hxG
      exact hxG ⟨p x, mem_image_of_mem p hxK, rfl⟩

/-! ### Infinite cyclic covers -/

section CyclicCover

variable [AddAction ℤ E] {p : E → ↥Zᶜ}

/-- A height function on an infinite cyclic cover `p` of the complement of a subset `Z` of a
compact Hausdorff space forms a height system with the preimages of the punctured neighbourhoods
of `Z`. -/
theorem isHeightSystem_endNhds_of_isHeight [T2Space X] [CompactSpace X] {h : E → ℝ}
    (hp : IsAddQuotientCoveringMap p ℤ) (hh : CyclicCovering.IsHeight h) :
    IsHeightSystem h (endNhds p) :=
  isHeightSystem_endNhds hp.continuous hh.continuous fun C hC a => by
    have h1 : {x : E | |h x| ≤ a} = h ⁻¹' Icc (-a) a := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    rw [h1]
    exact hh.isCompact_preimage_inter hp hC (-a) a

/-- The deck transformations of an infinite cyclic cover `p` of the complement of `Z` preserve
the preimages of the punctured neighbourhoods of `Z`. -/
theorem vadd_mem_iff_of_mem_endNhds (hp : IsAddQuotientCoveringMap p ℤ) {G : Set E}
    (hG : G ∈ endNhds p) (g : ℤ) (x : E) : g +ᵥ x ∈ G ↔ x ∈ G := by
  have h1 := preimage_eq_of_mem_endNhds hG (f := fun y => g +ᵥ y) fun y => hp.map_vadd g
  exact (Set.ext_iff.1 h1 x)

end CyclicCover

end AlgebraicTopology
