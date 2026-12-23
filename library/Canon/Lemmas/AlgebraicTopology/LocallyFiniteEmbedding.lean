/-
The images of locally finite chains under closed embeddings.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains

/-!
# Locally finite chains of closed subspaces

A locally finite chain whose simplices lie in a closed subspace is the image of a chain of the
subspace.

## Main results

* `AlgebraicTopology.exists_locallyFinitePush_eq`
* `AlgebraicTopology.locallyFinitePush_apply_eq`: the image of a chain over a set.
-/

open Simplicial Set Function Topology

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {f : C(X, Y)}

/-- If the image of a finite chain under an injective map is carried by `S`, the chain is carried by
the preimage of `S`. -/
theorem mem_singularChainsIn_preimage (hf : Injective f) {S : Set Y} {c : singularChain X k}
    (hc : singularChainPush k f c ∈ singularChainsIn Y S k) :
    c ∈ singularChainsIn X (f ⁻¹' S) k :=
  mem_singularChainsIn_of_singularChainPush_mem hf (by
    rw [image_preimage_eq_inter_range]
    exact mem_singularChainsIn_inter hc
      (singularChainPush_mem_singularChainsIn_of_forall k f mem_range_self c))

/-- **The locally finite chains carried by a closed subspace** are the images of those of the
subspace. -/
theorem exists_locallyFinitePush_eq (hf : IsClosedEmbedding f) {c : locallyFiniteChains Y k}
    (hc : c ∈ locallyFiniteChainsIn (range f) k) :
    ∃ y : locallyFiniteChains X k, locallyFinitePush k hf.isProperMap y = c := by
  let y : locallyFiniteChains X k := ⟨fun t => c.1 (singularSimplexMap k f t), fun K hK =>
    ((c.2 _ (hK.image f.continuous)).preimage
      (singularSimplexMap_injective k hf.injective).injOn).subset
        fun t ⟨ht, p, hp⟩ => ⟨ht, p, by
          rw [toMap_singularSimplexMap]
          exact mem_image_of_mem f hp⟩⟩
  refine ⟨y, Subtype.ext (funext fun s => ?_)⟩
  by_cases hs : s ∈ range (singularSimplexMap k f)
  · obtain ⟨t, rfl⟩ := hs
    exact locallyFinitePush_apply hf.isProperMap hf.injective y t
  · have h0 : c.1 s = 0 := by
      by_contra h
      obtain ⟨e, he⟩ := exists_singularChainPush_eq_of_isEmbedding hf.isEmbedding
        (single_mem_singularChainsIn_of_forall_mem s (hc s h) 1)
      have h1 := (DFunLike.congr_fun he s).symm.trans (Finsupp.mapDomain_of_notMem_range e s hs)
      rw [Finsupp.single_eq_same] at h1
      exact one_ne_zero h1
    refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).trans h0.symm
    rw [singularChainPush_single, Finsupp.single_eq_of_ne fun h => hs ⟨t, h.symm⟩, mul_zero]

/-- The image of a locally finite chain over a set is that of a finite chain which agrees with it
over the preimage. -/
theorem locallyFinitePush_apply_eq (hf : IsProperMap f) {K : Set Y} {c : locallyFiniteChains X k}
    {z : singularChain X k} (hz : ∀ s, SimplexMeets s (f ⁻¹' K) → z s = c.1 s)
    {t : (TopCat.toSSet.obj (TopCat.of Y)) _⦋k⦌} (ht : SimplexMeets t K) :
    (locallyFinitePush k hf c).1 t = singularChainPush k f z t :=
  extendChainMap_apply_eq _ (fun s t hst ⟨p, hp⟩ => by
    rw [singularChainPush_single] at hst
    obtain rfl := (Finsupp.single_apply_ne_zero.1 hst).1
    rw [toMap_singularSimplexMap] at hp
    exact ⟨p, hp⟩) hz ht

end AlgebraicTopology
