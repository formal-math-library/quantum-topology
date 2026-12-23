/-
Small simplices for locally finite singular cycles.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# Small simplices for locally finite chains

The homotopy operator of the theorem on small simplices keeps every simplex within its image, so it
extends to locally finite chains.  Every locally finite cycle is homologous to one whose simplices
lie in the members of a given cover.

## Main results

* `AlgebraicTopology.exists_small_locallyFinite_add`: small locally finite chains.
* `AlgebraicTopology.exists_small_locallyFinite`: small locally finite cycles.
-/

open Simplicial Set

universe u

noncomputable section

namespace AlgebraicTopology

open SingularSubdivision

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

private theorem singHop_single_mem (𝒰 : Set (Set X)) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    singHop (X := TopCat.of X) 𝒰 k (Finsupp.single s 1) ∈
      singularChainsIn X (range (SingularSimplex.toMap s)) (k + 1) :=
  singHop_mem_singularChainsIn 𝒰 ((mem_singularChainsIn_iff _).2 fun _ ht p =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset ht) ▸ ⟨p, rfl⟩)

private theorem isProperChainMap_singHop (𝒰 : Set (Set X)) (k : ℕ) :
    IsProperChainMap (X := X) (Y := X) (singHop (X := TopCat.of X) 𝒰 k) :=
  .of_carrier (fun s => range (SingularSimplex.toMap s)) (singHop_single_mem 𝒰)
    fun K hK => ⟨K, hK, fun _ ⟨_, ⟨t, ht⟩, h⟩ => ⟨t, ht.symm ▸ h⟩⟩

private theorem isProperChainMap_id : IsProperChainMap (X := X) (k := k) LinearMap.id :=
  fun K hK => ⟨K, hK, fun s t hst ht =>
    (by_contra fun h => hst (Finsupp.single_eq_of_ne (Ne.symm h)) : s = t) ▸ ht⟩

private theorem exists_range_subset {Y : TopCat.{u}} {𝒰 : Set (Set Y)}
    (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) {r s : (TopCat.toSSet.obj Y) _⦋k + 1⦌}
    (h : (Finsupp.single r 1 + -SingularHomology.intBoundary _ (k + 1)
      (singHop 𝒰 (k + 1) (Finsupp.single r 1)) + -singHop 𝒰 k (SingularHomology.intBoundary _ k
        (Finsupp.single r 1)) : (TopCat.toSSet.obj Y) _⦋k + 1⦌ →₀ ℤ) s ≠ 0) :
    ∃ U ∈ 𝒰, range (simplexEquiv Y (k + 1) s) ⊆ U := by
  have h' := (mem_support_chainEquiv Y (k + 1) _ s).1 (Finsupp.mem_support_iff.2 h)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, map_sub, map_sub, chainEquiv_intBoundary,
    chainEquiv_singHop, chainEquiv_singHop, chainEquiv_intBoundary, chainEquiv_single] at h'
  exact smallSupp_step h𝒰 _ _ h'

/-- **The theorem on small simplices for locally finite chains**: up to the boundary of a locally
finite chain, and a chain which lies where the boundary of the given one does, the simplices of a
locally finite chain lie in the members of a given cover. -/
theorem exists_small_locallyFinite_add {𝒰 : Set (Set X)} (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ)
    (c : locallyFiniteChains X (k + 1)) :
    ∃ (D : locallyFiniteChains X (k + 2)) (e : locallyFiniteChains X (k + 1)),
      (∀ S, locallyFiniteBoundary k c ∈ locallyFiniteChainsIn S k →
        e ∈ locallyFiniteChainsIn S (k + 1)) ∧
      ∀ s, (c - locallyFiniteBoundary (k + 1) D - e).1 s ≠ 0 →
        ∃ U ∈ 𝒰, range (SingularSimplex.toMap s) ⊆ U := by
  have hS := isProperChainMap_singHop 𝒰 (k + 1)
  have hS' := isProperChainMap_singHop 𝒰 k
  have hb := isProperChainMap_succBoundary X k
  have hb' := isProperChainMap_succBoundary X (k + 1)
  have h1 : extendChainMap isProperChainMap_id c = c := Subtype.ext (funext fun s =>
    (finsum_eq_single _ s fun t ht => by
      rw [LinearMap.id_apply, Finsupp.single_eq_of_ne ht.symm, mul_zero]).trans (by simp))
  refine ⟨extendChainMap hS c, extendChainMap hS' (locallyFiniteBoundary k c), fun S hc =>
    extendChainMap_mem _ (fun z hz => (mem_singularChainsIn_iff _).2 fun t ht p => ?_) hc,
      fun s hs => ?_⟩
  · have ht' := Finsupp.mem_support_iff.1 ht
    rw [chainMap_apply_eq_finsum] at ht'
    obtain ⟨r, hr⟩ : ∃ r, z r * _ ≠ 0 := by
      by_contra! h'
      exact ht' (finsum_eq_zero_of_forall_eq_zero h')
    obtain ⟨q, hq⟩ := (mem_singularChainsIn_iff _).1 (singHop_single_mem 𝒰 r) t
      (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hr)) p
    exact hq ▸ (mem_singularChainsIn_iff _).1 hz r
      (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hr)) q
  · have h : extendChainMap ((isProperChainMap_id.add (hb'.comp hS).neg).add (hS'.comp hb).neg) c =
        c - locallyFiniteBoundary (k + 1) (extendChainMap hS c) -
          extendChainMap hS' (locallyFiniteBoundary k c) := by
      rw [extendChainMap_add (isProperChainMap_id.add (hb'.comp hS).neg) (hS'.comp hb).neg,
        extendChainMap_add isProperChainMap_id (hb'.comp hS).neg, extendChainMap_neg (hS'.comp hb),
        extendChainMap_neg (hb'.comp hS), extendChainMap_comp hb' hS, extendChainMap_comp hS' hb,
        h1, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rfl
    rw [← h, extendChainMap_apply] at hs
    obtain ⟨r, hr⟩ : ∃ r, c.1 r * _ ≠ 0 := by
      by_contra! h'
      exact hs (finsum_eq_zero_of_forall_eq_zero h')
    exact exists_range_subset (Y := TopCat.of X) h𝒰 (right_ne_zero_of_mul hr)

/-- **The theorem on small simplices for locally finite cycles**: up to the boundary of a locally
finite chain, the simplices of a locally finite cycle lie in the members of a given cover. -/
theorem exists_small_locallyFinite {𝒰 : Set (Set X)} (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ)
    {c : locallyFiniteChains X (k + 1)} (hc : locallyFiniteBoundary k c = 0) :
    ∃ D : locallyFiniteChains X (k + 2), ∀ s, (c - locallyFiniteBoundary (k + 1) D).1 s ≠ 0 →
      ∃ U ∈ 𝒰, range (SingularSimplex.toMap s) ⊆ U := by
  obtain ⟨D, e, he, h⟩ := exists_small_locallyFinite_add h𝒰 c
  have h0 : e = 0 := Subtype.ext (funext fun s => by
    by_contra hs
    exact he ∅ (hc ▸ zero_mem _) s hs (stdSimplex.vertex 0))
  rw [h0, sub_zero] at h
  exact ⟨D, h⟩

end AlgebraicTopology
