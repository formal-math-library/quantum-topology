/-
Fundamental chains of an open part of an oriented manifold.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteEmbedding
import Canon.Lemmas.Duality.OrientationPullback

/-!
# Fundamental chains of an open part

Let `X` be an open part of an oriented manifold `Y`.  A fundamental chain of a subset of `Y` is, up
to a chain near the rest of `Y`, a fundamental chain in `X`.

## Main results

* `AlgebraicTopology.exists_isOrientedFundamentalChain_diff`.
-/

open CategoryTheory Opposite Set Simplicial Topology

noncomputable section

namespace AlgebraicTopology

/-- The pull-back of an orientation along the identity is the orientation. -/
theorem IsOrientation.pullbackOrientation_id {M : Type} [TopologicalSpace M] {n : ℕ}
    {O : singularChain M n → M → Prop} (hO : IsOrientation O) :
    pullbackOrientation (ContinuousMap.id M) O = O := by
  have h1 : ∀ z : singularChain M n, singularChainPush n (ContinuousMap.id M) z = z :=
    fun z => Finsupp.mapDomain_id
  funext z y
  refine propext ⟨?_, fun h => ⟨univ, isOpen_univ, mem_univ y, injOn_id _, z,
    (mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _, HomologousRel.refl _ _, ?_⟩⟩
  · rintro ⟨V, -, -, -, z', -, hz, h⟩
    rw [h1] at h
    exact hO.of_homologousRel h hz.symm
  · rwa [h1]

/-- **Fundamental chains of an open part.**  Let `X` be an open part of the oriented manifold `Y`,
`z` a fundamental chain of `L ⊆ Y` whose boundary is a chain `c` of `X`, and `N` an open set which
contains the rest of `Y`.  Then the part of `L` off `N` has a fundamental chain in `X` whose
boundary agrees with `c` up to a chain in `N`. -/
theorem exists_isOrientedFundamentalChain_diff {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {j : C(X, Y)} (hj : IsOpenEmbedding j) {n : ℕ}
    {O : singularChain Y (n + 1) → Y → Prop} (hO : IsOrientation O) {L N : Set Y} (hN : IsOpen N)
    (hjN : (range j)ᶜ ⊆ N) {z : singularChain Y (n + 1)} (hz : IsOrientedFundamentalChain O L z)
    {c : singularChain X n}
    (hzc : singularChainBoundary Y (n + 1) z = singularChainPush n j c) :
    ∃ z' : singularChain X (n + 1), ∃ e ∈ singularChainsIn X (j ⁻¹' N) n,
      IsOrientedFundamentalChain (pullbackOrientation j O) (j ⁻¹' (L \ N)) z' ∧
        singularChainBoundary X (n + 1) z' = c + e := by
  obtain ⟨w, -, a, ha, b, hb, hw⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    (n := n + 1) hj.isOpen_range hN (c := z)
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => or_iff_not_imp_left.2 fun h => hjN h)
    (Submodule.mem_sup_left (by
      rw [hzc]
      exact singularChainPush_mem_singularChainsIn_of_forall n j mem_range_self c))
  obtain ⟨z', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hj.isEmbedding ha
  obtain ⟨e, he⟩ : ∃ e : singularChain X n, singularChainBoundary X (n + 1) z' = c + e :=
    ⟨_, (add_sub_cancel c _).symm⟩
  have he' : e ∈ singularChainsIn X (j ⁻¹' N) n := by
    obtain ⟨d, hd⟩ : ∃ d : singularChain Y n, singularChainBoundary Y (n + 1) b = d := ⟨_, rfl⟩
    have hdN : d ∈ singularChainsIn Y N n := by
      rw [← hd]
      exact singularChainBoundary_mem_singularChainsIn (n := n + 1) hb
    have h := singularChainBoundary_singularChainBoundary n w
    rw [hw, map_sub, map_sub, sub_sub, sub_eq_zero, singularChainBoundary_singularChainPush, he, hd,
      map_add, add_assoc] at h
    have h' : singularChainPush n j e + d = 0 := left_eq_add.1 (hzc.symm.trans h)
    refine mem_singularChainsIn_preimage hj.injective ?_
    rw [add_eq_zero_iff_eq_neg.1 h']
    exact Submodule.neg_mem _ hdN
  refine ⟨z', e, he', ⟨?_, fun x hx => ⟨univ, isOpen_univ, mem_univ x, hj.injective.injOn, z',
    (mem_singularChainsIn_iff z').2 fun _ _ _ => mem_univ _, HomologousRel.refl _ _, ?_⟩⟩, he⟩
  · rw [he]
    have hc : c ∈ singularChainsIn X (j ⁻¹' Lᶜ) n :=
      mem_singularChainsIn_preimage hj.injective (hzc ▸ hz.1)
    have h1 : j ⁻¹' Lᶜ ⊆ (j ⁻¹' (L \ N))ᶜ := fun x hx h => hx h.1
    have h2 : j ⁻¹' N ⊆ (j ⁻¹' (L \ N))ᶜ := fun x hx h => h.2 hx
    exact Submodule.add_mem _ (singularChainsIn_mono h1 _ hc) (singularChainsIn_mono h2 _ he')
  · have hx' : N ⊆ {j x}ᶜ := fun y hy h => hx.2 (mem_of_eq_of_mem (mem_singleton_iff.1 h).symm hy)
    refine hO.of_homologousRel (hz.2 _ hx.1)
      ⟨-w, -b, Submodule.neg_mem _ (singularChainsIn_mono hx' _ hb), ?_⟩
    rw [map_neg, hw]
    abel

end AlgebraicTopology
