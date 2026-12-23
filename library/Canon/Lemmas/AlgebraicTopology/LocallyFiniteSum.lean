/-
Sums of locally finite families of singular chains.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains

/-!
# Sums of locally finite families of chains

A family of finite singular chains is locally finite if every compact set meets only finitely many
of its members.  Its sum is a locally finite chain, and proper homomorphisms of chains, such as the
boundary, may be applied to the members of the family.

## Main definitions

* `AlgebraicTopology.IsLocallyFiniteFamily`: locally finite families of chains.
* `AlgebraicTopology.locallyFiniteSum`: their sums.

## Main results

* `AlgebraicTopology.extendChainMap_locallyFiniteSum`: the image of a sum.
* `AlgebraicTopology.sub_locallyFiniteSum_partOver_mem`: a locally finite chain without its parts
  over given compact sets.
-/

open CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k l : ℕ} {ι : Type*}

/-- A family of finite chains is **locally finite** if every compact set meets only finitely many of
its members. -/
def IsLocallyFiniteFamily (c : ι → singularChain X k) : Prop :=
  ∀ K : Set X, IsCompact K → {i | ∃ s, c i s ≠ 0 ∧ SimplexMeets s K}.Finite

theorem IsLocallyFiniteFamily.finsum_eq {c : ι → singularChain X k} (hc : IsLocallyFiniteFamily c)
    {K : Set X} (hK : IsCompact K) {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌}
    (hs : SimplexMeets s K) : ∑ᶠ i, c i s = (∑ i ∈ (hc K hK).toFinset, c i) s := by
  rw [Finsupp.finsetSum_apply]
  exact finsum_eq_sum_of_support_subset _ fun i hi => by simpa using ⟨s, hi, hs⟩

/-- The **sum of a locally finite family** of finite chains. -/
def locallyFiniteSum {c : ι → singularChain X k} (hc : IsLocallyFiniteFamily c) :
    locallyFiniteChains X k :=
  ⟨fun s => ∑ᶠ i, c i s, fun K hK =>
    (∑ i ∈ (hc K hK).toFinset, c i).support.finite_toSet.subset fun _ ⟨hs, hm⟩ =>
      Finsupp.mem_support_iff.2 (hc.finsum_eq hK hm ▸ hs)⟩

theorem locallyFiniteSum_apply {c : ι → singularChain X k} (hc : IsLocallyFiniteFamily c)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) : (locallyFiniteSum hc).1 s = ∑ᶠ i, c i s :=
  rfl

/-- The sum of chains carried by a set is carried by it. -/
theorem locallyFiniteSum_mem {c : ι → singularChain X k} (hc : IsLocallyFiniteFamily c) {S : Set X}
    (h : ∀ i, c i ∈ singularChainsIn X S k) : locallyFiniteSum hc ∈ locallyFiniteChainsIn S k := by
  intro s hs
  obtain ⟨i, hi⟩ : ∃ i, c i s ≠ 0 := by
    by_contra! h'
    exact hs (finsum_eq_zero_of_forall_eq_zero h')
  exact (mem_singularChainsIn_iff _).1 (h i) s (Finsupp.mem_support_iff.2 hi)

/-- The sums of the members of two locally finite families are a locally finite family. -/
theorem IsLocallyFiniteFamily.add {c d : ι → singularChain X k} (hc : IsLocallyFiniteFamily c)
    (hd : IsLocallyFiniteFamily d) : IsLocallyFiniteFamily fun i => c i + d i := fun K hK => by
  refine ((hc K hK).union (hd K hK)).subset fun i ⟨s, hs, hm⟩ => ?_
  by_cases h : c i s = 0
  · exact .inr ⟨s, fun h' => hs (by rw [Finsupp.add_apply, h, h', add_zero]), hm⟩
  · exact .inl ⟨s, h, hm⟩

theorem locallyFiniteSum_add {c d : ι → singularChain X k} (hc : IsLocallyFiniteFamily c)
    (hd : IsLocallyFiniteFamily d) :
    locallyFiniteSum (hc.add hd) = locallyFiniteSum hc + locallyFiniteSum hd := by
  refine Subtype.ext (funext fun s => ?_)
  have hs := isCompact_range (SingularSimplex.toMap s).continuous
  exact finsum_add_distrib ((hc _ hs).subset fun i hi => ⟨s, hi, simplexMeets_range s⟩)
    ((hd _ hs).subset fun i hi => ⟨s, hi, simplexMeets_range s⟩)

/-- The images of the members of a locally finite family under a proper homomorphism are a locally
finite family. -/
theorem IsLocallyFiniteFamily.map {c : ι → singularChain X k} (hc : IsLocallyFiniteFamily c)
    {T : singularChain X k →ₗ[ℤ] singularChain Y l} (hT : IsProperChainMap T) :
    IsLocallyFiniteFamily fun i => T (c i) := fun K hK => by
  obtain ⟨K', hK', h⟩ := hT K hK
  refine (hc K' hK').subset fun i ⟨t, ht, hm⟩ => ?_
  rw [chainMap_apply_eq_finsum] at ht
  obtain ⟨s, hs⟩ : ∃ s, c i s * T (Finsupp.single s 1) t ≠ 0 := by
    by_contra! h'
    exact ht (finsum_eq_zero_of_forall_eq_zero h')
  exact ⟨s, left_ne_zero_of_mul hs, h s t (right_ne_zero_of_mul hs) hm⟩

/-- **The image of the sum of a locally finite family** under a proper homomorphism is the sum of
the images of its members. -/
theorem extendChainMap_locallyFiniteSum {c : ι → singularChain X k} (hc : IsLocallyFiniteFamily c)
    {T : singularChain X k →ₗ[ℤ] singularChain Y l} (hT : IsProperChainMap T) :
    extendChainMap hT (locallyFiniteSum hc) = locallyFiniteSum (hc.map hT) := by
  refine Subtype.ext (funext fun t => ?_)
  have ht := simplexMeets_range t
  have hKt := isCompact_range (SingularSimplex.toMap t).continuous
  obtain ⟨K', hK', h⟩ := hT _ hKt
  rw [extendChainMap_apply_eq hT h (fun s hs => (hc.finsum_eq hK' hs).symm) ht, map_sum,
    Finsupp.finsetSum_apply]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  have hi' : (T (c i)) t ≠ 0 := hi
  rw [chainMap_apply_eq_finsum] at hi'
  obtain ⟨s, hs⟩ : ∃ s, c i s * T (Finsupp.single s 1) t ≠ 0 := by
    by_contra! h'
    exact hi' (finsum_eq_zero_of_forall_eq_zero h')
  simpa using ⟨s, left_ne_zero_of_mul hs, h s t (right_ne_zero_of_mul hs) ht⟩

/-- The parts of a locally finite chain over compact sets `K i` are a locally finite family if no
simplex of the chain meets two of the sets. -/
theorem isLocallyFiniteFamily_partOver {c : locallyFiniteChains X k} {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i)) (h : ∀ s, c.1 s ≠ 0 → {i | SimplexMeets s (K i)}.Subsingleton) :
    IsLocallyFiniteFamily fun i => partOver c (hK i) := fun L hL => by
  refine ((c.2 L hL).biUnion fun s hs => (h s hs.1).finite).subset fun i ⟨s, hs, hm⟩ => ?_
  by_cases hi : SimplexMeets s (K i)
  · exact mem_biUnion ⟨partOver_apply c (hK i) hi ▸ hs, hm⟩ hi
  · exact (hs (if_neg hi)).elim

/-- A locally finite chain without its parts over the compact sets `K i` misses these sets. -/
theorem sub_locallyFiniteSum_partOver_mem {c : locallyFiniteChains X k} {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i)) (h : ∀ s, c.1 s ≠ 0 → {i | SimplexMeets s (K i)}.Subsingleton) :
    c - locallyFiniteSum (isLocallyFiniteFamily_partOver hK h) ∈
      locallyFiniteChainsIn (⋃ i, K i)ᶜ k := by
  intro s hs t ht
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  refine hs (sub_eq_zero.2 ?_)
  rw [locallyFiniteSum_apply, finsum_eq_single _ i fun j hj => ?_, partOver_apply c (hK i) ⟨t, hi⟩]
  by_cases hj' : SimplexMeets s (K j)
  · rw [partOver_apply c (hK j) hj']
    exact by_contra fun h0 => hj (h s h0 hj' ⟨t, hi⟩)
  · exact if_neg hj'

end AlgebraicTopology
