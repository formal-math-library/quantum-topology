import Canon.Cluster.FieldSeedCluster
import Canon.Cluster.FieldSeedMutation.Sanity
import Mathlib.Tactic

/-!
# Tests for the cluster of a seed in a field of rational functions

The cluster and the coefficients of a seed read on any family, set of labels and matrix that give
the seed; together they are the elements of the seed and they have no element in common, so the
cluster has as many elements as there are exchangeable labels; the seed of type `A₂` with principal coefficients;
seeds with one label; a mutation keeps the coefficients and exchanges one element of the cluster,
and mutation equivalent seeds have the same coefficients.
-/

namespace Cluster.SkewSymmetrizableSeed

section Seeds

variable {F : Type*} [Field F] [Algebra ℚ F] {m n : ℕ} {ex : Finset (Fin m)}

/-! ### Reading the two sets on a family -/

/-- The cluster of the seed given by a family `x`, a set `ex` of labels and a matrix consists of
the elements `x j` with `j` in `ex`. -/
theorem mem_cluster_mk {x : Fin m → F} {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B)
    (a : F) : a ∈ (mk x ex B h).cluster ↔ ∃ j ∈ ex, x j = a :=
  Iff.rfl

/-- The coefficients of the seed given by a family `x`, a set `ex` of labels and a matrix are the
elements `x i` with `i` outside `ex`. -/
theorem mem_coefficients_mk {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (a : F) :
    a ∈ (mk x ex B h).coefficients ↔ ∃ i, i ∉ ex ∧ x i = a :=
  Iff.rfl

/-- The cluster and the coefficients of a seed make up the whole family of the seed. -/
theorem cluster_union_coefficients {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) :
    (mk x ex B h).cluster ∪ (mk x ex B h).coefficients = Set.range x := by
  ext a
  simp only [Set.mem_union, mem_cluster_mk, mem_coefficients_mk, Set.mem_range]
  constructor
  · rintro (⟨j, -, rfl⟩ | ⟨i, -, rfl⟩) <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ ex
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- No element of a seed lies both in its cluster and among its coefficients. -/
theorem disjoint_cluster_coefficients (S : SkewSymmetrizableSeed F m n) :
    Disjoint S.cluster S.coefficients := by
  obtain ⟨x, ex, B, h, rfl⟩ := S.exists_mk
  rw [Set.disjoint_left]
  rintro a ⟨j, hj, rfl⟩ ⟨i, hi, e⟩
  exact hi (h.injective e ▸ hj)

/-- The coefficients are what is left of the family of a seed when its cluster is taken away. -/
theorem coefficients_eq_range_diff_cluster {x : Fin m → F} {B : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) :
    (mk x ex B h).coefficients = Set.range x \ (mk x ex B h).cluster := by
  rw [← cluster_union_coefficients h, Set.union_sdiff_left,
    (disjoint_cluster_coefficients _).symm.sdiff_eq_left]

/-- The cluster of a seed with `n` exchangeable labels has `n` elements. -/
theorem ncard_cluster (S : SkewSymmetrizableSeed F m n) : S.cluster.ncard = n := by
  obtain ⟨x, ex, B, h, rfl⟩ := S.exists_mk
  show (x '' (ex : Set (Fin m))).ncard = n
  rw [Set.ncard_image_of_injective _ h.injective, Set.ncard_coe_finset, h.2.2.1]

/-- A seed with `m` labels, `n` of them exchangeable, has `m - n` coefficients. -/
theorem ncard_coefficients (S : SkewSymmetrizableSeed F m n) : S.coefficients.ncard = m - n := by
  obtain ⟨x, ex, B, h, rfl⟩ := S.exists_mk
  show (x '' (ex : Set (Fin m))ᶜ).ncard = m - n
  rw [Set.ncard_image_of_injective _ h.injective, ← Finset.coe_compl, Set.ncard_coe_finset,
    Finset.card_compl, h.2.2.1, Fintype.card_fin]

/-- The two sets do not depend on the labels: relabelled triples have the same cluster and the
same coefficients, read on either family. -/
theorem IsRelabelling.cluster_coefficients_eq {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (h : IsLabelling n x ex B) (r : IsRelabelling σ x ex B x' ex' B') :
    (∀ a, a ∈ (mk x ex B h).cluster ↔ ∃ j ∈ ex', x' j = a) ∧
      ∀ a, a ∈ (mk x ex B h).coefficients ↔ ∃ i, i ∉ ex' ∧ x' i = a := by
  have e : mk x ex B h = mk x' ex' B' (h.of_isRelabelling r) :=
    (mk_eq_mk_iff h (h.of_isRelabelling r)).2 ⟨σ, r⟩
  rw [e]
  exact ⟨fun a => Iff.rfl, fun a => Iff.rfl⟩

/-! ### Mutation -/

/-- A mutation in the direction `k` keeps the coefficients and exchanges the element at `k` of
the cluster for the new one. -/
theorem IsMutationAt.cluster_coefficients {k : ex} {x x' : Fin m → F}
    {B B' : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B) (h' : IsLabelling n x' ex B')
    (hm : IsMutationAt k x B x' B') :
    (mk x' ex B' h').coefficients = (mk x ex B h).coefficients ∧
      (mk x' ex B' h').cluster = insert (x' k) ((mk x ex B h).cluster \ {x k}) := by
  refine ⟨hm.image_notMem.symm, ?_⟩
  ext a
  simp only [mem_cluster_mk, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjk : j = k
    · exact Or.inl (by rw [hjk])
    · refine Or.inr ⟨⟨j, hj, (hm.1 j hjk).symm⟩, fun e => hjk ?_⟩
      rw [hm.1 j hjk] at e
      exact h.injective e
  · rintro (rfl | ⟨⟨j, hj, rfl⟩, hne⟩)
    · exact ⟨k, k.2, rfl⟩
    · exact ⟨j, hj, hm.1 j fun e => hne (by rw [e])⟩

/-- A mutation of a seed does not change its coefficients. -/
theorem IsMutation.coefficients_eq {S S' : SkewSymmetrizableSeed F m n} (h : IsMutation S S') :
    S'.coefficients = S.coefficients := by
  obtain ⟨x, x', ex, B, B', hx, hx', k, hm, rfl, rfl⟩ := h
  exact (hm.cluster_coefficients hx hx').1

/-- Mutation equivalent seeds have the same coefficients. -/
theorem MutationEquivalent.coefficients_eq {S S' : SkewSymmetrizableSeed F m n}
    (h : MutationEquivalent S S') : S'.coefficients = S.coefficients := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [hbc.coefficients_eq, ih]

/-- A mutation changes the cluster: the new element at `k` is not in the cluster of the seed
that is mutated. -/
theorem IsMutationAt.notMem_cluster {k : ex} {x x' : Fin m → F} {B B' : Matrix (Fin m) ex ℤ}
    (h : IsLabelling n x ex B) (h' : IsLabelling n x' ex B') (hm : IsMutationAt k x B x' B') :
    x' k ∉ (mk x ex B h).cluster := by
  rintro ⟨j, hj, e⟩
  by_cases hjk : j = k
  · -- `x k * x k` would be a sum of two monomials in which `x k` does not occur
    have hkk : B k k = 0 := h.apply_self_eq_zero k
    have h2 := hm.2.1
    rw [← e, hjk] at h2
    have hpoly : ∀ c : Fin m → ℕ, ∏ i, x i ^ c i =
        MvPolynomial.aeval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (1 : ℚ)) := by
      intro c
      rw [MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ fun i => pow_zero _]
      rfl
    have hsq : x k * x k =
        MvPolynomial.aeval x (MvPolynomial.monomial (Finsupp.single (k : Fin m) 2) (1 : ℚ)) := by
      rw [MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_single_index (h := fun i c => x i ^ c) (pow_zero _), sq]
    rw [hsq, hpoly, hpoly, ← map_add] at h2
    have h3 := h.1.1 h2
    have h4 := congrArg (MvPolynomial.coeff (Finsupp.single (k : Fin m) 2)) h3
    rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_add,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h4
    have ne1 : Finsupp.equivFunOnFinite.symm (fun i => (B i k).toNat) ≠
        Finsupp.single (k : Fin m) 2 := fun e0 => by
      have := DFunLike.congr_fun e0 (k : Fin m)
      simp [hkk] at this
    have ne2 : Finsupp.equivFunOnFinite.symm (fun i => (-B i k).toNat) ≠
        Finsupp.single (k : Fin m) 2 := fun e0 => by
      have := DFunLike.congr_fun e0 (k : Fin m)
      simp [hkk] at this
    rw [if_neg ne1, if_neg ne2] at h4
    norm_num at h4
  · have e2 : x' j = x j := hm.1 j hjk
    exact hjk (h'.injective (e2.trans e))

end Seeds

/-! ### The seed of type `A₂` with principal coefficients -/

section A2

-- the structure of a `ℚ`-algebra with which the example `a2Seed` is stated
attribute [local instance 2000] OreLocalization.instAlgebra

/-- Example: the cluster of the seed of type `A₂` with principal coefficients consists of the
first two indeterminates. -/
theorem cluster_a2Seed : a2Seed.cluster = {indeterminates 4 0, indeterminates 4 1} := by
  ext a
  rw [a2Seed, mem_cluster_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases j <;> simp at hj ⊢
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨1, by simp, rfl⟩

/-- Example: the coefficients of the seed of type `A₂` with principal coefficients are the last
two indeterminates. -/
theorem coefficients_a2Seed :
    a2Seed.coefficients = {indeterminates 4 2, indeterminates 4 3} := by
  ext a
  rw [a2Seed, mem_coefficients_mk]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i <;> simp at hi ⊢
  · rintro (rfl | rfl)
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

/-- The third indeterminate is an element of the seed of type `A₂` with principal coefficients
that is not in its cluster. -/
theorem indeterminates_two_notMem_cluster_a2Seed : indeterminates 4 2 ∉ a2Seed.cluster := by
  intro h
  have h2 : indeterminates 4 2 ∈ a2Seed.coefficients := by
    rw [coefficients_a2Seed]
    exact Set.mem_insert _ _
  exact Set.disjoint_left.1 (disjoint_cluster_coefficients a2Seed) h h2

end A2

/-! ### Seeds with one label -/

section RankOne

variable {F : Type*} [Field F] [Algebra ℚ F] {n : ℕ}

/-- A seed with one label, which is exchangeable, has its one element for cluster and no
coefficients. -/
theorem cluster_coefficients_of_one {x : Fin 1 → F} {B : Matrix (Fin 1) Finset.univ ℤ}
    (h : IsLabelling n x Finset.univ B) :
    (mk x Finset.univ B h).cluster = {x 0} ∧ (mk x Finset.univ B h).coefficients = ∅ := by
  constructor
  · ext a
    rw [mem_cluster_mk]
    constructor
    · rintro ⟨j, -, rfl⟩
      rw [Subsingleton.elim j 0]
      exact rfl
    · rintro rfl
      exact ⟨0, Finset.mem_univ _, rfl⟩
  · ext a
    rw [mem_coefficients_mk]
    simp

/-- A seed with one label, which is not exchangeable, has no cluster and its one element for
coefficients. -/
theorem cluster_coefficients_of_one_frozen {x : Fin 1 → F} {B : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ}
    (h : IsLabelling n x ∅ B) :
    (mk x ∅ B h).cluster = ∅ ∧ (mk x ∅ B h).coefficients = {x 0} := by
  constructor
  · ext a
    rw [mem_cluster_mk]
    simp
  · ext a
    rw [mem_coefficients_mk]
    constructor
    · rintro ⟨i, -, rfl⟩
      rw [Subsingleton.elim i 0]
      exact rfl
    · rintro rfl
      exact ⟨0, by simp, rfl⟩

end RankOne

end Cluster.SkewSymmetrizableSeed
