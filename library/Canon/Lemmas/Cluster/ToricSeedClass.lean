import Canon.Cluster.ToricSeedCluster
import Canon.Lemmas.Cluster.ToricSeedTorus
import Canon.Lemmas.Cluster.MonomialSpan
import Canon.Lemmas.Cluster.Reordering

/-!
# Chains of mutations of the quantum seeds of Berenstein and Zelevinsky

Everything here is a helper; no notion of the library is defined in this file.

A mutation of a pair of a toric frame and an exchange matrix keeps the elements of the pair at
the other indices, so it keeps the coefficients of its quantum seed, and the mutations of two
pairs that give the same quantum seed give the same quantum seeds.  Hence the quantum seeds
reached from the seed of a pair by a chain of mutations have the coefficients of that seed, and
when the pair has a single exchangeable index they are the seed and its mutation.  The results
on chains are stated for any relation between quantum seeds whose related seeds differ by one
mutation of a pair.  The last part compares the new element of a mutation with the monomials of
the pair whose exponent at one index is nonnegative.

## Main definitions and results

* `Cluster.ToricSeed.Labelling.frozen`: the quantum seed of skew-symmetric type, with all the
  indices frozen, that has the toric frame of a pair.
* `Cluster.ToricSeed.coefficients_eq_of_reflTransGen`: a chain of mutations keeps the
  coefficients.
* `Cluster.ToricSeed.eq_or_eq_of_reflTransGen_toSeed`: the seeds reached from a seed with one
  exchangeable index.
* `Cluster.ToricSeed.Labelling.var_mutate_not_mem_adjoin_nonnegAt`: the new element of a
  mutation is not a polynomial in the monomials with a nonnegative exponent at its index.
-/

namespace Cluster

namespace ToricSeed

open Skein Matrix

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The integer vectors with a nonnegative entry at the index `k`. -/
def nonnegAt (k : ι) : AddSubmonoid (ι → ℤ) where
  carrier := {α | 0 ≤ α k}
  zero_mem' := le_refl (0 : ℤ)
  add_mem' := fun {a b} (ha : 0 ≤ a k) (hb : 0 ≤ b k) => (add_nonneg ha hb : 0 ≤ a k + b k)

omit [Fintype ι] in
/-- A basis vector has nonnegative entries. -/
theorem single_mem_nonnegAt (j k : ι) : (Pi.single j 1 : ι → ℤ) ∈ nonnegAt k := by
  change (0 : ℤ) ≤ (Pi.single j 1 : ι → ℤ) k
  by_cases h : k = j
  · rw [h, Pi.single_eq_same]
    exact zero_le_one
  · rw [Pi.single_eq_of_ne h]

omit [Fintype ι] in
/-- The opposite of a basis vector has a nonnegative entry at every other index. -/
theorem neg_single_mem_nonnegAt {j k : ι} (h : k ≠ j) :
    (-Pi.single j 1 : ι → ℤ) ∈ nonnegAt k := by
  change (0 : ℤ) ≤ (-Pi.single j 1 : ι → ℤ) k
  rw [Pi.neg_apply, Pi.single_eq_of_ne h, neg_zero]

namespace Labelling

variable (S : Labelling ω ι)

/-- The quantum seed of skew-symmetric type without exchangeable index made from a pair of a
toric frame and an exchange matrix: all the indices are frozen, the compatibility matrix is the
matrix of the form of the toric frame. -/
noncomputable def frozen :
    QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω)
      (∅ : Finset ι) where
  B := Matrix.of fun _ j => absurd j.2 (Finset.notMem_empty _)
  Λ := S.frameMatrix
  M := S.M
  principal_skew := fun i _ => absurd i.2 (Finset.notMem_empty _)
  Λ_skew := S.frameMatrix_skew
  compatible := ⟨fun _ => 1, fun _ => one_pos,
    Matrix.ext fun _ j => absurd j.2 (Finset.notMem_empty _)⟩
  M_mul := S.M_mul
  M_linearIndependent := S.isToricFrame.linearIndependent
  M_fractions := S.isToricFrame.exists_fraction

/-- The elements `X_i` of a pair at distinct indices are distinct. -/
theorem var_injective : Function.Injective S.var := by
  intro i j h
  by_contra hij
  have h1 := congrFun (S.isToricFrame.linearIndependent.injective h) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

/-- The coefficients of the quantum seed of a pair are its elements `X_i` at the indices that
are not exchangeable. -/
theorem coefficients_toSeed : coefficients S.toSeed = S.var '' {i | i ∉ S.ex} := by
  change Set.range S.var \ S.var '' ↑S.ex = _
  rw [← Set.image_univ, ← Set.image_sdiff S.var_injective]
  congr 1
  ext i
  simp

/-- A mutation in the direction of the exchangeable index `k` keeps the elements `X_j` with
`j ≠ k`. -/
theorem var_mutate_of_ne (k : S.ex) (j : ι) (hj : j ≠ k) : (S.mutate k).var j = S.var j :=
  S.mutate_M_of_apply_eq_zero k _ (Pi.single_eq_of_ne (Ne.symm hj) 1)

/-- A mutation keeps the coefficients. -/
theorem coefficients_mutate (k : S.ex) :
    coefficients (S.mutate k).toSeed = coefficients S.toSeed := by
  rw [coefficients_toSeed, coefficients_toSeed]
  refine Set.image_congr fun j hj => S.var_mutate_of_ne k j fun hjk => hj ?_
  rw [hjk]
  exact k.2

/-- The mutations of two pairs that give the same quantum seed give the same quantum seeds. -/
theorem exists_mutate_toSeed_eq {T S : Labelling ω ι} (h : T.toSeed = S.toSeed) (j : T.ex) :
    ∃ k : S.ex, (T.mutate j).toSeed = (S.mutate k).toSeed := by
  obtain ⟨σ, hσ⟩ := toSeed_eq_iff.1 h
  exact ⟨⟨σ j, (hσ.2.1 j).2 j.2⟩, toSeed_eq_iff.2 ⟨σ, hσ.mutate j _ rfl⟩⟩

/-- A pair that consists of the toric frame and of the exchange matrix of the mutation of a pair
in the direction `k`, with the same exchangeable indices, is the mutated pair. -/
theorem eq_mutate_of_val_eq {S S' : Labelling ω ι} {k : S.ex}
    (h : S'.val = ((S.mutation k).1, ⟨S.ex, (S.mutation k).2⟩)) : S' = S.mutate k :=
  Subtype.ext h

/-- A value of the toric frame of a pair is a polynomial in its values at the vectors of a
submonoid exactly when its vector is in the submonoid. -/
theorem M_mem_adjoin_image_M_iff (T : AddSubmonoid (ι → ℤ)) (α : ι → ℤ) :
    S.M α ∈ Algebra.adjoin (LaurentPolynomial ℤ) (S.M '' (T : Set (ι → ℤ))) ↔ α ∈ T :=
  S.frozen.M_mem_adjoin_image_M_iff T α

/-- The inverse of the element of a pair at the index `j` is not a polynomial in the values of
the toric frame at the vectors with a nonnegative entry at `j`. -/
theorem inv_var_not_mem_adjoin_nonnegAt (j : ι) :
    (S.var j)⁻¹ ∉ Algebra.adjoin (LaurentPolynomial ℤ) (S.M '' (nonnegAt j : Set (ι → ℤ))) := by
  intro h
  change (S.M (Pi.single j 1))⁻¹ ∈ _ at h
  rw [← S.M_neg, S.M_mem_adjoin_image_M_iff] at h
  have h' : (0 : ℤ) ≤ (-Pi.single j 1 : ι → ℤ) j := h
  rw [Pi.neg_apply, Pi.single_eq_same] at h'
  exact absurd h' (by decide)

/-- The new element of the mutation in the direction `k` is a polynomial in the values of the
toric frame of the pair at the vectors with a nonnegative entry at any index other than `k`. -/
theorem var_mutate_mem_adjoin_nonnegAt (k : S.ex) {j : ι} (hj : j ≠ k) :
    (S.mutate k).var k ∈
      Algebra.adjoin (LaurentPolynomial ℤ) (S.M '' (nonnegAt j : Set (ι → ℤ))) := by
  change (S.mutate k).M (Pi.single (k : ι) 1) ∈ _
  rw [S.mutate_M_single]
  refine Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨_, ?_, rfl⟩)
    (Algebra.subset_adjoin ⟨_, ?_, rfl⟩)
  · change (0 : ℤ) ≤ max 0 (S.B j k) - (Pi.single (k : ι) 1 : ι → ℤ) j
    rw [Pi.single_eq_of_ne hj, sub_zero]
    exact le_max_left _ _
  · change (0 : ℤ) ≤ max 0 (-S.B j k) - (Pi.single (k : ι) 1 : ι → ℤ) j
    rw [Pi.single_eq_of_ne hj, sub_zero]
    exact le_max_left _ _

/-- The new element of the mutation in the direction `k` is not a polynomial in the values of
the toric frame of the pair at the vectors with a nonnegative entry at `k`: it is the sum of two
such values at vectors with the entry `-1` at `k`. -/
theorem var_mutate_not_mem_adjoin_nonnegAt (k : S.ex) :
    (S.mutate k).var k ∉
      Algebra.adjoin (LaurentPolynomial ℤ) (S.M '' (nonnegAt (k : ι) : Set (ι → ℤ))) := by
  intro hmem
  have h₁ : (S.mutate k).var k ∈ S.frozen.Mspan (nonnegAt (k : ι) : Set (ι → ℤ)) := by
    have h := (Subalgebra.mem_toSubmodule _).2 hmem
    have e := S.frozen.toSubmodule_adjoin_image_M (nonnegAt (k : ι))
    change Subalgebra.toSubmodule (Algebra.adjoin (LaurentPolynomial ℤ)
      (S.M '' (nonnegAt (k : ι) : Set (ι → ℤ)))) = _ at e
    rw [e] at h
    exact h
  have h₂ : (S.mutate k).var k ∈ S.frozen.Mspan {α : ι → ℤ | α k < 0} := by
    change (S.mutate k).M (Pi.single (k : ι) 1) ∈ _
    rw [S.mutate_M_single]
    refine Submodule.add_mem _ (S.frozen.M_mem_Mspan ?_) (S.frozen.M_mem_Mspan ?_)
    · change max 0 (S.B k k) - (Pi.single (k : ι) 1 : ι → ℤ) k < 0
      rw [S.B_self, Pi.single_eq_same]
      decide
    · change max 0 (-S.B k k) - (Pi.single (k : ι) 1 : ι → ℤ) k < 0
      rw [S.B_self, Pi.single_eq_same]
      decide
  have hdisj : Disjoint (nonnegAt (k : ι) : Set (ι → ℤ)) {α : ι → ℤ | α k < 0} :=
    Set.disjoint_left.2 fun α (hT : 0 ≤ α k) (hD : α k < 0) => absurd hT (not_le.2 hD)
  have h₀ : (S.mutate k).M (Pi.single (k : ι) 1) = 0 := S.frozen.Mspan_disjoint hdisj h₁ h₂
  have hne := (S.mutate k).isToricFrame.linearIndependent.ne_zero (Pi.single (k : ι) 1)
  exact hne h₀

end Labelling

/-! ### Chains of mutations -/

section Chains

variable {r : ToricSeed ω ι → ToricSeed ω ι → Prop}

/-- A chain of mutations keeps the coefficients. -/
theorem coefficients_eq_of_reflTransGen
    (hr : ∀ s s', r s s' →
      ∃ (S : Labelling ω ι) (k : S.ex), S.toSeed = s ∧ (S.mutate k).toSeed = s')
    {s s' : ToricSeed ω ι} (h : Relation.ReflTransGen r s s') :
    coefficients s' = coefficients s := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨S, k, rfl, rfl⟩ := hr _ _ h
    exact (S.coefficients_mutate k).trans ih

/-- The quantum seeds reached by a chain of mutations from the quantum seed of a pair with a
single exchangeable index `k` are that seed and its mutation in the direction `k`. -/
theorem eq_or_eq_of_reflTransGen_toSeed
    (hr : ∀ s s', r s s' →
      ∃ (S : Labelling ω ι) (k : S.ex), S.toSeed = s ∧ (S.mutate k).toSeed = s')
    (S : Labelling ω ι) (k : S.ex) (hk : ∀ j : S.ex, j = k) {s' : ToricSeed ω ι}
    (h : Relation.ReflTransGen r S.toSeed s') :
    s' = S.toSeed ∨ s' = (S.mutate k).toSeed := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    obtain ⟨T, j, hT, rfl⟩ := hr _ _ h
    rcases ih with hs | hs
    · obtain ⟨j', hj'⟩ := Labelling.exists_mutate_toSeed_eq (hT.trans hs) j
      rw [hj', hk j']
      exact Or.inr rfl
    · obtain ⟨j', hj'⟩ := Labelling.exists_mutate_toSeed_eq (hT.trans hs) j
      have hj : j' = k := hk j'
      rw [hj', hj, S.mutate_mutate]
      exact Or.inl rfl

/-- No chain of mutations leaves the quantum seed of a pair without exchangeable index. -/
theorem eq_of_reflTransGen_toSeed_of_isEmpty
    (hr : ∀ s s', r s s' →
      ∃ (S : Labelling ω ι) (k : S.ex), S.toSeed = s ∧ (S.mutate k).toSeed = s')
    (S : Labelling ω ι) (hS : IsEmpty S.ex) {s' : ToricSeed ω ι}
    (h : Relation.ReflTransGen r S.toSeed s') : s' = S.toSeed := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨T, j, hT, rfl⟩ := hr _ _ h
    obtain ⟨j', -⟩ := Labelling.exists_mutate_toSeed_eq (hT.trans ih) j
    exact hS.elim j'

end Chains

end ToricSeed

end Cluster
