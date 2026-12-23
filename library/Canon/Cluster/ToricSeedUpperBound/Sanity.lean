import Canon.Cluster.ToricSeedUpperBound
import Canon.Cluster.ToricSeedCluster
import Canon.Lemmas.Cluster.ToricSeedTorus

/-!
# Tests for the upper bound of a quantum seed

The upper bound of the quantum seed of a pair is the intersection of exactly the based quantum
tori of the pair and of its mutations in the directions of the exchangeable indices, and an
element lies in it exactly when it is a combination of the monomials of each of these pairs.
It does not depend on the pair that gives the seed.  It contains the monomials of the seed with
nonnegative exponents at the exchangeable indices, so the cluster, the coefficients and the
inverses of the coefficients, and it contains the cluster of every seed obtained by one
mutation: the new element of the mutation is there.  The inverse of an element of the cluster
is not in the upper bound, which is therefore strictly smaller than the based quantum torus of
the seed as soon as there is an exchangeable index, and equal to it when there is none.  For the
seed of rank two with one exchangeable index the memberships are checked on the monomials.
-/

namespace Cluster

namespace ToricSeedUpperBoundSanity

open Skein Matrix ToricSeed

section General

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The upper bound of the quantum seed of a pair is the intersection of the based quantum torus
of the pair with the based quantum tori of its mutated pairs, one for each exchangeable index:
`n + 1` tori when there are `n` exchangeable indices. -/
theorem upperBound_toSeed (S : Labelling ω ι) :
    upperBound S.toSeed = frameTorus S.M ⊓ ⨅ k : S.ex, frameTorus (S.mutate k).M :=
  rfl

/-- An element of the skew field lies in the upper bound exactly when it is a combination of the
monomials of the pair and of the monomials of every pair obtained by one mutation: a Laurent
polynomial in the elements of each of the `n + 1` clusters. -/
theorem mem_upperBound_iff (S : Labelling ω ι)
    (x : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :
    x ∈ upperBound S.toSeed ↔ x ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range S.M) ∧
      ∀ k : S.ex, x ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (S.mutate k).M) := by
  rw [upperBound_toSeed, Algebra.mem_inf, Algebra.mem_iInf]
  exact and_congr S.mem_adjoin_range_M_iff
    (forall_congr' fun k => (S.mutate k).mem_adjoin_range_M_iff)

/-- Pairs that differ by a relabelling of the indices have the same upper bound. -/
theorem upperBound_eq_of_isRelabelling {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') : upperBound S'.toSeed = upperBound S.toSeed :=
  congrArg upperBound (Labelling.toSeed_eq_iff.2 ⟨σ, h⟩).symm

/-- The monomials of a pair with nonnegative exponents at the exchangeable indices lie in the
upper bound of its seed. -/
theorem M_mem_upperBound (S : Labelling ω ι) (α : ι → ℤ) (hα : ∀ i ∈ S.ex, 0 ≤ α i) :
    S.M α ∈ upperBound S.toSeed :=
  Algebra.mem_inf.2 ⟨Algebra.subset_adjoin ⟨α, rfl⟩,
    Algebra.mem_iInf.2 fun k => S.M_mem_adjoin_mutate k α (hα k k.2)⟩

/-- The cluster of a quantum seed lies in its upper bound. -/
theorem cluster_subset_upperBound (s : ToricSeed ω ι) :
    cluster s ⊆
      (upperBound s : Set (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω)) := by
  induction s using Quot.ind with
  | mk S =>
    rintro x ⟨j, -, rfl⟩
    refine M_mem_upperBound S _ fun i _ => ?_
    by_cases h : i = j
    · rw [h, Pi.single_eq_same]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne h]

/-- The coefficients of a quantum seed and their inverses lie in its upper bound. -/
theorem coefficients_subset_upperBound (s : ToricSeed ω ι)
    {x : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω} (hx : x ∈ coefficients s) :
    x ∈ upperBound s ∧ x⁻¹ ∈ upperBound s := by
  induction s using Quot.ind with
  | mk S =>
    obtain ⟨⟨j, rfl⟩, hj⟩ := hx
    have hjex : j ∉ S.ex := fun h => hj ⟨j, h, rfl⟩
    constructor
    · refine M_mem_upperBound S _ fun i _ => ?_
      by_cases h : i = j
      · rw [h, Pi.single_eq_same]
        exact zero_le_one
      · rw [Pi.single_eq_of_ne h]
    · change (S.M (Pi.single j 1))⁻¹ ∈ _
      rw [← S.M_neg]
      refine M_mem_upperBound S _ fun i hi => ?_
      have h : i ≠ j := fun h => hjex (h ▸ hi)
      rw [Pi.neg_apply, Pi.single_eq_of_ne h, neg_zero]

/-- The new element of the mutation in the direction of an exchangeable index lies in the upper
bound of the seed. -/
theorem mutate_M_single_mem_upperBound (S : Labelling ω ι) (k : S.ex) :
    (S.mutate k).M (Pi.single (k : ι) 1) ∈ upperBound S.toSeed := by
  refine Algebra.mem_inf.2 ⟨?_, Algebra.mem_iInf.2 fun j => ?_⟩
  · rw [S.mutate_M_single]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  · by_cases hjk : j = k
    · rw [hjk]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hne : (j : ι) ≠ k := fun h => hjk (Subtype.ext h)
      rw [S.mutate_M_single]
      refine Subalgebra.add_mem _ (S.M_mem_adjoin_mutate j _ ?_) (S.M_mem_adjoin_mutate j _ ?_)
      · rw [Pi.single_eq_of_ne hne, sub_zero]
        exact le_max_left _ _
      · rw [Pi.single_eq_of_ne hne, sub_zero]
        exact le_max_left _ _

/-- The cluster of every seed obtained by one mutation lies in the upper bound of the seed. -/
theorem cluster_mutate_subset_upperBound (S : Labelling ω ι) (k : S.ex) :
    cluster (S.mutate k).toSeed ⊆
      (upperBound S.toSeed :
        Set (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω)) := by
  rintro x ⟨j, hj, rfl⟩
  by_cases hjk : j = k
  · rw [hjk]
    exact mutate_M_single_mem_upperBound S k
  · have h1 : (S.mutate k).var j = S.M (Pi.single j 1) :=
      S.mutate_M_of_apply_eq_zero k _ (Pi.single_eq_of_ne (Ne.symm hjk) 1)
    rw [h1]
    refine M_mem_upperBound S _ fun i _ => ?_
    by_cases h : i = j
    · rw [h, Pi.single_eq_same]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne h]

/-- The inverse of an element of the cluster is not in the upper bound: it is not a Laurent
polynomial in the elements of the seed mutated in the direction of its index. -/
theorem inv_M_single_not_mem_upperBound (S : Labelling ω ι) (k : S.ex) :
    (S.M (Pi.single (k : ι) 1))⁻¹ ∉ upperBound S.toSeed := fun h =>
  S.inv_M_single_not_mem_adjoin_mutate k (Algebra.mem_iInf.1 (Algebra.mem_inf.1 h).2 k)

/-- The upper bound lies in the based quantum torus of the seed, and with an exchangeable index
it is strictly smaller. -/
theorem upperBound_lt_frameTorus (S : Labelling ω ι) (k : S.ex) :
    upperBound S.toSeed < frameTorus S.M := by
  refine lt_of_le_of_ne inf_le_left fun h => inv_M_single_not_mem_upperBound S k ?_
  rw [h, ← S.M_neg]
  exact Algebra.subset_adjoin ⟨_, rfl⟩

/-- Without exchangeable indices the upper bound is the based quantum torus of the seed. -/
theorem upperBound_eq_frameTorus_of_ex_eq_empty (S : Labelling ω ι) (h : S.ex = ∅) :
    upperBound S.toSeed = frameTorus S.M := by
  have : IsEmpty S.ex := Finset.isEmpty_coe_sort.2 h
  rw [upperBound_toSeed, iInf_of_empty, inf_top_eq]

end General

/-! ### The seed of rank two -/

/-- For the seed of rank two with the exchangeable index `0` and the column `(0, 1)`: the upper
bound contains the element `X₀`, the coefficient `X₁` with its inverse, and the new element
`X₀' = M(e₁ - e₀) + M(-e₀)` of the mutation, and it does not contain the inverse of `X₀`. -/
theorem upperBound_rankTwo :
    TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 0 1) ∈
        upperBound (Labelling.rankTwo 1 one_pos).toSeed ∧
      TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 1 1) ∈
        upperBound (Labelling.rankTwo 1 one_pos).toSeed ∧
      TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 1 (-1)) ∈
        upperBound (Labelling.rankTwo 1 one_pos).toSeed ∧
      TorusModel.monomial qHalf !![0, -1; 1, 0] ![-1, 1] +
          TorusModel.monomial qHalf !![0, -1; 1, 0] ![-1, 0] ∈
        upperBound (Labelling.rankTwo 1 one_pos).toSeed ∧
      TorusModel.monomial qHalf !![0, -1; 1, 0] (Pi.single 0 (-1)) ∉
        upperBound (Labelling.rankTwo 1 one_pos).toSeed := by
  have hex : ∀ i ∈ (Labelling.rankTwo 1 one_pos).ex, i = 0 := fun i hi =>
    Finset.mem_singleton.1 hi
  refine ⟨M_mem_upperBound _ _ fun i hi => ?_, M_mem_upperBound _ _ fun i hi => ?_,
    M_mem_upperBound _ _ fun i hi => ?_, ?_, ?_⟩
  · rw [hex i hi, Pi.single_eq_same]
    exact zero_le_one
  · rw [hex i hi, Pi.single_eq_of_ne (by decide)]
  · rw [hex i hi, Pi.single_eq_of_ne (by decide)]
  · have h := mutate_M_single_mem_upperBound (Labelling.rankTwo 1 one_pos)
      ⟨0, Finset.mem_singleton_self 0⟩
    rw [Labelling.mutate_M_single] at h
    have e1 : (fun i : Fin 2 => max 0 ((Labelling.rankTwo 1 one_pos).B i
        ⟨0, Finset.mem_singleton_self 0⟩) - (Pi.single (0 : Fin 2) 1 : Fin 2 → ℤ) i) =
        ![-1, 1] := by
      funext i
      fin_cases i <;> rfl
    have e2 : (fun i : Fin 2 => max 0 (-(Labelling.rankTwo 1 one_pos).B i
        ⟨0, Finset.mem_singleton_self 0⟩) - (Pi.single (0 : Fin 2) 1 : Fin 2 → ℤ) i) =
        ![-1, 0] := by
      funext i
      fin_cases i <;> rfl
    rw [e1, e2] at h
    exact h
  · have h := inv_M_single_not_mem_upperBound (Labelling.rankTwo 1 one_pos)
      ⟨0, Finset.mem_singleton_self 0⟩
    rw [← Labelling.M_neg] at h
    have e : (-Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) = Pi.single 0 (-1) := by
      funext i
      fin_cases i <;> simp
    rw [e] at h
    exact h

end ToricSeedUpperBoundSanity

end Cluster
