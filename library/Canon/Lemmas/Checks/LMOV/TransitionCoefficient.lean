/-
The coefficients between the free energy and the BPS functions, by characters of permutations.
-/
import Canon.Lemmas.Checks.SymmetricCharacter
import Canon.Lemmas.LMOV.Families
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The functions `M_(AB)` as scalar products of characters

Liu and Peng define `M_(AB)(q)` by a sum over the conjugacy classes of a symmetric group, with the
characters of the irreducible representations that belong to `A` and `B`, and with a factor for each
cycle.  The library takes the sum over multiplicities of cycle lengths and has the characters and
the numbers `z_μ` by formulas.  Here it is shown to be the average, over all permutations, of the
product of the traces on the two Specht modules with the factors of the cycles.

## Main results

* `Checks.TransitionCoefficient.card_centralizer`: `z_μ` is the order of a centraliser.
* `Checks.TransitionCoefficient.transitionCoefficient_eq_average`: `M_(AB)` as an average.
-/

open Equiv Finset Homfly SymmetricFunction

namespace Checks.TransitionCoefficient

variable {n : ℕ}

/-- The numbers of cycles of a permutation: the value at `m` is the number of those of length
`m + 1`, fixed points being cycles of length one. -/
noncomputable def cycleCounts (σ : Perm (Fin n)) : ℕ →₀ ℕ :=
  (Multiset.toFinsupp σ.partition.parts).comapDomain (· + 1) (add_left_injective 1).injOn

/-- The number of cycles of length `m + 1`. -/
theorem cycleCounts_apply (σ : Perm (Fin n)) (m : ℕ) :
    cycleCounts σ m = σ.partition.parts.count (m + 1) :=
  rfl

/-- Permutations with the same numbers of cycles are conjugate. -/
theorem isConj_iff {σ τ : Perm (Fin n)} : IsConj σ τ ↔ cycleCounts σ = cycleCounts τ := by
  rw [Perm.partition_eq_of_isConj, Nat.Partition.ext_iff, Multiset.ext, Finsupp.ext_iff]
  refine ⟨fun h m => h (m + 1), fun h k => ?_⟩
  rcases k with _ | k
  · rw [Multiset.count_eq_zero_of_notMem fun h0 => (σ.partition.parts_pos h0).false,
      Multiset.count_eq_zero_of_notMem fun h0 => (τ.partition.parts_pos h0).false]
  · exact h k

/-- **The order of a centraliser.** The number `z_μ` of the cycle type of a permutation is the
number of the permutations that commute with it. -/
theorem card_centralizer (σ : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {σ}) = cycleTypeCentralizer (cycleCounts σ) := by
  have h1 : 1 ∉ σ.cycleType.toFinset := fun h =>
    absurd (Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.1 h)) (by decide)
  have hc : ∀ k, k ≠ 1 → σ.partition.parts.count k = σ.cycleType.count k := fun k hk => by
    rw [Perm.parts_partition, Multiset.count_add, Multiset.count_replicate, if_neg hk.symm,
      add_zero]
  have hp : cycleTypeCentralizer (cycleCounts σ) = ∏ k ∈ σ.partition.parts.toFinset,
      (k ^ σ.partition.parts.count k * (σ.partition.parts.count k).factorial) := by
    rw [SymmetricCharacter.toFinset_parts (μ := cycleCounts σ) fun _ => rfl, prod_map]
    rfl
  rw [hp, prod_subset (s₂ := insert 1 σ.cycleType.toFinset) (fun k hk => ?_) fun k _ hk => ?_,
    prod_insert h1, Perm.nat_card_centralizer, Perm.sum_cycleType]
  · have h1' : σ.partition.parts.count 1 = Fintype.card (Fin n) - σ.support.card := by
      rw [Perm.parts_partition, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem fun h => h1 (Multiset.mem_toFinset.2 h), zero_add]
    rw [h1', one_pow, one_mul, prod_multiset_count, mul_assoc, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun k hk => ?_)
    rw [hc k fun h => h1 (h ▸ hk)]
  · rw [mem_insert, Multiset.mem_toFinset, or_iff_not_imp_left]
    intro h
    rw [← Multiset.count_pos, ← hc k h, Multiset.count_pos]
    exact Multiset.mem_toFinset.1 hk
  · rw [Multiset.count_eq_zero_of_notMem fun h => hk (Multiset.mem_toFinset.2 h)]
    simp

/-- Each partition of `n` belongs to a permutation. -/
theorem exists_cycleCounts_eq {μ : ℕ →₀ ℕ} (hμ : Finsupp.weight partWeight μ = n) :
    ∃ σ : Perm (Fin n), cycleCounts σ = μ := by
  set p := Finsupp.toMultiset (μ.mapDomain (· + 1))
  have hp : ∀ m, p.count (m + 1) = μ m := fun m => by
    rw [Finsupp.count_toMultiset, Finsupp.mapDomain_apply (add_left_injective 1)]
  have h0 : ∀ k ∈ p, 0 < k := fun k hk => by
    rw [Finsupp.mem_toMultiset] at hk
    obtain ⟨m, -, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hk)
    exact m.succ_pos
  have hs : p.sum = n := by
    rw [← hμ, Finsupp.weight_apply, show p = _ from Finsupp.toMultiset_apply _,
      Finsupp.sum_mapDomain_index (h := fun k e => e • ({k} : Multiset ℕ))
        (fun _ => zero_nsmul _) fun _ _ _ => add_nsmul _ _ _, Finsupp.sum, Multiset.sum_sum]
    exact sum_congr rfl fun m _ => by rw [Multiset.sum_nsmul, Multiset.sum_singleton]; rfl
  have hf : (p.filter (2 ≤ ·)).sum + p.count 1 = n := by
    rw [← hs, ← Multiset.filter_add_not (2 ≤ ·) p, Multiset.sum_add, Multiset.filter_add_not]
    congr 1
    rw [show p.filter (fun k => ¬ 2 ≤ k) = p.filter (1 = ·) from Multiset.filter_congr fun k hk =>
      ⟨fun h => by have := h0 k hk; omega, fun h => by omega⟩, Multiset.filter_eq]
    simp
  obtain ⟨σ, hσ⟩ := (Perm.exists_with_cycleType_iff (Fin n) (m := p.filter (2 ≤ ·))).2
    ⟨by rw [Fintype.card_fin]; omega, fun a ha => (Multiset.mem_filter.1 ha).2⟩
  refine ⟨σ, Finsupp.ext fun m => ?_⟩
  rw [cycleCounts_apply, Perm.parts_partition, ← Perm.sum_cycleType, hσ, Fintype.card_fin,
    Multiset.count_add, Multiset.count_replicate, ← hp]
  rcases m with _ | m
  · rw [Multiset.count_eq_zero_of_notMem fun h => absurd (Multiset.mem_filter.1 h).2 (by decide)]
    simp only [zero_add, if_true]
    omega
  · rw [if_neg (by omega), add_zero, Multiset.count_filter_of_pos (by omega)]

/-- The number of permutations with given numbers of cycles, times `z_μ`, is `n!`. -/
theorem card_filter_mul {μ : ℕ →₀ ℕ} (hμ : Finsupp.weight partWeight μ = n) :
    #{σ : Perm (Fin n) | cycleCounts σ = μ} * cycleTypeCentralizer μ = n.factorial := by
  classical
  obtain ⟨τ, rfl⟩ := exists_cycleCounts_eq hμ
  have h := Perm.card_isConj_mul_eq τ
  rw [← Perm.nat_card_centralizer, card_centralizer, Fintype.card_fin] at h
  rw [← h]
  refine congrArg (· * _) ?_
  simp only [Set.coe_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype, isConj_iff, eq_comm]

/-- **The functions `M_(AB)` are averages over permutations.** For diagrams with the same number of
cells `M_(AB)` is the average, over the permutations `σ` of the cells, of the product of the traces
of `σ` on the Specht modules of `A` and of `B` and of a factor `q ^ (-j/2) - q ^ (j/2)` for each
cycle of `σ` of length `j`, with the library's `q` for `q ^ (1/2)`. -/
theorem transitionCoefficient_eq_average {A B : YoungDiagram} (h : A.cells.card = B.cells.card) :
    LMOV.transitionCoefficient A B = (A.cells.card.factorial : AQField)⁻¹ *
      ∑ σ : Perm (Fin A.cells.card), algebraMap ℚ AQField
        ((A.spechtSubrep ℚ).toRepresentation.character σ *
          (B.spechtSubrep ℚ).toRepresentation.character ((finCongr h).permCongr σ)) *
        (σ.partition.parts.map fun j =>
          ((AQField.q ^ j)⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ j).prod := by
  classical
  have hB : ∀ {m : ℕ} (h : A.cells.card = m) (σ : Perm (Fin A.cells.card)),
      ((finCongr h).permCongr σ).partition.parts = σ.partition.parts := by
    rintro _ rfl σ
    rfl
  set G : (ℕ →₀ ℕ) → AQField := fun μ =>
    algebraMap ℚ AQField (symmetricCharacter A μ * symmetricCharacter B μ) *
      μ.prod fun m e => (((AQField.q ^ (m + 1))⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ (m + 1)) ^ e
  have himage : univ.image (cycleCounts (n := A.cells.card)) = LMOV.typesOfSize A.cells.card := by
    ext μ
    rw [LMOV.mem_typesOfSize, mem_image]
    refine ⟨?_, fun hμ => ?_⟩
    · rintro ⟨σ, -, rfl⟩
      exact (SymmetricCharacter.weight_eq_card fun _ => rfl).trans (Fintype.card_fin _)
    · obtain ⟨σ, hσ⟩ := exists_cycleCounts_eq hμ
      exact ⟨σ, mem_univ σ, hσ⟩
  have hn : (A.cells.card.factorial : AQField) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [sum_congr rfl (g := fun σ => G (cycleCounts σ)) fun σ _ => ?_, Finset.sum_comp G, himage,
    mul_sum, LMOV.transitionCoefficient, sum_subset (s₂ := LMOV.typesOfSize A.cells.card)
      (fun μ hμ => LMOV.mem_typesOfSize.2
        (weight_eq_card_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 hμ)))]
  · refine sum_congr rfl fun μ hμ => ?_
    have hz : (A.cells.card.factorial : AQField)⁻¹ *
        #{σ : Perm (Fin A.cells.card) | cycleCounts σ = μ} =
          (cycleTypeCentralizer μ : AQField)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul₀ hn, eq_mul_inv_iff_mul_eq₀
        (Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'), ← Nat.cast_mul,
        card_filter_mul (LMOV.mem_typesOfSize.1 hμ)]
    rw [nsmul_eq_mul, ← mul_assoc, hz, map_div₀, map_natCast, div_eq_inv_mul, mul_assoc]
  · intro μ _ hμ
    rw [symmetricCharacter, MvPolynomial.notMem_support_iff.1 hμ]
    simp
  · rw [← SymmetricCharacter.symmetricCharacter_eq_character A σ (μ := cycleCounts σ) fun _ => rfl,
      ← SymmetricCharacter.symmetricCharacter_eq_character B _ (μ := cycleCounts σ) fun m => by
        rw [hB h, cycleCounts_apply],
      ← SymmetricCharacter.cycleWeight_eq_prod_parts,
      SymmetricCharacter.cycleWeight_eq_prod (μ := cycleCounts σ) fun _ => rfl]

end Checks.TransitionCoefficient
