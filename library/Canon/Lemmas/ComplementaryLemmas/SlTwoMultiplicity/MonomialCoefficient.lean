import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Coefficients that tell monomial symmetric polynomials apart

For every partition with at most as many parts as there are variables there is a monomial that has
the coefficient `1` in its monomial symmetric polynomial and does not occur in the others.
-/

open MvPolynomial

namespace ComplementaryLemmas.SlTwoMultiplicity

/-- Positive numbers, not more than there are variables, are the exponents of a monomial. -/
theorem exists_exponents {σ : Type*} [DecidableEq σ] (P : Multiset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (s : Finset σ) (hs : P.card ≤ s.card) :
    ∃ e : σ →₀ ℕ, e.support ⊆ s ∧ e.support.val.map e = P := by
  induction P using Multiset.induction generalizing s with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons p P ih =>
    rw [Multiset.card_cons] at hs
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
    obtain ⟨e, he, hP'⟩ := ih (fun q hq => hP q (Multiset.mem_cons_of_mem hq)) (s.erase t)
      (by rw [Finset.card_erase_of_mem ht]; omega)
    have hte : t ∉ e.support := fun h => by simpa using he h
    have hp : p ≠ 0 := (hP p (Multiset.mem_cons_self p P)).ne'
    refine ⟨e.update t p, ?_, ?_⟩
    · rw [Finsupp.support_update_ne_zero _ _ hp]
      exact Finset.insert_subset ht (he.trans (Finset.erase_subset _ _))
    · rw [Finsupp.support_update_ne_zero _ _ hp, Finset.insert_val_of_notMem hte,
        Multiset.map_cons, ← hP']
      congr 1
      · simp
      · refine Multiset.map_congr rfl fun a ha => ?_
        have : a ≠ t := fun h => hte (h ▸ ha)
        simp [this]

/-- Partitions with the same parts are equal. -/
theorem partition_ext {ν μ : Σ d, Nat.Partition d} (h : ν.2.parts = μ.2.parts) : ν = μ := by
  obtain ⟨d, ν⟩ := ν
  obtain ⟨d', μ⟩ := μ
  obtain rfl : d = d' := by
    rw [← ν.parts_sum, ← μ.parts_sum]
    exact congrArg _ h
  exact congrArg _ (Nat.Partition.ext h)

/-- A monomial that occurs in the monomial symmetric polynomial of one partition only. -/
theorem exists_coeff_msymm (k : Type*) [CommRing k] {i : ℕ} (μ : Σ d, Nat.Partition d)
    (hμ : μ.2.parts.card ≤ i) : ∃ e : Fin i →₀ ℕ, ∀ ν : Σ d, Nat.Partition d,
      coeff e (msymm (Fin i) k ν.2) = if ν = μ then 1 else 0 := by
  obtain ⟨e, -, he⟩ := exists_exponents μ.2.parts (fun p hp => μ.2.parts_pos hp)
    (Finset.univ : Finset (Fin i)) (by simpa using hμ)
  have hc : e.toMultiset.card = μ.1 := by
    rw [Finsupp.card_toMultiset, ← μ.2.parts_sum, ← he]
    rfl
  have hp (a : Multiset (Fin i)) (ha : a = e.toMultiset) :
      a.dedup.map a.count = μ.2.parts := by
    rw [ha, ← he, ← Multiset.toFinset_val, Finsupp.toFinset_toMultiset]
    exact Multiset.map_congr rfl fun j _ => Finsupp.count_toMultiset e j
  refine ⟨e, fun ν => ?_⟩
  have h (a : Multiset (Fin i)) : coeff e (a.map (X (R := k))).prod =
      if a = e.toMultiset then 1 else 0 := by
    have : (a.map (X (R := k))).prod = monomial (Multiset.toFinsupp a) 1 := by
      rw [monomial_eq, C_1, one_mul, Finset.prod_multiset_map_count]
      rfl
    rw [this, coeff_monomial]
    exact if_congr Multiset.toFinsupp_eq_iff rfl rfl
  rw [msymm, coeff_sum]
  simp only [h]
  split_ifs with hν
  · subst hν
    rw [Finset.sum_eq_single ⟨⟨e.toMultiset, hc⟩, Nat.Partition.ext (hp _ rfl)⟩]
    · exact if_pos rfl
    · exact fun a _ ha => if_neg fun h => ha (Subtype.ext (Subtype.ext h))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun a _ => if_neg fun ha => hν (partition_ext
      ((congrArg Nat.Partition.parts a.2.symm).trans (hp _ ha)))

end ComplementaryLemmas.SlTwoMultiplicity
