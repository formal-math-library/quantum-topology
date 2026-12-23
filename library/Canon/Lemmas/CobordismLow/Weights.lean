import Mathlib.Topology.PartitionOfUnity

/-!
# Weights

Weights with a given sum subordinate to an open cover, and the absorption of a combination of
short vectors: a vector which a combination of shorter vectors with weights of sum at most one
cancels is zero.

## Main results

* `CobordismLow.exists_weights`: subordinate weights with a given sum.
* `CobordismLow.eq_zero_of_add_sum_smul_eq_zero`: absorption.
-/

open Set Function

namespace CobordismLow

/-- Nonnegative weights, supported in given open sets, with a given sum, when the sets cover the
support of this sum. -/
theorem exists_weights {P ι : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {O : ι → Set P} (hO : ∀ i, IsOpen (O i)) (φ : C(P, ℝ)) (hφ : ∀ p, 0 ≤ φ p)
    (hcover : tsupport φ ⊆ ⋃ i, O i) :
    ∃ (t : Finset ι) (a : t → P → ℝ), (∀ k, Continuous (a k)) ∧ (∀ k p, 0 ≤ a k p) ∧
      (∀ p, ∑ k, a k p = φ p) ∧ ∀ (k : t) p, a k p ≠ 0 → p ∈ O k := by
  have hc : IsCompact (tsupport φ) := (isClosed_tsupport _).isCompact
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover O hO hcover
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) hc.isClosed
    (fun k => O k) (fun k => hO k) fun p hp => by
      obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hpk⟩
  refine ⟨t, fun k p => φ p * ρ k p, fun k => by fun_prop,
    fun k p => mul_nonneg (hφ p) (ρ.nonneg k p), fun p => ?_,
    fun k p h => hρ k (subset_tsupport _ (right_ne_zero_of_mul h))⟩
  rw [← Finset.mul_sum]
  by_cases hp : φ p = 0
  · simp [hp]
  · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (subset_tsupport _ hp), mul_one]

/-- A vector is zero when it is cancelled by a combination, with nonnegative weights of sum at
most one, of vectors each of which is zero or shorter than it. -/
theorem eq_zero_of_add_sum_smul_eq_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ι → ℝ} {v : ι → E} {x : E} (ha : ∀ k, 0 ≤ a k) (ha1 : ∑ k, a k ≤ 1)
    (hv : ∀ k, a k ≠ 0 → v k = 0 ∨ ‖v k‖ < ‖x‖) (h : x + ∑ k, a k • v k = 0) : x = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, a k • v k ≠ 0 := by
    by_contra! hall
    exact hne (by simpa [hall] using h)
  obtain ⟨hak, hvk⟩ := smul_ne_zero_iff.1 hk
  have h1 : ‖x‖ < ‖x‖ := calc
    ‖x‖ = ‖∑ k, a k • v k‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    _ ≤ ∑ k, a k * ‖v k‖ := (norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_of_nonneg (ha k)]))
    _ < ∑ k, a k * ‖x‖ := Finset.sum_lt_sum (fun k _ => by
        rcases eq_or_ne (a k) 0 with h0 | h0
        · simp [h0]
        refine mul_le_mul_of_nonneg_left ?_ (ha k)
        rcases hv k h0 with h1 | h1
        · simp [h1]
        · exact h1.le)
      ⟨k, Finset.mem_univ k,
        mul_lt_mul_of_pos_left ((hv k hak).resolve_left hvk) ((ha k).lt_of_ne' hak)⟩
    _ ≤ ‖x‖ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha1
  exact lt_irrefl _ h1

end CobordismLow
