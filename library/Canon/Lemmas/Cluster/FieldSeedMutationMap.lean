/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.FreeGeneratingSet
import Canon.Lemmas.Cluster.LogCanonicalSeeds

/-!
# Seed mutation as Berenstein and Zelevinsky define it

Their seeds are pairs of a free generating set and a matrix, up to relabelling, and the mutation
of a seed is fixed by the exchange relation and by a formula for the entries of the matrix.  On
the labelled pairs that give the seeds the map `mutationAt` is this mutation, and it goes down to
the seeds.

## Main statements

* `Cluster.SkewSymmetrizableSeed.eq_mutationAt_iff`: the value of the map is the one pair that
  satisfies the exchange relation and the formula for the entries.
* `Cluster.SkewSymmetrizableSeed.isLabelling_mutationAt_and_isRelabelling`: it gives a seed, the
  same one for all labellings of a seed.
-/

namespace Cluster.SkewSymmetrizableSeed

variable {F : Type*} [Field F] [Algebra ℚ F] {m n : ℕ} {ex : Finset (Fin m)} {x : Fin m → F}
  {B : Matrix (Fin m) ex ℤ}

/-- When the family `x` and the matrix `B` give a seed, the value of `mutationAt k` on them is the
one pair `(x', B')` in which `x'` agrees with `x` at the labels other than `k`, the product of
`x k` and `x' k` is the sum of the two monomials with the positive and with the negative entries
of the column `k` as exponents, and the entries of `B'` are those of the matrix mutation. -/
theorem eq_mutationAt_iff (h : IsLabelling n x ex B) (k : ex) (x' : Fin m → F)
    (B' : Matrix (Fin m) ex ℤ) :
    (x', B') = mutationAt k x B ↔
      (∀ i : Fin m, i ≠ k → x' i = x i) ∧
        x k * x' k = ∏ i with 0 < B i k, x i ^ B i k + ∏ i with B i k < 0, x i ^ (-B i k) ∧
        ∀ i j, B' i j = if i = k ∨ j = k then -B i j
          else B i j + (|B i k| * B k j + B i k * |B k j|) / 2 := by
  have hpow (c : Fin m → ℤ) : ∏ i with 0 < c i, x i ^ c i = ∏ i, x i ^ (c i).toNat := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hc
    · rw [← zpow_natCast, Int.toNat_of_nonneg hc.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 hc), pow_zero]
  have hneg := hpow fun i => -B i k
  simp only [Left.neg_pos_iff] at hneg
  rw [hpow, hneg, mul_comm, ← eq_div_iff (h.1.1.ne_zero k), Prod.ext_iff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => ?_, ?_, fun i j => congrFun₂ h2 i j⟩,
    fun ⟨h1, h2, h3⟩ => ⟨funext fun i => ?_, Matrix.ext h3⟩⟩
  · exact (congrFun h1 i).trans (Function.update_of_ne hi _ _)
  · exact (congrFun h1 k).trans (Function.update_self _ _ _)
  · obtain rfl | hi := eq_or_ne i k
    · exact h2.trans (Function.update_self (k : Fin m) _ x).symm
    · exact (h1 i hi).trans (Function.update_of_ne hi _ _).symm

/-- The matrix of a seed has a skew-symmetrizable principal part. -/
private theorem isLabelling_iff :
    IsLabelling n x ex B ↔ IsTranscendenceBasis ℚ x ∧
      IntermediateField.adjoin ℚ (Set.range x) = ⊤ ∧ ex.card = n ∧
        (principalPart B).IsSkewSymmetrizable := by
  refine and_congr_right' (and_congr_right' (and_congr_right' (exists_congr fun d =>
    and_congr_right' ⟨fun h i j => ?_, fun h => Matrix.ext fun i j => ?_⟩)))
  · simpa [principalPart] using congrFun₂ h j i
  · simpa [principalPart] using h j i

/-- When a family and a matrix give a seed, so do their values under `mutationAt k`; and when the
labels are permuted, the values at the permuted label are the values at `k` with the labels
permuted, so that the mutated seed does not depend on the labels. -/
theorem isLabelling_mutationAt_and_isRelabelling (h : IsLabelling n x ex B) (k : ex) :
    IsLabelling n (mutationAt k x B).1 ex (mutationAt k x B).2 ∧
      ∀ (σ : Equiv.Perm (Fin m)) (y : Fin m → F) (ey : Finset (Fin m))
        (By : Matrix (Fin m) ey ℤ) (l : ey), IsRelabelling σ x ex B y ey By → (l : Fin m) = σ k →
        IsRelabelling σ (mutationAt k x B).1 ex (mutationAt k x B).2
          (mutationAt l y By).1 ey (mutationAt l y By).2 := by
  constructor
  · rw [isLabelling_iff] at h ⊢
    obtain ⟨hx, htop, hn, hB⟩ := h
    have hne : ∀ i : Fin m, i ≠ k → (mutationAt k x B).1 i = x i := fun i hi =>
      Function.update_of_ne hi _ _
    have hk : (mutationAt k x B).1 k =
        (∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k :=
      Function.update_self (k : Fin m) _ x
    have hP := hx.1.prod_pow_add_prod_pow_ne_zero (fun i => (B i k).toNat)
      fun i => (-B i k).toNat
    have hkk : B k k = 0 := by
      obtain ⟨d, hd, hB⟩ := hB
      have := hB k k
      have := hd k
      simp only [principalPart, Matrix.submatrix_apply, id] at *
      nlinarith
    have hgen : IntermediateField.adjoin ℚ (Set.range (mutationAt k x B).1) = ⊤ := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      have hmem (i : Fin m) : (mutationAt k x B).1 i ∈
          IntermediateField.adjoin ℚ (Set.range (mutationAt k x B).1) :=
        IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
      have hprod (c : Fin m → ℕ) (hc : c k = 0) : ∏ i, x i ^ c i ∈
          IntermediateField.adjoin ℚ (Set.range (mutationAt k x B).1) := by
        refine prod_mem fun i _ => ?_
        obtain rfl | hi := eq_or_ne i k
        · simp [hc]
        · exact pow_mem (hne i hi ▸ hmem i) _
      rintro _ ⟨i, rfl⟩
      obtain rfl | hi := eq_or_ne i k
      · rw [← div_div_cancel₀ (b := x k) hP, ← hk]
        exact div_mem (add_mem (hprod _ (by simp [hkk])) (hprod _ (by simp [hkk]))) (hmem k)
      · exact hne i hi ▸ hmem i
    refine ⟨hx.of_adjoin_eq_top_of_finite hgen, hgen, hn, ?_⟩
    exact (principalPart_mutationAt B k).symm ▸ isSkewSymmetrizable_matrixMutation hB k
  · rintro σ y ey By l ⟨hy, hey, hBy⟩ hl
    refine ⟨fun i => ?_, hey, fun i j j' hj => ?_⟩
    · simp only [mutationAt, hl]
      obtain rfl | hi := eq_or_ne i k
      · rw [Function.update_self, Function.update_self, hy, ← Equiv.prod_comp σ,
          ← Equiv.prod_comp σ fun i => y i ^ (-By i l).toNat]
        simp only [hy, hBy _ k l hl]
      · rw [Function.update_of_ne hi, Function.update_of_ne (σ.injective.ne hi), hy]
    · have hl' : j' = l ↔ j = k := by
        rw [Subtype.ext_iff, Subtype.ext_iff, hj, hl, σ.injective.eq_iff]
      simp only [mutationAt, matrixMutation, Matrix.of_apply, hl, hl', σ.injective.eq_iff,
        hBy i j j' hj, hBy i k l hl, hBy k j j' hj]

end Cluster.SkewSymmetrizableSeed
