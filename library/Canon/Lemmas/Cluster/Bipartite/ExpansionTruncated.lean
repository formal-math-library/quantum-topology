/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.TruncationValues

/-!
# A truncated series is a block expansion

Under the values of the variables of a truncated character the series with the numbers of a
reflected exponent is the expansion of the bipartite block, times a monomial in the frozen
variables: the change of variables is one reflection.

## Main statements

* `Cluster.sum_rootValue_eq_blockExpansion`.
-/

noncomputable section

namespace Cluster

open Finset SkewSymmetrizableSeed

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {I₀ : Finset (Fin n)}

/-- The indeterminates of the two halves form a positive family. -/
theorem isPositiveFamily_indeterminates : IsPositiveFamily (indeterminates (n := n)) :=
  isPositiveFamily_X

/-- The product `u k` of the bipartite quiver: the neighbours over the frozen copy. -/
theorem bipartiteVar_hernandezLeclercMatrix (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (k : mutableLabels n) :
    bipartiteVar (bipartiteSign I₀) (indeterminates (n := n), (-hernandezLeclercMatrix A I₀)) k =
      (∏ j ∈ neighbourVertices A (mutableVertex k), indeterminates (Fin.castAdd n j)) /
        indeterminates (Fin.natAdd n (mutableVertex k)) := by
  rw [bipartiteVar, Fin.prod_univ_add, neighbourVertices, prod_filter, div_eq_mul_inv]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    simp only [bipartiteSign, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
      Fin.addCases_left]
    by_cases h : A j (mutableVertex k) < 0
    · have := hA _ _ h
      by_cases hj : j ∈ I₀
      · simp [h, hj, this.1 hj]
      · have hk : mutableVertex k ∈ I₀ := by_contra fun hk => hj (this.2 hk)
        simp [h, hj, hk]
    · simp [h]
  · rw [prod_eq_single (mutableVertex k)]
    · simp only [bipartiteSign, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
        Fin.addCases_right, if_true]
      split_ifs <;> simp
    · intro j _ hj
      simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_right, hj,
        if_false, neg_zero, mul_zero, zpow_zero]
    · simp

/-- **The truncated series is the block expansion.** -/
theorem sum_rootValue_eq_blockExpansion {g : (mutableLabels n → ℤ) → (mutableLabels n → ℕ) → ℕ}
    (hsym : ∀ i j, A i j = A j i) (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hg : IsReflectionRule (bipartiteAdjacency A) (bipartiteSign I₀) g) (a b : Fin n → ℕ)
    (γ : mutableLabels n → ℤ)
    (hγ : ∀ k, γ k = if mutableVertex k ∈ I₀
      then (a (mutableVertex k) : ℤ) - b (mutableVertex k)
      else (b (mutableVertex k) : ℤ) - a (mutableVertex k)) :
    (∏ k, lowerValue A I₀ k ^ a k * upperValue A I₀ k ^ b k) *
        ∑ β ∈ expansionBox univ (signedReflect (bipartiteAdjacency A) (bipartiteSign I₀) γ),
          (g (signedReflect (bipartiteAdjacency A) (bipartiteSign I₀) γ)
            (complementAt (bipartiteSign I₀) γ β) : DoubledField n) *
            ∏ k, rootValue A I₀ (mutableVertex k) ^ β k =
      (∏ k, indeterminates (Fin.natAdd n k) ^ (if k ∈ I₀ then a k else b k)) *
        blockExpansion g univ γ (bipartiteSign I₀)
          (indeterminates (n := n), (-hernandezLeclercMatrix A I₀)) := by
  set ε := bipartiteSign (n := n) I₀ with hε
  set T : Finset (mutableLabels n) := univ.filter fun k => ε k = 1 with hT
  set U : Finset (mutableLabels n) := univ.filter fun k => ε k ≠ 1 with hU
  have hTU : Disjoint T U := disjoint_filter_filter_not _ _ fun k => ε k = 1
  have hunion : T ∪ U = univ := filter_union_filter_not_eq (fun k => ε k = 1) univ
  have hTmem : ∀ k : mutableLabels n, k ∈ T ↔ mutableVertex k ∉ I₀ := fun k => by
    simp only [hT, mem_filter, mem_univ, true_and, hε, bipartiteSign]
    split_ifs with h <;> simp [h]
  have hUmem : ∀ k : mutableLabels n, k ∈ U ↔ mutableVertex k ∈ I₀ := fun k => by
    simp only [hU, mem_filter, mem_univ, true_and, hε, bipartiteSign]
    split_ifs with h <;> simp [h]
  set u := bipartiteVar ε (indeterminates (n := n), (-hernandezLeclercMatrix A I₀)) with hu
  have hx : ∀ l, indeterminates (n := n) l ≠ 0 := indeterminates_ne_zero
  have h1u : ∀ k, 1 + u k ≠ 0 := fun k =>
    isPositiveFamily_indeterminates.one_add_prod_zpow_ne_zero _
  have huk := fun k => bipartiteVar_hernandezLeclercMatrix (A := A) hA k
  -- the new variable of a neighbour
  have hnew : ∀ k : mutableLabels n, neighbourVariable A (mutableVertex k) =
      indeterminates (Fin.natAdd n (mutableVertex k)) * (1 + u k) /
        indeterminates (Fin.castAdd n (mutableVertex k)) := fun k => by
    rw [neighbourVariable, hu, huk, mul_add, mul_one, mul_div_cancel₀ _ (hx _)]
  -- the root values
  have hvT : ∀ k ∈ T, rootValue A I₀ (mutableVertex k) = u k := fun k hk => by
    rw [hu, huk, rootValue]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have h := hA _ _ (mem_filter.1 hj).2
    have hjI : j ∈ I₀ := h.2 ((hTmem k).1 hk)
    rw [if_neg ((hTmem k).1 hk), upperValue, if_pos hjI]
  have hvU : ∀ k ∈ U, rootValue A I₀ (mutableVertex k) =
      u k / ∏ j ∈ T, (1 + u j) ^ bipartiteAdjacency A k j := fun k hk => by
    have hk' := (hUmem k).1 hk
    have hprod : ∏ j ∈ T, (1 + u j) ^ bipartiteAdjacency A k j =
        ∏ j ∈ neighbourVertices A (mutableVertex k), (1 + u (mutableEquiv n j)) := by
      have hfilter : neighbourVertices A (mutableVertex k) =
          (T.filter fun j => A (mutableVertex k) (mutableVertex j) < 0).image mutableVertex := by
        ext i
        simp only [neighbourVertices, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro h
          refine ⟨mutableEquiv n i, ⟨(hTmem _).2 ?_, ?_⟩, mutableVertex_mutableEquiv i⟩
          · rw [mutableVertex_mutableEquiv]
            exact fun hi => (hA _ _ h).1 hi hk'
          · rw [mutableVertex_mutableEquiv, hsym]
            exact h
        · rintro ⟨j, ⟨-, hj⟩, rfl⟩
          rwa [hsym]
      rw [hfilter, prod_image (g := mutableVertex) fun i _ j _ h =>
        (mutableEquiv n).symm.injective h, prod_filter (s := T)]
      refine prod_congr rfl fun j _ => ?_
      simp only [bipartiteAdjacency, show mutableEquiv n (mutableVertex j) = j from
        (mutableEquiv n).apply_symm_apply j]
      split_ifs <;> simp
    rw [hprod, rootValue, hu, huk, ← hu, div_right_comm, ← prod_div_distrib]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hjI : j ∉ I₀ := fun hi => (hA _ _ (mem_filter.1 hj).2).1 hi hk'
    have hnj := hnew (mutableEquiv n j)
    rw [mutableVertex_mutableEquiv] at hnj
    rw [if_pos hk', lowerValue, if_neg hjI, hnj]
    have := hx (Fin.natAdd n j)
    have := h1u (mutableEquiv n j)
    field_simp
  -- the monomial in front
  have hpre : ∏ k, lowerValue A I₀ k ^ a k * upperValue A I₀ k ^ b k =
      (∏ k, indeterminates (Fin.natAdd n k) ^ (if k ∈ I₀ then a k else b k)) *
        ((∏ k : mutableLabels n, indeterminates (k : Fin (n + n)) ^ (-γ k)) *
          ∏ j ∈ T, (1 + u j) ^ γ j) := by
    rw [hT, prod_filter, ← prod_mul_distrib,
      ← (mutableEquiv n).prod_comp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hn := hnew (mutableEquiv n i)
    rw [mutableVertex_mutableEquiv] at hn
    simp only [hε, bipartiteSign, mutableVertex_mutableEquiv, hγ, coe_mutableEquiv, lowerValue,
      upperValue]
    have hF := hx (Fin.natAdd n i)
    have hX := hx (Fin.castAdd n i)
    by_cases hi : i ∈ I₀
    · simp only [hi, if_true, show ((-1 : ℤ) = 1) = False by simp, if_false, mul_one, neg_sub,
        zpow_sub₀ hX, zpow_natCast, div_pow]
      field_simp
    · have hU0 := h1u (mutableEquiv n i)
      simp only [hi, if_false, if_true, hn, neg_sub, zpow_sub₀ hX, zpow_sub₀ hU0, zpow_natCast,
        div_pow, mul_pow]
      field_simp
  rw [hpre, blockExpansion, mul_assoc, mul_assoc]
  refine congrArg _ (congrArg _ ?_)
  have hboxU : expansionBox U (signedReflect (bipartiteAdjacency A) ε γ) = expansionBox U γ := by
    ext μ
    simp only [mem_expansionBox]
    refine forall_congr' fun k => ?_
    by_cases hk : k ∈ U
    · simp [hk, signedReflect, (mem_filter.1 hk).2]
    · simp [hk]
  rw [← hunion, sum_expansionBox_union hTU, sum_expansionBox_union hTU, hboxU, mul_sum]
  refine sum_congr rfl fun μ hμ => ?_
  have hμT : ∀ k ∈ T, μ k = 0 := fun k hk => by
    simpa [disjoint_left.1 hTU hk] using mem_expansionBox.1 hμ k
  have hsplit : ∀ (w : mutableLabels n → DoubledField n) (γ₀ : mutableLabels n → ℤ)
      (c : (mutableLabels n → ℕ) → DoubledField n),
      ∑ ν ∈ expansionBox T γ₀, c ν * ∏ k ∈ T ∪ U, w k ^ (μ + ν) k =
        (∏ k ∈ U, w k ^ μ k) * ∑ ν ∈ expansionBox T γ₀, c ν * ∏ j ∈ T, w j ^ ν j := by
    intro w γ₀ c
    rw [mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    rw [prod_union hTU, prod_congr rfl fun k hk => by rw [Pi.add_apply, hμT k hk, zero_add],
      show ∏ k ∈ U, w k ^ (μ + ν) k = ∏ k ∈ U, w k ^ μ k from prod_congr rfl fun k hk => by
        rw [Pi.add_apply, show ν k = 0 by
          simpa [disjoint_right.1 hTU hk] using mem_expansionBox.1 hν k, add_zero]]
    ring
  rw [hsplit (fun k => rootValue A I₀ (mutableVertex k)) _ fun ν =>
      (g (signedReflect (bipartiteAdjacency A) ε γ) (complementAt ε γ (μ + ν)) : DoubledField n),
    hsplit u γ fun ν => (g γ (μ + ν) : DoubledField n)]
  have h := congrArg (MvPolynomial.aeval u) (hg γ μ hμ)
  simp only [map_mul, map_sum, map_prod, map_pow, map_add, map_one, map_natCast,
    MvPolynomial.aeval_X] at h
  rw [show ∏ k ∈ U, rootValue A I₀ (mutableVertex k) ^ μ k =
      ∏ k ∈ U, u k ^ μ k / (∏ j ∈ T, (1 + u j) ^ bipartiteAdjacency A k j) ^ μ k from
      prod_congr rfl fun k hk => by rw [hvU k hk, div_pow], prod_div_distrib,
    show ∀ c : (mutableLabels n → ℕ) → DoubledField n, ∀ s : Finset (mutableLabels n → ℕ),
      ∑ ν ∈ s, c ν * ∏ j ∈ T, rootValue A I₀ (mutableVertex j) ^ ν j =
        ∑ ν ∈ s, c ν * ∏ j ∈ T, u j ^ ν j from fun c s => sum_congr rfl fun ν _ =>
          congrArg _ (prod_congr rfl fun j hj => by rw [hvT j hj])]
  have hden : ∏ k ∈ U, (∏ j ∈ T, (1 + u j) ^ bipartiteAdjacency A k j) ^ μ k =
      ∏ j ∈ T, (1 + u j) ^ ∑ k, bipartiteAdjacency A k j * μ k := by
    simp only [← prod_pow, ← pow_mul, ← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => prod_subset (subset_univ U) fun k _ hk => ?_
    rw [hμT k (by rw [hTmem]; exact fun h => hk ((hUmem k).2 h)), mul_zero, pow_zero]
  have hpos : ∀ c : mutableLabels n → ℕ, ∏ j ∈ T, (1 + u j) ^ c j ≠ 0 := fun c =>
    prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h1u j)
  have hsplitγ : ∏ j ∈ T, (1 + u j) ^ γ j =
      (∏ j ∈ T, (1 + u j) ^ (γ j).toNat) / ∏ j ∈ T, (1 + u j) ^ (-γ j).toNat := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (h1u j), Int.toNat_sub_toNat_neg]
  simp only [pow_add, prod_mul_distrib] at h
  rw [hden, hsplitγ]
  have h2 := hpos fun j => (-γ j).toNat
  have h3 := hpos fun j => ∑ k, bipartiteAdjacency A k j * μ k
  field_simp
  linear_combination -(∏ k ∈ U, u k ^ μ k) * h

end Cluster
