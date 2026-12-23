import Canon.Cluster.TorusMutation
import Canon.Cluster.Seed.Sanity
import Canon.Cluster.SeedTorusMutation
import Canon.Cluster.XMutation
import Canon.Lemmas.Cluster.EnsembleMutation
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.NNRat.Defs

/-!
# Tests for the cluster mutations of the seed tori

The pair `Cluster.Seed.torusMutation s k` of the cluster `X`-mutation and the cluster
`A`-mutation of a seed is checked on the following.

* The formulas of the source: `X_k' = X_k⁻¹`, the three cases of the sign of `ε_jk` for the
  other `X`-coordinates, `A_j' = A_j` for `j ≠ k`, the exchange relation, and its degenerate
  case with the right-hand side `2`.
* Values: type `A₁`; type `A₂` in both directions; type `B₂`, whose cluster function is not
  skew-symmetric, in both directions, which tells the row of the direction from its column; the
  chain `0 → 1 → 2` with the frozen index `2`, where the seed `X`-torus has two coordinates, the
  seed `A`-torus has three, and the frozen coordinate enters the exchange relation.
* Positivity: points with positive rational coordinates go to such points, and the maps have
  values over the semifield of the nonnegative rationals.
* Birationality: the mutations of the mutated seed in the same direction undo the mutations.
* The map `p`: the monomial maps `X_j = ∏_i A_i ^ ε_ji` of the seed and of the mutated seed take
  the `A`-mutation to the `X`-mutation.
* Links: the `X`-mutation is `Cluster.xMutationValue` for the cluster function of the seed, and the
  pair is a pair of maps `Cluster.CoordinateSeed.IsSeedTorusMap` of the seed in coordinate form.
* What the maps are not: the two directions differ, the `X`-mutation is not a homomorphism of
  tori, and neither map is the identity.
-/

namespace Cluster.TorusMutationSanity

section Formulas

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Semifield K]

/-- The `X`-mutation inverts the coordinate of the direction: `μ_k^* X_k' = X_k⁻¹`. -/
theorem torusMutation_fst_self (s : Seed I) (k : s.J) (x : s.J → K) :
    (s.torusMutation k).1 x k = (x k)⁻¹ :=
  if_pos rfl

/-- The `X`-mutation for `ε_jk > 0`: `μ_k^* X_j' = X_j * (1 + X_k⁻¹) ^ (-ε_jk)`. -/
theorem torusMutation_fst_of_pos (s : Seed I) {k j : s.J} (hjk : j ≠ k) (h : 0 < s.ε j k)
    (x : s.J → K) : (s.torusMutation k).1 x j = x j * (1 + (x k)⁻¹) ^ (-s.ε j k) := by
  simp only [Seed.torusMutation, if_neg hjk, Int.sign_eq_one_of_pos h, zpow_neg_one]

/-- The `X`-mutation for `ε_jk < 0`: `μ_k^* X_j' = X_j * (1 + X_k) ^ (-ε_jk)`. -/
theorem torusMutation_fst_of_neg (s : Seed I) {k j : s.J} (hjk : j ≠ k) (h : s.ε j k < 0)
    (x : s.J → K) : (s.torusMutation k).1 x j = x j * (1 + x k) ^ (-s.ε j k) := by
  simp only [Seed.torusMutation, if_neg hjk, Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]

/-- The `X`-mutation for `ε_jk = 0`: the coordinate `X_j` is kept. -/
theorem torusMutation_fst_of_eq_zero (s : Seed I) {k j : s.J} (hjk : j ≠ k) (h : s.ε j k = 0)
    (x : s.J → K) : (s.torusMutation k).1 x j = x j := by
  simp only [Seed.torusMutation, if_neg hjk, h, neg_zero, zpow_zero, mul_one]

/-- The `A`-mutation keeps the coordinates other than that of the direction:
`μ_k^* A_j' = A_j` for `j ≠ k`, the frozen coordinates among them. -/
theorem torusMutation_snd_of_ne (s : Seed I) (k : s.J) {j : I} (hjk : j ≠ k) (a : I → K) :
    (s.torusMutation k).2 a j = a j :=
  Function.update_of_ne hjk _ _

omit [DecidableEq I] in
/-- A product over the indices with a positive exponent is the product over all indices of the
powers with the positive parts of the exponents. -/
theorem prod_filter_pos_zpow (v : I → ℤ) (a : I → K) :
    ∏ j with 0 < v j, a j ^ v j = ∏ j, a j ^ (v j).toNat := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : 0 < v j
  · rw [if_pos h, ← zpow_natCast, Int.toNat_of_nonneg h.le]
  · rw [if_neg h, Int.toNat_of_nonpos (not_lt.1 h), pow_zero]

omit [DecidableEq I] in
/-- A product over the indices with a negative exponent is the product over all indices of the
powers with the negative parts of the exponents. -/
theorem prod_filter_neg_zpow (v : I → ℤ) (a : I → K) :
    ∏ j with v j < 0, a j ^ (-v j) = ∏ j, a j ^ (-v j).toNat := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : v j < 0
  · rw [if_pos h, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  · rw [if_neg h, Int.toNat_of_nonpos (by omega), pow_zero]

/-- The exchange relation of the `A`-mutation, with the exponents `[ε_kj]₊` and `[-ε_kj]₊` in
the products over all indices:
`A_k * μ_k^* A_k' = ∏_j A_j ^ [ε_kj]₊ + ∏_j A_j ^ [-ε_kj]₊`. -/
theorem torusMutation_snd_exchange (s : Seed I) (k : s.J) (a : I → K) (ha : a k ≠ 0) :
    a k * (s.torusMutation k).2 a k =
      ∏ j, a j ^ (s.ε k j).toNat + ∏ j, a j ^ (-s.ε k j).toNat := by
  simp only [Seed.torusMutation, Function.update_self]
  rw [mul_div_cancel₀ _ ha, prod_filter_pos_zpow, prod_filter_neg_zpow]

/-- The degenerate case of the `A`-mutation: when `ε_kj = 0` for every `j`, the right-hand side
of the exchange relation is `2`. -/
theorem torusMutation_snd_of_row_eq_zero (s : Seed I) (k : s.J) (h : ∀ j, s.ε k j = 0)
    (a : I → K) : (s.torusMutation k).2 a k = 2 / a k := by
  simp [Seed.torusMutation, h, one_add_one_eq_two]

end Formulas

section Values

variable {K : Type*} [Semifield K]

/-- The seed of type `A₁`: one index, not frozen. -/
def typeA1 : Seed (Fin 1) where
  J := Set.univ
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by simp

/-- The seed of type `A₂`, with the cluster function `!![0, 1; -1, 0]` and no frozen index. -/
def typeA2 : Seed (Fin 2) where
  J := Set.univ
  ε := !![0, 1; -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The seed of type `B₂`, with the cluster function `!![0, 1; -2, 0]`, which is not
skew-symmetric, the symmetrizer `(1, 1 / 2)` and no frozen index. -/
def typeB2 : Seed (Fin 2) where
  J := Set.univ
  ε := !![0, 1; -2, 0]
  d := ![1, 1 / 2]
  d_pos i := by fin_cases i <;> norm_num
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The chain `0 → 1 → 2` with `J = {0, 1}`: the index `2` is frozen. -/
def chain : Seed (Fin 3) where
  J := {0, 1}
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- Type `A₁`: the `X`-mutation is `X ↦ X⁻¹`. -/
theorem torusMutation_typeA1_fst (x : Fin 1 → K) :
    (typeA1.torusMutation ⟨0, trivial⟩).1 (typeA1.J.domRestrict x) =
      typeA1.J.domRestrict ![(x 0)⁻¹] := by
  funext ⟨j, hj⟩
  fin_cases j
  simp [Seed.torusMutation, Set.domRestrict]

/-- Type `A₁`, the degenerate case of the exchange relation: the `A`-mutation is
`A ↦ 2 / A`. -/
theorem torusMutation_typeA1_snd (a : Fin 1 → K) :
    (typeA1.torusMutation ⟨0, trivial⟩).2 a = ![2 / a 0] := by
  funext j
  fin_cases j
  simp [Seed.torusMutation, typeA1, one_add_one_eq_two]

/-- Type `A₂`, direction `0`: the `X`-mutation is `(X₀, X₁) ↦ (X₀⁻¹, X₁ (1 + X₀))`. -/
theorem torusMutation_typeA2_zero_fst (x : Fin 2 → K) :
    (typeA2.torusMutation ⟨0, trivial⟩).1 (typeA2.J.domRestrict x) =
      typeA2.J.domRestrict ![(x 0)⁻¹, x 1 * (1 + x 0)] := by
  funext ⟨j, hj⟩
  fin_cases j <;> simp [Seed.torusMutation, typeA2, Set.domRestrict, Subtype.ext_iff]

/-- Type `A₂`, direction `0`: the `A`-mutation is `(A₀, A₁) ↦ ((A₁ + 1) / A₀, A₁)`. -/
theorem torusMutation_typeA2_zero_snd (a : Fin 2 → K) :
    (typeA2.torusMutation ⟨0, trivial⟩).2 a = ![(a 1 + 1) / a 0, a 1] := by
  funext j
  fin_cases j <;> simp [Seed.torusMutation, typeA2, Finset.prod_filter, Fin.prod_univ_two]

/-- Type `A₂`, direction `1`: the `X`-mutation is `(X₀, X₁) ↦ (X₀ (1 + X₁⁻¹)⁻¹, X₁⁻¹)`. -/
theorem torusMutation_typeA2_one_fst (x : Fin 2 → K) :
    (typeA2.torusMutation ⟨1, trivial⟩).1 (typeA2.J.domRestrict x) =
      typeA2.J.domRestrict ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹] := by
  funext ⟨j, hj⟩
  fin_cases j <;> simp [Seed.torusMutation, typeA2, Set.domRestrict, Subtype.ext_iff]

/-- Type `A₂`, direction `1`: the `A`-mutation is `(A₀, A₁) ↦ (A₀, (1 + A₀) / A₁)`. -/
theorem torusMutation_typeA2_one_snd (a : Fin 2 → K) :
    (typeA2.torusMutation ⟨1, trivial⟩).2 a = ![a 0, (1 + a 0) / a 1] := by
  funext j
  fin_cases j <;> simp [Seed.torusMutation, typeA2, Finset.prod_filter, Fin.prod_univ_two]

/-- Type `B₂`, direction `0`: the `X`-mutation is `(X₀, X₁) ↦ (X₀⁻¹, X₁ (1 + X₀) ^ 2)`, with
the exponent `-ε₁₀ = 2` from the column of the direction. -/
theorem torusMutation_typeB2_zero_fst (x : Fin 2 → K) :
    (typeB2.torusMutation ⟨0, trivial⟩).1 (typeB2.J.domRestrict x) =
      typeB2.J.domRestrict ![(x 0)⁻¹, x 1 * (1 + x 0) ^ 2] := by
  funext ⟨j, hj⟩
  fin_cases j <;>
    simp [Seed.torusMutation, typeB2, Set.domRestrict, Subtype.ext_iff,
      show Int.sign 2 = 1 from rfl]

/-- Type `B₂`, direction `0`: the `A`-mutation is `(A₀, A₁) ↦ ((A₁ + 1) / A₀, A₁)`, with the
exponent `ε₀₁ = 1` from the row of the direction. -/
theorem torusMutation_typeB2_zero_snd (a : Fin 2 → K) :
    (typeB2.torusMutation ⟨0, trivial⟩).2 a = ![(a 1 + 1) / a 0, a 1] := by
  funext j
  fin_cases j <;> simp [Seed.torusMutation, typeB2, Finset.prod_filter, Fin.prod_univ_two]

/-- Type `B₂`, direction `1`: the `X`-mutation is `(X₀, X₁) ↦ (X₀ (1 + X₁⁻¹)⁻¹, X₁⁻¹)`, with
the exponent `-ε₀₁ = -1` from the column of the direction. -/
theorem torusMutation_typeB2_one_fst (x : Fin 2 → K) :
    (typeB2.torusMutation ⟨1, trivial⟩).1 (typeB2.J.domRestrict x) =
      typeB2.J.domRestrict ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹] := by
  funext ⟨j, hj⟩
  fin_cases j <;> simp [Seed.torusMutation, typeB2, Set.domRestrict, Subtype.ext_iff]

/-- Type `B₂`, direction `1`: the `A`-mutation is `(A₀, A₁) ↦ (A₀, (1 + A₀ ^ 2) / A₁)`, with
the exponent `-ε₁₀ = 2` from the row of the direction. -/
theorem torusMutation_typeB2_one_snd (a : Fin 2 → K) :
    (typeB2.torusMutation ⟨1, trivial⟩).2 a = ![a 0, (1 + a 0 ^ 2) / a 1] := by
  funext j
  fin_cases j <;> simp [Seed.torusMutation, typeB2, Finset.prod_filter, Fin.prod_univ_two]

/-- The chain with the frozen index `2`, direction `1`: the seed `X`-torus has the two
coordinates `X₀` and `X₁` only, and the `X`-mutation is
`(X₀, X₁) ↦ (X₀ (1 + X₁⁻¹)⁻¹, X₁⁻¹)`. -/
theorem torusMutation_chain_one_fst (x : Fin 3 → K) :
    (chain.torusMutation ⟨1, Or.inr rfl⟩).1 (chain.J.domRestrict x) =
      chain.J.domRestrict ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹, x 2] := by
  funext ⟨j, hj⟩
  fin_cases j
  · simp [Seed.torusMutation, chain, Set.domRestrict, Subtype.ext_iff]
  · simp [Seed.torusMutation, chain, Set.domRestrict]
  · exact absurd hj (by simp [chain])

/-- The chain with the frozen index `2`, direction `1`: the seed `A`-torus has three
coordinates, the frozen coordinate `A₂` enters the exchange relation and is kept, and the
`A`-mutation is `(A₀, A₁, A₂) ↦ (A₀, (A₂ + A₀) / A₁, A₂)`. -/
theorem torusMutation_chain_one_snd (a : Fin 3 → K) :
    (chain.torusMutation ⟨1, Or.inr rfl⟩).2 a = ![a 0, (a 2 + a 0) / a 1, a 2] := by
  funext j
  fin_cases j <;> simp [Seed.torusMutation, chain, Finset.prod_filter, Fin.prod_univ_three]

/-- Type `A₁` at rational points: `2 ↦ 1 / 2` on the `X`-torus and `3 ↦ 2 / 3` on the
`A`-torus. -/
theorem torusMutation_typeA1_rat :
    (typeA1.torusMutation ⟨0, trivial⟩).1 (typeA1.J.domRestrict ![(2 : ℚ)]) =
        typeA1.J.domRestrict ![1 / 2] ∧
      (typeA1.torusMutation ⟨0, trivial⟩).2 ![(3 : ℚ)] = ![2 / 3] := by
  rw [torusMutation_typeA1_fst, torusMutation_typeA1_snd]
  norm_num

/-- Type `B₂`, direction `0`, at rational points: `(2, 3) ↦ (1 / 2, 27)` on the `X`-torus and
`(3, 5) ↦ (2, 5)` on the `A`-torus. -/
theorem torusMutation_typeB2_zero_rat :
    (typeB2.torusMutation ⟨0, trivial⟩).1 (typeB2.J.domRestrict ![(2 : ℚ), 3]) =
        typeB2.J.domRestrict ![1 / 2, 27] ∧
      (typeB2.torusMutation ⟨0, trivial⟩).2 ![(3 : ℚ), 5] = ![2, 5] := by
  rw [torusMutation_typeB2_zero_fst, torusMutation_typeB2_zero_snd]
  norm_num

/-- Type `B₂`, direction `1`, at rational points: `(2, 3) ↦ (3 / 2, 1 / 3)` on the `X`-torus
and `(2, 3) ↦ (2, 5 / 3)` on the `A`-torus. -/
theorem torusMutation_typeB2_one_rat :
    (typeB2.torusMutation ⟨1, trivial⟩).1 (typeB2.J.domRestrict ![(2 : ℚ), 3]) =
        typeB2.J.domRestrict ![3 / 2, 1 / 3] ∧
      (typeB2.torusMutation ⟨1, trivial⟩).2 ![(2 : ℚ), 3] = ![2, 5 / 3] := by
  rw [torusMutation_typeB2_one_fst, torusMutation_typeB2_one_snd]
  norm_num

/-- The chain with the frozen index `2`, direction `1`, at rational points:
`(2, 3) ↦ (3 / 2, 1 / 3)` on the `X`-torus and `(2, 3, 5) ↦ (2, 7 / 3, 5)` on the `A`-torus,
where the frozen coordinate `5` enters the new coordinate `7 / 3 = (5 + 2) / 3`. -/
theorem torusMutation_chain_one_rat :
    (chain.torusMutation ⟨1, Or.inr rfl⟩).1 (chain.J.domRestrict ![(2 : ℚ), 3, 7]) =
        chain.J.domRestrict ![3 / 2, 1 / 3, 7] ∧
      (chain.torusMutation ⟨1, Or.inr rfl⟩).2 ![(2 : ℚ), 3, 5] = ![2, 7 / 3, 5] := by
  rw [torusMutation_chain_one_fst, torusMutation_chain_one_snd]
  constructor
  · funext ⟨j, hj⟩
    fin_cases j
    · norm_num [Set.domRestrict]
    · norm_num [Set.domRestrict]
    · rfl
  · funext j
    fin_cases j
    · rfl
    · simp
      norm_num
    · simp

end Values

section Positive

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positivity of the `X`-mutation: a point with positive rational coordinates goes to a point
with positive rational coordinates. -/
theorem torusMutation_fst_pos (s : Seed I) (k : s.J) (x : s.J → ℚ) (hx : ∀ j, 0 < x j)
    (j : s.J) : 0 < (s.torusMutation k).1 x j := by
  simp only [Seed.torusMutation]
  split_ifs
  · exact inv_pos.2 (hx k)
  · exact mul_pos (hx j) (zpow_pos (add_pos one_pos (zpow_pos (hx k) _)) _)

/-- Positivity of the `A`-mutation: a point with positive rational coordinates goes to a point
with positive rational coordinates. -/
theorem torusMutation_snd_pos (s : Seed I) (k : s.J) (a : I → ℚ) (ha : ∀ j, 0 < a j) (j : I) :
    0 < (s.torusMutation k).2 a j := by
  by_cases hjk : j = k
  · subst hjk
    simp only [Seed.torusMutation, Function.update_self]
    exact div_pos (add_pos (Finset.prod_pos fun j _ => zpow_pos (ha j) _)
      (Finset.prod_pos fun j _ => zpow_pos (ha j) _)) (ha _)
  · rw [torusMutation_snd_of_ne s k hjk]
    exact ha j

/-- The maps have values in a semifield that is not a field, the nonnegative rationals: type
`A₂`, direction `0`, at the point `(2, 3)` of the seed `X`-torus. -/
theorem torusMutation_typeA2_nnrat :
    (typeA2.torusMutation ⟨0, trivial⟩).1 (typeA2.J.domRestrict ![(2 : ℚ≥0), 3]) =
      typeA2.J.domRestrict ![2⁻¹, 9] := by
  rw [torusMutation_typeA2_zero_fst]
  norm_num

/-- The maps have values in a semifield that is not a field, the nonnegative rationals: type
`B₂`, direction `1`, at the point `(3, 2)` of the seed `A`-torus. -/
theorem torusMutation_typeB2_nnrat :
    (typeB2.torusMutation ⟨1, trivial⟩).2 ![(3 : ℚ≥0), 2] = ![3, 5] := by
  rw [torusMutation_typeB2_one_snd]
  norm_num

end Positive

section Birational

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Semifield K]

omit [Fintype I] in
/-- The column of the direction changes sign under matrix mutation. -/
theorem matrixMutation_col (B : Matrix I I ℤ) (k i : I) : matrixMutation id B k i k = -B i k := by
  simp [matrixMutation]

omit [Fintype I] in
/-- The row of the direction changes sign under matrix mutation. -/
theorem matrixMutation_row (B : Matrix I I ℤ) (k j : I) : matrixMutation id B k k j = -B k j := by
  simp [matrixMutation]

/-- The term that matrix mutation adds to an entry: `|a| * b` when `a * b` is positive, and
`0` otherwise. -/
theorem abs_mul_add_mul_abs_div_two (a b : ℤ) :
    (|a| * b + a * |b|) / 2 = if 0 < a * b then |a| * b else 0 := by
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha, hb]
  · rw [← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.1 h) (mul_nonneg ha' hb')
  · rw [if_neg (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha' hb'.le)), mul_neg, add_neg_cancel,
      Int.zero_ediv]
  · rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg ha'.le hb')), neg_mul, neg_add_cancel,
      Int.zero_ediv]
  · rw [if_pos (mul_pos_of_neg_of_neg ha' hb'), mul_neg, neg_mul, ← two_mul,
      Int.mul_ediv_cancel_left _ two_ne_zero]

omit [Fintype I] in
/-- Matrix mutation in the form of Fock and Goncharov: `ε'_ij = -ε_ij` if `k` is `i` or `j`,
and otherwise `ε'_ij = ε_ij + |ε_ik| ε_kj` if `ε_ik ε_kj > 0` and `ε'_ij = ε_ij` if not. -/
theorem matrixMutation_apply (B : Matrix I I ℤ) (k i j : I) :
    matrixMutation id B k i j =
      if i = k ∨ j = k then -B i j
      else if 0 < B i k * B k j then B i j + |B i k| * B k j else B i j := by
  simp only [matrixMutation, Matrix.of_apply, id, abs_mul_add_mul_abs_div_two]
  split_ifs <;> simp

/-- The mutated seed `μ_k(i)`: the sets `I` and `J` and the symmetrizer are kept, and the
cluster function is changed by matrix mutation in the direction `k`. -/
abbrev mutate (s : Seed I) (k : I) : Seed I where
  J := s.J
  ε := matrixMutation id s.ε k
  d := s.d
  d_pos := s.d_pos
  skew j l := by
    obtain ⟨t, -, hd, hε⟩ := Seed.exists_mutation s k
    have h := t.skew j l
    rwa [hd, hε] at h

/-- The `X`-mutation is birational: the `X`-mutation of the mutated seed in the same direction
takes the image of a point back to the point, when `X_k` and `1 + X_k` do not vanish at it. -/
theorem torusMutation_fst_mutate (s : Seed I) (k : s.J) (x : s.J → K) (hx : x k ≠ 0)
    (h1 : 1 + x k ≠ 0) : ((mutate s k).torusMutation k).1 ((s.torusMutation k).1 x) = x := by
  have h2 : 1 + (x k)⁻¹ ≠ 0 := by
    have e : 1 + (x k)⁻¹ = (x k)⁻¹ * (x k + 1) := by
      rw [mul_add, inv_mul_cancel₀ hx, mul_one]
    rw [e, add_comm]
    exact mul_ne_zero (inv_ne_zero hx) h1
  funext j
  by_cases hjk : j = k
  · rw [hjk]
    simp [Seed.torusMutation]
  · simp only [Seed.torusMutation, if_neg hjk, if_true, matrixMutation_col, Int.sign_neg, neg_neg,
      inv_zpow', mul_assoc]
    rcases lt_trichotomy (s.ε j k) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, ← zpow_add₀ h1, neg_add_cancel,
        zpow_zero, mul_one]
    · rw [h, neg_zero, zpow_zero, mul_one, mul_one]
    · rw [Int.sign_eq_one_of_pos h, zpow_neg_one, ← zpow_add₀ h2, neg_add_cancel, zpow_zero,
        mul_one]

/-- The `A`-mutation with the exponents `[ε_kj]₊` and `[-ε_kj]₊` in products over all
indices. -/
theorem torusMutation_snd_eq (s : Seed I) (k : s.J) (a : I → K) :
    (s.torusMutation k).2 a = Function.update a ↑k
      ((∏ j, a j ^ (s.ε k j).toNat + ∏ j, a j ^ (-s.ε k j).toNat) / a k) := by
  simp only [Seed.torusMutation]
  rw [prod_filter_pos_zpow, prod_filter_neg_zpow]

/-- The `A`-mutation is birational: the `A`-mutation of the mutated seed in the same direction
takes the image of a point back to the point, when the right-hand side of the exchange relation
does not vanish at it. -/
theorem torusMutation_snd_mutate (s : Seed I) (k : s.J) (a : I → K)
    (hPM : ∏ j, a j ^ (s.ε k j).toNat + ∏ j, a j ^ (-s.ε k j).toNat ≠ 0) :
    ((mutate s k).torusMutation k).2 ((s.torusMutation k).2 a) = a := by
  rw [torusMutation_snd_eq, torusMutation_snd_eq]
  have hP : ∏ j, Function.update a ↑k
      ((∏ j, a j ^ (s.ε k j).toNat + ∏ j, a j ^ (-s.ε k j).toNat) / a k) j ^
        (matrixMutation id s.ε k k j).toNat = ∏ j, a j ^ (-s.ε k j).toNat := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [matrixMutation_row]
    by_cases hj : j = k
    · rw [hj, Seed.ε_self, neg_zero, Int.toNat_zero, pow_zero, pow_zero]
    · rw [Function.update_of_ne hj]
  have hM : ∏ j, Function.update a ↑k
      ((∏ j, a j ^ (s.ε k j).toNat + ∏ j, a j ^ (-s.ε k j).toNat) / a k) j ^
        (-matrixMutation id s.ε k k j).toNat = ∏ j, a j ^ (s.ε k j).toNat := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [matrixMutation_row, neg_neg]
    by_cases hj : j = k
    · rw [hj, Seed.ε_self, Int.toNat_zero, pow_zero, pow_zero]
    · rw [Function.update_of_ne hj]
  rw [hP, hM, Function.update_self, Function.update_idem,
    add_comm (∏ j, a j ^ (-s.ε k j).toNat), div_div_cancel₀ hPM, Function.update_eq_self]

end Birational

section Ensemble

variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F]

/-- The map `p` from the seed `A`-torus to the seed `X`-torus on points: the point with the
coordinates `A_i` goes to the point with the coordinates `X_j = ∏_{i ∈ I} A_i ^ ε_ji` for `j` in
`J`. -/
def ensemblePoint (s : Seed I) (a : I → F) : s.J → F :=
  fun j => ∏ i, a i ^ s.ε j i

/-- The two mutations are compatible with the maps `p` of the seed and of the mutated seed: the
`A`-mutation followed by `p` is `p` followed by the `X`-mutation, at the points where no
coordinate `A_j` and no right-hand side of the exchange relation vanishes.  This ties the row
of `ε` used by the `A`-mutation to the column used by the `X`-mutation. -/
theorem torusMutation_ensemblePoint (s : Seed I) (k : s.J) (a : I → F) (ha : ∀ j, a j ≠ 0)
    (hPM : ∏ j, a j ^ (s.ε k j).toNat + ∏ j, a j ^ (-s.ε k j).toNat ≠ 0) :
    (s.torusMutation k).1 (ensemblePoint s a) =
      ensemblePoint (mutate s k) ((s.torusMutation k).2 a) := by
  funext j
  have h := prod_update_zpow_mutation (fun i j => s.ε i j) k (Seed.ε_self s k) a ha hPM j
  simp only [ensemblePoint, torusMutation_snd_eq, matrixMutation_apply]
  rw [h]
  simp only [Seed.torusMutation, ensemblePoint, Subtype.ext_iff]

end Ensemble

section Links

universe u

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Link with `Cluster.xMutationValue`, the `X`-mutation of coordinates with quadratic Poisson
brackets: on the coordinates `X_j`, `j ∈ J`, of a seed it is the `X`-mutation of the seed
torus, for the cluster function of the seed. -/
theorem torusMutation_fst_domRestrict {F : Type*} [Field F] (s : Seed I) (k : s.J)
    (x : I → F) :
    (s.torusMutation k).1 (s.J.domRestrict x) = s.J.domRestrict (xMutationValue s.ε k x) := by
  funext j
  simp only [Seed.torusMutation, xMutationValue, Set.domRestrict, Subtype.ext_iff]

/-- Link with `Cluster.CoordinateSeed.IsSeedTorusMap`, the maps of seed tori of the mutations
and isomorphisms of seeds in coordinate form, where the frozen subset is given and the seed
`X`-torus has a coordinate for every index: for the seed in coordinate form `c` with the frozen
subset `I - J` and the cluster function of the seed, the `A`-mutation is the second map of the
mutation of `c` in the direction `k`, and the `X`-mutation is the first map on the coordinates
`X_j` with `j` in `J`. -/
theorem isSeedTorusMap_torusMutation {K : Type*} [Semifield K] (s : Seed I) (k : s.J)
    (c : CoordinateSeed I) (hf : c.frozen = s.Jᶜ) (hε : ∀ i j, c.ε i j = s.ε i j) :
    ∃ (hk : (k : I) ∉ c.frozen) (φ : (I → K) → I → K),
      CoordinateSeed.IsSeedTorusMap c (c.mutate k hk) φ (s.torusMutation k).2 ∧
        ∀ x, s.J.domRestrict (φ x) = (s.torusMutation k).1 (s.J.domRestrict x) := by
  have hk : (k : I) ∉ c.frozen := by
    rw [hf]
    exact fun h => h k.2
  have h2 : (s.torusMutation (K := K) k).2 = CoordinateSeed.IsSeedTorusMap.aMutation c k := by
    funext a
    rw [torusMutation_snd_eq]
    simp only [CoordinateSeed.IsSeedTorusMap.aMutation, hε, Int.floor_intCast]
  refine ⟨hk, CoordinateSeed.IsSeedTorusMap.xMutation c k, ?_, fun x => ?_⟩
  · rw [h2]
    exact CoordinateSeed.IsSeedTorusMap.mutation (k : I) hk
  · funext j
    simp only [Seed.torusMutation, CoordinateSeed.IsSeedTorusMap.xMutation, Set.domRestrict,
      Subtype.ext_iff, hε, Int.floor_intCast]

end Links

section NonExamples

/-- The two directions of type `A₂` give different pairs of maps. -/
theorem torusMutation_typeA2_zero_ne_one :
    typeA2.torusMutation (K := ℚ) ⟨0, trivial⟩ ≠ typeA2.torusMutation ⟨1, trivial⟩ := by
  intro h
  have h1 := congrFun (congrArg Prod.snd h) ![1, 1]
  rw [torusMutation_typeA2_zero_snd, torusMutation_typeA2_one_snd] at h1
  have h2 := congrFun h1 0
  norm_num at h2

/-- The `X`-mutation is not a homomorphism of tori: in type `A₂` the image of the square of
the point `(1, 1)` is not the square of its image. -/
theorem torusMutation_typeA2_fst_not_mul :
    (typeA2.torusMutation ⟨0, trivial⟩).1 (typeA2.J.domRestrict ![(1 : ℚ) * 1, 1 * 1]) ≠
      (typeA2.torusMutation ⟨0, trivial⟩).1 (typeA2.J.domRestrict ![1, 1]) *
        (typeA2.torusMutation ⟨0, trivial⟩).1 (typeA2.J.domRestrict ![1, 1]) := by
  intro h
  rw [torusMutation_typeA2_zero_fst, torusMutation_typeA2_zero_fst] at h
  have h1 := congrFun h ⟨1, trivial⟩
  norm_num [Set.domRestrict] at h1

/-- The mutations are not the identity maps: in type `A₂` the point `(2, 2)` of each torus is
moved. -/
theorem torusMutation_typeA2_ne_id :
    (typeA2.torusMutation ⟨0, trivial⟩).1 (typeA2.J.domRestrict ![(2 : ℚ), 2]) ≠
        typeA2.J.domRestrict ![2, 2] ∧
      (typeA2.torusMutation ⟨0, trivial⟩).2 ![(2 : ℚ), 2] ≠ ![2, 2] := by
  constructor
  · intro h
    rw [torusMutation_typeA2_zero_fst] at h
    have h1 := congrFun h ⟨0, trivial⟩
    norm_num [Set.domRestrict] at h1
  · intro h
    rw [torusMutation_typeA2_zero_snd] at h
    have h1 := congrFun h 0
    norm_num at h1

end NonExamples

end Cluster.TorusMutationSanity
