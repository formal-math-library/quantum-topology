import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.Invariance

/-!
# The braiding operators of two colours are inverse to each other

The operators `B₊(n₁, n₂) : V(n₁) ⊗ V(n₂) → V(n₂) ⊗ V(n₁)` and
`B₋(n₂, n₁) : V(n₂) ⊗ V(n₁) → V(n₁) ⊗ V(n₂)` of the state sum for the coloured Jones function
are inverse to each other for every pair of colours, equal or not.  In a product of an entry of
one with an entry of the other the two products of the `{j}` combine to one product that does
not depend on the summation index, the two Gaussian binomial coefficients combine to a
trinomial coefficient, and what is left is the alternating sum of Gauss.

## Main results

* `ColoredJones.sum_bPlus_mul_bMinus`: `B₋(n₂, n₁) ∘ B₊(n₁, n₂) = id`, entry by entry.
* `ColoredJones.sum_bMinus_mul_bPlus`: `B₊(n₂, n₁) ∘ B₋(n₁, n₂) = id`, entry by entry.
* `ColoredJones.tau_cons_cons_cancel`, `ColoredJones.quantumTrace_cons_cons_cancel`: a letter
  followed by the opposite letter can be removed from a coloured braid word without changing
  its operator or its quantum trace.
* `ColoredJones.tau_cons_cons_comm`, `ColoredJones.tau_append_cons_cons_comm`,
  `ColoredJones.quantumTrace_append_cons_cons_comm`: two neighbouring letters on disjoint pairs
  of strands can be exchanged, whatever the colours of the strands.
* `ColoredJones.tau_append_cons_cons_cancel`: free reduction anywhere in a word.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix

namespace ColoredJones

/-- The quantum factorials do not vanish in `ℤ[T;T⁻¹]` at `v = T²`. -/
theorem qFactorial_v_ne_zero (n : ℕ) : qFactorial v n ≠ 0 := by
  unfold qFactorial
  exact Finset.prod_ne_zero_iff.mpr fun k _ => qInt_v_succ_ne_zero k

/-- Trinomial revision for Gaussian binomial coefficients at `v = T²`:
`[b + k choose k] [b + k + j choose j] = [b + k + j choose k + j] [k + j choose k]`. -/
theorem qBinomial_mul_qBinomial_add (b k j : ℕ) :
    qBinomial v (b + k) k * qBinomial v (b + k + j) j =
      qBinomial v (b + (k + j)) (k + j) * qBinomial v (k + j) k := by
  have h1 := qBinomial_mul_qFactorial v (show k ≤ b + k by omega)
  have h2 := qBinomial_mul_qFactorial v (show j ≤ b + k + j by omega)
  have h3 := qBinomial_mul_qFactorial v (show k + j ≤ b + (k + j) by omega)
  have h4 := qBinomial_mul_qFactorial v (show k ≤ k + j by omega)
  rw [show b + k - k = b by omega] at h1
  rw [show b + k + j - j = b + k by omega] at h2
  rw [show b + (k + j) - (k + j) = b by omega] at h3
  rw [show k + j - k = j by omega] at h4
  have hne : qFactorial v b * qFactorial v k * qFactorial v j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qFactorial_v_ne_zero b) (qFactorial_v_ne_zero k))
      (qFactorial_v_ne_zero j)
  apply mul_right_cancel₀ hne
  have e : b + (k + j) = b + k + j := by omega
  rw [e] at h3 ⊢
  linear_combination (qBinomial v (b + k + j) j * qFactorial v j) * h1 + h2 - h3
    - (qBinomial v (b + k + j) (k + j) * qFactorial v b) * h4

/-- The product `{x + k - 1}_k` is `{x} {x + 1} ⋯ {x + k - 1}`. -/
theorem braceFactorial_add_sub_one (x : ℤ) (k : ℕ) :
    braceFactorial (x + k - 1) k = ∏ i ∈ Finset.range k, brace (x + i) := by
  unfold braceFactorial
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The two products of the `{j}` in a product of entries of `B₊` and `B₋` combine to one
product. -/
theorem braceFactorial_mul_braceFactorial (x : ℤ) (k j : ℕ) :
    braceFactorial (x + k - 1) k * braceFactorial (x + k + j - 1) j =
      ∏ i ∈ Finset.range (k + j), brace (x + i) := by
  rw [braceFactorial_add_sub_one, braceFactorial_add_sub_one (x + k) j, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

/-- The alternating sum of Gauss at `v = T²`: `∑ k, (-1) ^ k v ^ (-(m - 1) k) [m choose k] = 0`
for `m ≥ 1`. -/
theorem sum_neg_one_pow_mul_T_mul_qBinomial (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2),
      (-1 : LaurentPolynomial ℤ) ^ k * T (-(2 * (m : ℤ) * k)) * qBinomial v (m + 1) k = 0 := by
  have h := sum_neg_one_pow_mul_qBinomial v m
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-2) := rfl
  rw [h1, T_pow]
  congr 3
  push_cast
  ring

/-- The alternating sum of Gauss at `v = T²` with the other sign of the exponent:
`∑ k, (-1) ^ k v ^ ((m - 1) k) [m choose k] = 0` for `m ≥ 1`. -/
theorem sum_neg_one_pow_mul_T_mul_qBinomial' (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2),
      (-1 : LaurentPolynomial ℤ) ^ k * T (2 * (m : ℤ) * k) * qBinomial v (m + 1) k = 0 := by
  have h := sum_neg_one_pow_mul_qBinomial v⁻¹ m
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (((v⁻¹)⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 2 := by
    rw [inv_inv]
    rfl
  rw [h1, T_pow, qBinomial_inv]
  congr 3
  push_cast
  ring

/-- A product of an entry of `B₊(n₁, n₂)` and an entry of `B₋(n₂, n₁)` along a path from
`(a' + k + j, b)` through `(b + k, a' + j)` to `(a' , b + k + j)`: a factor that depends only on
`k + j`, times the term of index `k` of the alternating sum of Gauss. -/
theorem fPlus_mul_fMinus (n₁ n₂ a' b k j : ℕ) :
    fPlus n₁ n₂ (a' + (k + j)) b k * fMinus n₂ n₁ (b + k) (a' + j) j =
      T (-(((n₁ : ℤ) - 1 - 2 * (a' + (k + j))) * ((n₂ : ℤ) - 1 - 2 * b)) +
          ((n₂ : ℤ) - 1 - 2 * (b + (k + j))) * ((n₁ : ℤ) - 1 - 2 * a') +
          ((k + j : ℕ) : ℤ) * (((k + j : ℕ) : ℤ) - 1)) *
        (∏ i ∈ Finset.range (k + j), brace ((n₁ : ℤ) - (a' + (k + j) : ℕ) + i)) *
        qBinomial v (b + (k + j)) (k + j) *
        ((-1) ^ k * T (-(2 * (((k + j : ℕ) : ℤ) - 1) * k)) * qBinomial v (k + j) k) := by
  unfold fPlus fMinus
  have hq := qBinomial_mul_qBinomial_add b k j
  have hb := braceFactorial_mul_braceFactorial ((n₁ : ℤ) - (a' + (k + j) : ℕ)) k j
  have e1 : ((n₁ : ℤ) - 1 + (k : ℤ) - ((a' + (k + j) : ℕ) : ℤ)) =
      (n₁ : ℤ) - (a' + (k + j) : ℕ) + k - 1 := by ring
  have e2 : ((n₁ : ℤ) - 1 + (j : ℤ) - ((a' + j : ℕ) : ℤ)) =
      (n₁ : ℤ) - (a' + (k + j) : ℕ) + k + j - 1 := by push_cast; ring
  rw [e1, e2]
  have hT : (T (-((((n₁ : ℤ) - 1 - 2 * ((a' + (k + j) : ℕ) : ℤ)) * ((n₂ : ℤ) - 1 - 2 * (b : ℤ))) +
        (k : ℤ) * ((k : ℤ) - 1))) : LaurentPolynomial ℤ) *
      T ((((n₂ : ℤ) - 1 - 2 * ((b + k : ℕ) : ℤ) - 2 * (j : ℤ)) *
        ((n₁ : ℤ) - 1 - 2 * ((a' + j : ℕ) : ℤ) + 2 * (j : ℤ))) + (j : ℤ) * ((j : ℤ) - 1)) =
      T (-(((n₁ : ℤ) - 1 - 2 * (a' + (k + j))) * ((n₂ : ℤ) - 1 - 2 * b)) +
          ((n₂ : ℤ) - 1 - 2 * (b + (k + j))) * ((n₁ : ℤ) - 1 - 2 * a') +
          ((k + j : ℕ) : ℤ) * (((k + j : ℕ) : ℤ) - 1)) *
        T (-(2 * (((k + j : ℕ) : ℤ) - 1) * k)) := by
    rw [← T_add, ← T_add]
    congr 1
    push_cast
    ring
  rw [show b + k + j = b + k + j from rfl] at hq
  linear_combination
    ((-1) ^ k * braceFactorial ((n₁ : ℤ) - (a' + (k + j) : ℕ) + k - 1) k *
      braceFactorial ((n₁ : ℤ) - (a' + (k + j) : ℕ) + k + j - 1) j *
      qBinomial v (b + k) k * qBinomial v (b + k + j) j) * hT +
    ((-1) ^ k * T (-(((n₁ : ℤ) - 1 - 2 * (a' + (k + j))) * ((n₂ : ℤ) - 1 - 2 * b)) +
          ((n₂ : ℤ) - 1 - 2 * (b + (k + j))) * ((n₁ : ℤ) - 1 - 2 * a') +
          ((k + j : ℕ) : ℤ) * (((k + j : ℕ) : ℤ) - 1)) *
        T (-(2 * (((k + j : ℕ) : ℤ) - 1) * k)) *
      braceFactorial ((n₁ : ℤ) - (a' + (k + j) : ℕ) + k - 1) k *
      braceFactorial ((n₁ : ℤ) - (a' + (k + j) : ℕ) + k + j - 1) j) * hq +
    ((-1) ^ k * T (-(((n₁ : ℤ) - 1 - 2 * (a' + (k + j))) * ((n₂ : ℤ) - 1 - 2 * b)) +
          ((n₂ : ℤ) - 1 - 2 * (b + (k + j))) * ((n₁ : ℤ) - 1 - 2 * a') +
          ((k + j : ℕ) : ℤ) * (((k + j : ℕ) : ℤ) - 1)) *
        T (-(2 * (((k + j : ℕ) : ℤ) - 1) * k)) *
      qBinomial v (b + (k + j)) (k + j) * qBinomial v (k + j) k) * hb

/-- A product of an entry of `B₊(n₁, n₂)` and an entry of `B₋(n₂, n₁)` along the path from
`(a' + m, b)` through `(b + k, a' + m - k)` to `(a', b + m)`, for `k ≤ m`. -/
theorem bPlus_mul_bMinus_path (n₁ n₂ a' b m k : ℕ) (hk : k ≤ m) :
    bPlus n₁ n₂ (a' + m) b (b + k) (a' + (m - k)) *
        bMinus n₂ n₁ (b + k) (a' + (m - k)) a' (b + m) =
      T (-(((n₁ : ℤ) - 1 - 2 * (a' + m)) * ((n₂ : ℤ) - 1 - 2 * b)) +
          ((n₂ : ℤ) - 1 - 2 * (b + m)) * ((n₁ : ℤ) - 1 - 2 * a') +
          (m : ℤ) * ((m : ℤ) - 1)) *
        (∏ i ∈ Finset.range m, brace ((n₁ : ℤ) - (a' + m : ℕ) + i)) *
        qBinomial v (b + m) m *
        ((-1) ^ k * T (-(2 * ((m : ℤ) - 1) * k)) * qBinomial v m k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  unfold bPlus bMinus
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, fPlus_mul_fMinus]
  push_cast
  rfl

/-- The operator `B₋(n₂, n₁)` is a left inverse of `B₊(n₁, n₂)`, for all colours `n₁`, `n₂`:
the composite `V(n₁) ⊗ V(n₂) → V(n₂) ⊗ V(n₁) → V(n₁) ⊗ V(n₂)` has the entries of the
identity.  Here `e_a ⊗ e_b` is a basis vector of the source and `e_{a'} ⊗ e_{b'}` one of the
target. -/
theorem sum_bPlus_mul_bMinus (n₁ n₂ a b a' b' : ℕ) (ha : a < n₁) (hb' : b' < n₂) :
    ∑ c ∈ Finset.range n₂, ∑ d ∈ Finset.range n₁,
        bPlus n₁ n₂ a b c d * bMinus n₂ n₁ c d a' b' =
      if a = a' ∧ b = b' then 1 else 0 := by
  by_cases h : a' ≤ a ∧ a + b = a' + b'
  · obtain ⟨m, rfl⟩ : ∃ m, a = a' + m := ⟨a - a', by omega⟩
    obtain rfl : b' = b + m := by omega
    rw [← Finset.sum_product']
    have hsub : (Finset.range (m + 1)).image (fun k => (b + k, a' + (m - k))) ⊆
        Finset.range n₂ ×ˢ Finset.range n₁ := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · rw [Finset.sum_congr rfl fun k hk => bPlus_mul_bMinus_path n₁ n₂ a' b m k
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ← Finset.mul_sum]
        rcases m with _ | m
        · have hT : ∀ z : ℤ, z = 0 → (T z : LaurentPolynomial ℤ) = 1 := fun z hz => by
            rw [hz, T_zero]
          simp
          exact hT _ (by ring)
        · have hs := sum_neg_one_pow_mul_T_mul_qBinomial m
          have e : ∀ k : ℕ, (-1 : LaurentPolynomial ℤ) ^ k *
              T (-(2 * (((m + 1 : ℕ) : ℤ) - 1) * k)) * qBinomial v (m + 1) k =
              (-1) ^ k * T (-(2 * (m : ℤ) * k)) * qBinomial v (m + 1) k := by
            intro k
            congr 3
            push_cast
            ring
          rw [Finset.sum_congr rfl fun k _ => e k, hs, mul_zero, if_neg]
          omega
      · intro k _ k' _ hkk'
        have := congrArg Prod.fst hkk'
        simpa using this
    · intro x hx hnot
      unfold bPlus bMinus
      by_cases h1 : b ≤ x.1 ∧ x.1 + x.2 = a' + m + b
      · by_cases h2 : a' ≤ x.2 ∧ a' + (b + m) = x.1 + x.2
        · exfalso
          apply hnot
          rw [Finset.mem_image]
          refine ⟨x.1 - b, Finset.mem_range.mpr (by omega), ?_⟩
          ext
          · simp only []
            omega
          · simp only []
            omega
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    unfold bPlus bMinus
    by_cases h1 : b ≤ c ∧ c + d = a + b
    · rw [if_pos h1, if_neg (by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- A product of an entry of `B₋(n₁, n₂)` and an entry of `B₊(n₂, n₁)` along a path from
`(a, b' + k + j)` through `(b' + j, a + k)` to `(a + k + j, b')`: a factor that depends only on
`k + j`, times the term of index `k` of the alternating sum of Gauss. -/
theorem fMinus_mul_fPlus (n₁ n₂ a b' k j : ℕ) :
    fMinus n₁ n₂ a (b' + (k + j)) k * fPlus n₂ n₁ (b' + j) (a + k) j =
      (-1) ^ (k + j) * T (-(((k + j : ℕ) : ℤ) * (((k + j : ℕ) : ℤ) - 1))) *
        (∏ i ∈ Finset.range (k + j), brace ((n₂ : ℤ) - (b' + (k + j) : ℕ) + i)) *
        qBinomial v (a + (k + j)) (k + j) *
        ((-1) ^ k * T (2 * (((k + j : ℕ) : ℤ) - 1) * k) * qBinomial v (k + j) k) := by
  unfold fPlus fMinus
  have hq := qBinomial_mul_qBinomial_add a k j
  have hb := braceFactorial_mul_braceFactorial ((n₂ : ℤ) - (b' + (k + j) : ℕ)) k j
  have e1 : ((n₂ : ℤ) - 1 + (k : ℤ) - ((b' + (k + j) : ℕ) : ℤ)) =
      (n₂ : ℤ) - (b' + (k + j) : ℕ) + k - 1 := by ring
  have e2 : ((n₂ : ℤ) - 1 + (j : ℤ) - ((b' + j : ℕ) : ℤ)) =
      (n₂ : ℤ) - (b' + (k + j) : ℕ) + k + j - 1 := by push_cast; ring
  rw [e1, e2]
  have hT : (T ((((n₁ : ℤ) - 1 - 2 * (a : ℤ) - 2 * (k : ℤ)) *
        ((n₂ : ℤ) - 1 - 2 * ((b' + (k + j) : ℕ) : ℤ) + 2 * (k : ℤ))) + (k : ℤ) * ((k : ℤ) - 1)) :
        LaurentPolynomial ℤ) *
      T (-((((n₂ : ℤ) - 1 - 2 * ((b' + j : ℕ) : ℤ)) * ((n₁ : ℤ) - 1 - 2 * ((a + k : ℕ) : ℤ))) +
        (j : ℤ) * ((j : ℤ) - 1))) =
      T (-(((k + j : ℕ) : ℤ) * (((k + j : ℕ) : ℤ) - 1))) *
        T (2 * (((k + j : ℕ) : ℤ) - 1) * k) := by
    rw [← T_add, ← T_add]
    congr 1
    push_cast
    ring
  have hs : (-1 : LaurentPolynomial ℤ) ^ j = (-1) ^ (k + j) * (-1) ^ k := by
    rw [pow_add, mul_right_comm, ← mul_pow]
    simp
  calc _ = (-1) ^ j *
        (T ((((n₁ : ℤ) - 1 - 2 * (a : ℤ) - 2 * (k : ℤ)) *
          ((n₂ : ℤ) - 1 - 2 * ((b' + (k + j) : ℕ) : ℤ) + 2 * (k : ℤ))) +
            (k : ℤ) * ((k : ℤ) - 1)) *
        T (-((((n₂ : ℤ) - 1 - 2 * ((b' + j : ℕ) : ℤ)) * ((n₁ : ℤ) - 1 - 2 * ((a + k : ℕ) : ℤ))) +
          (j : ℤ) * ((j : ℤ) - 1)))) *
        (qBinomial v (a + k) k * qBinomial v (a + k + j) j) *
        (braceFactorial ((n₂ : ℤ) - (b' + (k + j) : ℕ) + k - 1) k *
          braceFactorial ((n₂ : ℤ) - (b' + (k + j) : ℕ) + k + j - 1) j) := by ring
    _ = _ := by
      rw [hT, hq, hb, hs]
      ring

/-- A product of an entry of `B₋(n₁, n₂)` and an entry of `B₊(n₂, n₁)` along the path from
`(a, b' + m)` through `(b' + (m - k), a + k)` to `(a + m, b')`, for `k ≤ m`. -/
theorem bMinus_mul_bPlus_path (n₁ n₂ a b' m k : ℕ) (hk : k ≤ m) :
    bMinus n₁ n₂ a (b' + m) (b' + (m - k)) (a + k) *
        bPlus n₂ n₁ (b' + (m - k)) (a + k) (a + m) b' =
      (-1) ^ m * T (-((m : ℤ) * ((m : ℤ) - 1))) *
        (∏ i ∈ Finset.range m, brace ((n₂ : ℤ) - (b' + m : ℕ) + i)) *
        qBinomial v (a + m) m *
        ((-1) ^ k * T (2 * ((m : ℤ) - 1) * k) * qBinomial v m k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  unfold bPlus bMinus
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
    show b' + (k + j) - (b' + j) = k by omega, show a + (k + j) - (a + k) = j by omega,
    fMinus_mul_fPlus]

/-- The operator `B₊(n₂, n₁)` is a left inverse of `B₋(n₁, n₂)`, for all colours `n₁`, `n₂`:
the composite `V(n₁) ⊗ V(n₂) → V(n₂) ⊗ V(n₁) → V(n₁) ⊗ V(n₂)` has the entries of the
identity.  Here `e_a ⊗ e_b` is a basis vector of the source and `e_{a'} ⊗ e_{b'}` one of the
target. -/
theorem sum_bMinus_mul_bPlus (n₁ n₂ a b a' b' : ℕ) (hb : b < n₂) (ha' : a' < n₁) :
    ∑ c ∈ Finset.range n₂, ∑ d ∈ Finset.range n₁,
        bMinus n₁ n₂ a b c d * bPlus n₂ n₁ c d a' b' =
      if a = a' ∧ b = b' then 1 else 0 := by
  by_cases h : a ≤ a' ∧ a + b = a' + b'
  · obtain ⟨m, rfl⟩ : ∃ m, a' = a + m := ⟨a' - a, by omega⟩
    obtain rfl : b = b' + m := by omega
    rw [← Finset.sum_product']
    have hsub : (Finset.range (m + 1)).image (fun k => (b' + (m - k), a + k)) ⊆
        Finset.range n₂ ×ˢ Finset.range n₁ := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · rw [Finset.sum_congr rfl fun k hk => bMinus_mul_bPlus_path n₁ n₂ a b' m k
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ← Finset.mul_sum]
        rcases m with _ | m
        · simp
        · have hs := sum_neg_one_pow_mul_T_mul_qBinomial' m
          have e : ∀ k : ℕ, (-1 : LaurentPolynomial ℤ) ^ k *
              T (2 * (((m + 1 : ℕ) : ℤ) - 1) * k) * qBinomial v (m + 1) k =
              (-1) ^ k * T (2 * (m : ℤ) * k) * qBinomial v (m + 1) k := by
            intro k
            congr 3
            push_cast
            ring
          rw [Finset.sum_congr rfl fun k _ => e k, hs, mul_zero, if_neg]
          omega
      · intro k _ k' _ hkk'
        have := congrArg Prod.snd hkk'
        simpa using this
    · intro x hx hnot
      unfold bPlus bMinus
      by_cases h1 : x.1 ≤ b' + m ∧ x.1 + x.2 = a + (b' + m)
      · by_cases h2 : x.2 ≤ a + m ∧ a + m + b' = x.1 + x.2
        · exfalso
          apply hnot
          rw [Finset.mem_image]
          refine ⟨x.2 - a, Finset.mem_range.mpr (by omega), ?_⟩
          ext
          · simp only []
            omega
          · simp only []
            omega
        · rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    unfold bPlus bMinus
    by_cases h1 : c ≤ b ∧ c + d = a + b
    · rw [if_pos h1, if_neg (by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

section Word

variable {m : ℕ}

/-- The two strands crossed by a letter are different. -/
theorem leftStrand_ne_rightStrand (i : Fin (m - 1)) : leftStrand i ≠ rightStrand i := by
  intro h
  have := congrArg Fin.val h
  simp [leftStrand, rightStrand] at this

/-- A label tuple is a state for the colours `n` exactly when each label is below its colour. -/
theorem mem_states_iff {n a : Fin m → ℕ} : a ∈ states n ↔ ∀ j, a j < n j := by
  simp [states]

/-- When the colours come back to their places at the end of a braid word, every label tuple of
the source labels a basis vector of the target, the action on Verma modules is not used, and the
quantum trace is the trace of `τ(w) K⁻¹`. -/
theorem quantumTraceB_eq_sum_tau (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ)
    (h : colourAfter w n = n) :
    quantumTraceB w n =
      ∑ a ∈ states n, tau w n a a * T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
  unfold quantumTraceB
  exact Finset.sum_congr rfl fun a ha => by rw [h, if_pos ha]

/-- The operators of a letter and of the opposite letter on the same two strands are inverse to
each other, for arbitrary colours `N` of the strands: the composite of the letter `(i, s)` on the
colours `N` and the letter `(i, !s)` on the exchanged colours has the entries of the identity
between label tuples below the colours `N`. -/
theorem sum_letterEntry_mul_letterEntry (i : Fin (m - 1)) (s : Bool) (N e b : Fin m → ℕ)
    (he : e ∈ states N) (hb : b ∈ states N) :
    ∑ c ∈ states (N ∘ Equiv.swap (leftStrand i) (rightStrand i)),
        letterEntry (i, s) N e c *
          letterEntry (i, !s) (N ∘ Equiv.swap (leftStrand i) (rightStrand i)) c b =
      if e = b then 1 else 0 := by
  classical
  set l := leftStrand i with hl
  set r := rightStrand i with hr
  have hlr : l ≠ r := leftStrand_ne_rightStrand i
  rw [mem_states_iff] at he hb
  have hNl : (N ∘ Equiv.swap l r) l = N r := by simp
  have hNr : (N ∘ Equiv.swap l r) r = N l := by simp
  have hNj : ∀ j, j ≠ l → j ≠ r → (N ∘ Equiv.swap l r) j = N j := fun j h1 h2 => by
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let upd : ℕ × ℕ → Fin m → ℕ := fun p => Function.update (Function.update e l p.1) r p.2
  have upd_l : ∀ p, upd p l = p.1 := fun p => by
    simp only [upd]
    rw [Function.update_of_ne hlr, Function.update_self]
  have upd_r : ∀ p, upd p r = p.2 := fun p => by
    simp only [upd]
    rw [Function.update_self]
  have upd_j : ∀ p j, j ≠ l → j ≠ r → upd p j = e j := fun p j h1 h2 => by
    simp only [upd]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hsub : (Finset.range (N r) ×ˢ Finset.range (N l)).image upd ⊆
      states (N ∘ Equiv.swap l r) := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [mem_states_iff]
    intro j
    by_cases h1 : j = l
    · rw [h1, upd_l, hNl]
      exact hp.1
    · by_cases h2 : j = r
      · rw [h2, upd_r, hNr]
        exact hp.2
      · rw [upd_j p j h1 h2, hNj j h1 h2]
        exact he j
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · have hterm : ∀ p : ℕ × ℕ,
          letterEntry (i, s) N e (upd p) * letterEntry (i, !s) (N ∘ Equiv.swap l r) (upd p) b =
            if ∀ j : Fin m, j ≠ l → j ≠ r → b j = e j then
              (if s then bPlus else bMinus) (N l) (N r) (e l) (e r) p.1 p.2 *
                (if s then bMinus else bPlus) (N r) (N l) p.1 p.2 (b l) (b r)
            else 0 := by
        intro p
        unfold letterEntry
        rw [show crossingPlus = bPlus from rfl, show crossingMinus = bMinus from rfl]
        simp only [← hl, ← hr]
        rw [if_pos fun j h1 h2 => upd_j p j h1 h2, upd_l, upd_r, hNl, hNr]
        by_cases hag : ∀ j : Fin m, j ≠ l → j ≠ r → b j = e j
        · have hag' : ∀ j : Fin m, j ≠ l → j ≠ r → b j = upd p j := fun j h1 h2 => by
            rw [upd_j p j h1 h2]
            exact hag j h1 h2
          rw [if_pos hag, if_pos hag']
          cases s <;> simp
        · have hag' : ¬ ∀ j : Fin m, j ≠ l → j ≠ r → b j = upd p j := fun h =>
            hag fun j h1 h2 => by
              rw [← upd_j p j h1 h2]
              exact h j h1 h2
          rw [if_neg hag, if_neg hag', mul_zero]
      rw [Finset.sum_congr rfl fun p _ => hterm p]
      by_cases hag : ∀ j : Fin m, j ≠ l → j ≠ r → b j = e j
      · simp only [if_pos hag]
        rw [Finset.sum_product]
        have hval : (∑ x ∈ Finset.range (N r), ∑ y ∈ Finset.range (N l),
            (if s then bPlus else bMinus) (N l) (N r) (e l) (e r) x y *
              (if s then bMinus else bPlus) (N r) (N l) x y (b l) (b r)) =
            if e l = b l ∧ e r = b r then 1 else 0 := by
          cases s
          · exact sum_bMinus_mul_bPlus (N l) (N r) (e l) (e r) (b l) (b r) (he r) (hb l)
          · exact sum_bPlus_mul_bMinus (N l) (N r) (e l) (e r) (b l) (b r) (he l) (hb r)
        refine hval.trans ?_
        by_cases heb : e = b
        · rw [if_pos heb, if_pos ⟨by rw [heb], by rw [heb]⟩]
        · rw [if_neg heb, if_neg]
          rintro ⟨h1, h2⟩
          apply heb
          funext j
          by_cases hj1 : j = l
          · rw [hj1, h1]
          · by_cases hj2 : j = r
            · rw [hj2, h2]
            · exact (hag j hj1 hj2).symm
      · simp only [if_neg hag]
        rw [Finset.sum_const_zero, if_neg]
        rintro rfl
        exact hag fun _ _ _ => rfl
    · intro p _ p' _ hpp'
      have h1 : p.1 = p'.1 := by rw [← upd_l p, ← upd_l p', hpp']
      have h2 : p.2 = p'.2 := by rw [← upd_r p, ← upd_r p', hpp']
      exact Prod.ext h1 h2
  · intro c hc hnot
    rw [mem_states_iff] at hc
    have hne : ¬ ∀ j : Fin m, j ≠ l → j ≠ r → c j = e j := by
      intro hag
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(c l, c r), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, ← hNl, ← hNr]
        exact ⟨hc l, hc r⟩
      · funext j
        by_cases h1 : j = l
        · rw [h1, upd_l]
        · by_cases h2 : j = r
          · rw [h2, upd_r]
          · rw [upd_j _ j h1 h2, hag j h1 h2]
    unfold letterEntry
    simp only [← hl, ← hr]
    rw [if_neg hne, zero_mul]

/-- **Free reduction does not change the operator of a coloured braid word**: a letter followed
by the opposite letter on the same two strands can be removed from the front of a word, whatever
the colours of the strands, for label tuples `b` below the colours at the end of the word. -/
theorem tau_cons_cons_cancel (i : Fin (m - 1)) (s : Bool) (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) (hb : b ∈ states (colourAfter w n)) :
    tau ((i, !s) :: (i, s) :: w) n a b = tau w n a b := by
  classical
  have h1 : tau ((i, !s) :: (i, s) :: w) n a b =
      ∑ c ∈ states (colourAfter w n ∘ Equiv.swap (leftStrand i) (rightStrand i)),
        (∑ e ∈ states (colourAfter w n), tau w n a e * letterEntry (i, s) (colourAfter w n) e c) *
          letterEntry (i, !s)
            (colourAfter w n ∘ Equiv.swap (leftStrand i) (rightStrand i)) c b := rfl
  rw [h1]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun e he => by
    rw [sum_letterEntry_mul_letterEntry i s (colourAfter w n) e b he hb]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (states (colourAfter w n)) b, if_pos hb]

/-- Free reduction does not change the quantum trace of a coloured braid word whose colours
come back to their places at the end of the word. -/
theorem quantumTrace_cons_cons_cancel (i : Fin (m - 1)) (s : Bool)
    (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) (h : colourAfter w n = n) :
    quantumTraceB ((i, !s) :: (i, s) :: w) n = quantumTraceB w n := by
  have h' : colourAfter ((i, !s) :: (i, s) :: w) n = n := by
    funext x
    simp [colourAfter, Function.comp_apply, h]
  rw [quantumTraceB_eq_sum_tau _ _ h, quantumTraceB_eq_sum_tau _ _ h']
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [tau_cons_cons_cancel i s w n a a (by rw [h]; exact ha)]

end Word

section Far

variable {m : ℕ}

/-- The strands of two letters whose indices differ by at least two are four different
strands. -/
theorem strands_ne_of_far {i j : Fin (m - 1)} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    leftStrand i ≠ leftStrand j ∧ leftStrand i ≠ rightStrand j ∧
      rightStrand i ≠ leftStrand j ∧ rightStrand i ≠ rightStrand j := by
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;>
  · have := congrArg Fin.val h'
    simp only [leftStrand, rightStrand] at this
    omega

/-- Exchanging the colours of two strands and then those of two other strands gives the same
colours in either order. -/
theorem comp_swap_comp_swap_comm {α : Type*} {i j : Fin (m - 1)}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (N : Fin m → α) :
    (N ∘ Equiv.swap (leftStrand j) (rightStrand j)) ∘ Equiv.swap (leftStrand i) (rightStrand i) =
      (N ∘ Equiv.swap (leftStrand i) (rightStrand i)) ∘
        Equiv.swap (leftStrand j) (rightStrand j) := by
  obtain ⟨h1, h2, h3, h4⟩ := strands_ne_of_far h
  funext x
  simp only [Function.comp_apply]
  congr 1
  by_cases hx1 : x = leftStrand i
  · subst hx1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]
  · by_cases hx2 : x = rightStrand i
    · subst hx2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      by_cases hx3 : x = leftStrand j
      · subst hx3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
      · by_cases hx4 : x = rightStrand j
        · subst hx4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx4, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- The composite of the operators of two letters on two disjoint pairs of strands, for
arbitrary colours `N` of the strands: its entry from a label tuple `e` below the colours to a
label tuple `b` below the colours at the end is the product of the entries of the two braiding
operators if `e` and `b` agree on the other strands, and zero otherwise.  The expression is
symmetric in the two letters. -/
theorem sum_letterEntry_mul_letterEntry_far (g h : Fin (m - 1) × Bool)
    (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1) (N e b : Fin m → ℕ) (he : e ∈ states N)
    (hb : b ∈ states ((N ∘ Equiv.swap (leftStrand h.1) (rightStrand h.1)) ∘
      Equiv.swap (leftStrand g.1) (rightStrand g.1))) :
    ∑ c ∈ states (N ∘ Equiv.swap (leftStrand h.1) (rightStrand h.1)),
        letterEntry h N e c *
          letterEntry g (N ∘ Equiv.swap (leftStrand h.1) (rightStrand h.1)) c b =
      if ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → j ≠ leftStrand h.1 →
          j ≠ rightStrand h.1 → b j = e j then
        (if h.2 then bPlus else bMinus) (N (leftStrand h.1)) (N (rightStrand h.1))
            (e (leftStrand h.1)) (e (rightStrand h.1)) (b (leftStrand h.1)) (b (rightStrand h.1)) *
          (if g.2 then bPlus else bMinus) (N (leftStrand g.1)) (N (rightStrand g.1))
            (e (leftStrand g.1)) (e (rightStrand g.1)) (b (leftStrand g.1)) (b (rightStrand g.1))
      else 0 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := strands_ne_of_far hgh
  set lg := leftStrand g.1 with hlg
  set rg := rightStrand g.1 with hrg
  set lh := leftStrand h.1 with hlh
  set rh := rightStrand h.1 with hrh
  have hlrh : lh ≠ rh := leftStrand_ne_rightStrand h.1
  have hlrg : lg ≠ rg := leftStrand_ne_rightStrand g.1
  rw [mem_states_iff] at he hb
  -- the colours after the letter `h`
  have hNlg : (N ∘ Equiv.swap lh rh) lg = N lg := by
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hNrg : (N ∘ Equiv.swap lh rh) rg = N rg := by
    simp [Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hNlh : (N ∘ Equiv.swap lh rh) lh = N rh := by simp
  have hNrh : (N ∘ Equiv.swap lh rh) rh = N lh := by simp
  have hNj : ∀ j, j ≠ lh → j ≠ rh → (N ∘ Equiv.swap lh rh) j = N j := fun j k1 k2 => by
    simp [Equiv.swap_apply_of_ne_of_ne k1 k2]
  have hblh : b lh < N rh := by
    have := hb lh
    simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm] using this
  have hbrh : b rh < N lh := by
    have := hb rh
    simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm] using this
  -- the only label tuple in the middle
  set c₀ : Fin m → ℕ := Function.update (Function.update e lh (b lh)) rh (b rh) with hc₀
  have c₀_lh : c₀ lh = b lh := by
    rw [hc₀, Function.update_of_ne hlrh, Function.update_self]
  have c₀_rh : c₀ rh = b rh := by rw [hc₀, Function.update_self]
  have c₀_j : ∀ j, j ≠ lh → j ≠ rh → c₀ j = e j := fun j k1 k2 => by
    rw [hc₀, Function.update_of_ne k2, Function.update_of_ne k1]
  have hc₀mem : c₀ ∈ states (N ∘ Equiv.swap lh rh) := by
    rw [mem_states_iff]
    intro j
    by_cases k1 : j = lh
    · rw [k1, c₀_lh, hNlh]
      exact hblh
    · by_cases k2 : j = rh
      · rw [k2, c₀_rh, hNrh]
        exact hbrh
      · rw [c₀_j j k1 k2, hNj j k1 k2]
        exact he j
  rw [Finset.sum_eq_single_of_mem c₀ hc₀mem]
  · unfold letterEntry
    rw [show crossingPlus = bPlus from rfl, show crossingMinus = bMinus from rfl]
    simp only [← hlg, ← hrg, ← hlh, ← hrh]
    rw [if_pos fun j k1 k2 => c₀_j j k1 k2, c₀_lh, c₀_rh, hNlg, hNrg, c₀_j lg h1 h2,
      c₀_j rg h3 h4]
    have hiff : (∀ j : Fin m, j ≠ lg → j ≠ rg → b j = c₀ j) ↔
        ∀ j : Fin m, j ≠ lg → j ≠ rg → j ≠ lh → j ≠ rh → b j = e j := by
      constructor
      · intro hcon j k1 k2 k3 k4
        rw [hcon j k1 k2, c₀_j j k3 k4]
      · intro hag j k1 k2
        by_cases k3 : j = lh
        · rw [k3, c₀_lh]
        · by_cases k4 : j = rh
          · rw [k4, c₀_rh]
          · rw [c₀_j j k3 k4]
            exact hag j k1 k2 k3 k4
    rw [if_congr hiff rfl rfl, mul_ite, mul_zero]
  · intro c _ hc
    by_contra hne
    have hA : ∀ j : Fin m, j ≠ lh → j ≠ rh → c j = e j := by
      by_contra hA
      apply hne
      unfold letterEntry
      simp only [← hlh, ← hrh]
      rw [if_neg hA, zero_mul]
    have hB : ∀ j : Fin m, j ≠ lg → j ≠ rg → b j = c j := by
      by_contra hB
      apply hne
      unfold letterEntry
      simp only [← hlg, ← hrg]
      rw [if_neg hB, mul_zero]
    apply hc
    funext j
    by_cases k1 : j = lh
    · rw [k1, c₀_lh, hB lh h1.symm h3.symm]
    · by_cases k2 : j = rh
      · rw [k2, c₀_rh, hB rh h2.symm h4.symm]
      · rw [c₀_j j k1 k2, hA j k1 k2]

/-- **Far commutation for arbitrary colours**: two letters on disjoint pairs of strands can be
exchanged at the front of a coloured braid word without changing its operator, for label tuples
`b` below the colours at the end of the word. -/
theorem tau_cons_cons_comm (g h : Fin (m - 1) × Bool)
    (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1) (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) (hb : b ∈ states (colourAfter (g :: h :: w) n)) :
    tau (g :: h :: w) n a b = tau (h :: g :: w) n a b := by
  classical
  have key : ∀ (g h : Fin (m - 1) × Bool), ((g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1) →
      b ∈ states (colourAfter (g :: h :: w) n) →
      tau (g :: h :: w) n a b = ∑ e ∈ states (colourAfter w n), tau w n a e *
        (if ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → j ≠ leftStrand h.1 →
            j ≠ rightStrand h.1 → b j = e j then
          (if h.2 then bPlus else bMinus) (colourAfter w n (leftStrand h.1))
              (colourAfter w n (rightStrand h.1)) (e (leftStrand h.1)) (e (rightStrand h.1))
              (b (leftStrand h.1)) (b (rightStrand h.1)) *
            (if g.2 then bPlus else bMinus) (colourAfter w n (leftStrand g.1))
              (colourAfter w n (rightStrand g.1)) (e (leftStrand g.1)) (e (rightStrand g.1))
              (b (leftStrand g.1)) (b (rightStrand g.1))
        else 0) := by
    intro g h hgh hb
    have h1 : tau (g :: h :: w) n a b =
        ∑ c ∈ states (colourAfter w n ∘ Equiv.swap (leftStrand h.1) (rightStrand h.1)),
          (∑ e ∈ states (colourAfter w n), tau w n a e * letterEntry h (colourAfter w n) e c) *
            letterEntry g
              (colourAfter w n ∘ Equiv.swap (leftStrand h.1) (rightStrand h.1)) c b := rfl
    rw [h1]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [sum_letterEntry_mul_letterEntry_far g h hgh (colourAfter w n) e b he hb]
  have hb' : b ∈ states (colourAfter (h :: g :: w) n) := by
    have e : colourAfter (h :: g :: w) n = colourAfter (g :: h :: w) n :=
      comp_swap_comp_swap_comm hgh.symm (colourAfter w n)
    rw [e]
    exact hb
  rw [key g h hgh hb, key h g hgh.symm hb']
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  by_cases hag : ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → j ≠ leftStrand h.1 →
      j ≠ rightStrand h.1 → b j = e j
  · rw [if_pos hag, if_pos fun j k1 k2 k3 k4 => hag j k3 k4 k1 k2, mul_comm]
  · rw [if_neg hag, if_neg fun hcon => hag fun j k1 k2 k3 k4 => hcon j k3 k4 k1 k2]

/-- Two letters on disjoint pairs of strands move the colours in the same way in either
order. -/
theorem colourAfter_cons_cons_comm {α : Type*} (g h : Fin (m - 1) × Bool)
    (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1) (w : List (Fin (m - 1) × Bool))
    (n : Fin m → α) : colourAfter (g :: h :: w) n = colourAfter (h :: g :: w) n :=
  comp_swap_comp_swap_comm hgh (colourAfter w n)

/-- Two words that move the colours `n` in the same way still do so after a word `w₁`. -/
theorem colourAfter_append_congr {α : Type*} (w₁ : List (Fin (m - 1) × Bool))
    {u u' : List (Fin (m - 1) × Bool)} {n : Fin m → α}
    (hcol : colourAfter u n = colourAfter u' n) :
    colourAfter (w₁ ++ u) n = colourAfter (w₁ ++ u') n := by
  induction w₁ with
  | nil => exact hcol
  | cons g w₁ ih =>
    rw [List.cons_append, List.cons_append, colourAfter, colourAfter, ih]

/-- Two coloured braid words that move the colours `n` in the same way and have the same
operator on them can be exchanged at the end of every word: the operator of `w₁ u`, between a
label tuple `a` and a label tuple `b` below the colours at the end, is that of `w₁ u'`. -/
theorem tau_append_congr (w₁ : List (Fin (m - 1) × Bool)) {u u' : List (Fin (m - 1) × Bool)}
    {n : Fin m → ℕ} (hcol : colourAfter u n = colourAfter u' n) (a : Fin m → ℕ)
    (htau : ∀ c ∈ states (colourAfter u n), tau u n a c = tau u' n a c) (b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter (w₁ ++ u) n)) :
    tau (w₁ ++ u) n a b = tau (w₁ ++ u') n a b := by
  induction w₁ generalizing b with
  | nil => exact htau b hb
  | cons g w₁ ih =>
    have h1 : tau (g :: w₁ ++ u) n a b = ∑ c ∈ states (colourAfter (w₁ ++ u) n),
        tau (w₁ ++ u) n a c * letterEntry g (colourAfter (w₁ ++ u) n) c b := rfl
    have h2 : tau (g :: w₁ ++ u') n a b = ∑ c ∈ states (colourAfter (w₁ ++ u') n),
        tau (w₁ ++ u') n a c * letterEntry g (colourAfter (w₁ ++ u') n) c b := rfl
    rw [h1, h2, ← colourAfter_append_congr w₁ hcol]
    exact Finset.sum_congr rfl fun c hc => by rw [ih c hc]

/-- **Far commutation inside a word, for arbitrary colours**: two neighbouring letters on
disjoint pairs of strands can be exchanged anywhere in a coloured braid word without changing
its operator, for label tuples `b` below the colours at the end of the word. -/
theorem tau_append_cons_cons_comm (w₁ : List (Fin (m - 1) × Bool)) (g h : Fin (m - 1) × Bool)
    (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1) (w₂ : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) (hb : b ∈ states (colourAfter (w₁ ++ g :: h :: w₂) n)) :
    tau (w₁ ++ g :: h :: w₂) n a b = tau (w₁ ++ h :: g :: w₂) n a b :=
  tau_append_congr w₁ (colourAfter_cons_cons_comm g h hgh w₂ n) a
    (fun c hc => tau_cons_cons_comm g h hgh w₂ n a c hc) b hb

/-- **Free reduction inside a word, for arbitrary colours**: a letter next to the opposite
letter on the same two strands can be removed anywhere in a coloured braid word without
changing its operator, for label tuples `b` below the colours at the end of the word. -/
theorem tau_append_cons_cons_cancel (w₁ : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) (s : Bool)
    (w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter (w₁ ++ (i, !s) :: (i, s) :: w₂) n)) :
    tau (w₁ ++ (i, !s) :: (i, s) :: w₂) n a b = tau (w₁ ++ w₂) n a b := by
  have hcol : colourAfter ((i, !s) :: (i, s) :: w₂) n = colourAfter w₂ n := by
    funext x
    simp [colourAfter, Function.comp_apply]
  exact tau_append_congr w₁ hcol a
    (fun c hc => tau_cons_cons_cancel i s w₂ n a c (by rw [← hcol]; exact hc)) b hb

/-- Far commutation does not change the quantum trace of a coloured braid word whose colours
come back to their places at the end of the word. -/
theorem quantumTrace_append_cons_cons_comm (w₁ : List (Fin (m - 1) × Bool))
    (g h : Fin (m - 1) × Bool) (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1)
    (w₂ : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ)
    (hn : colourAfter (w₁ ++ g :: h :: w₂) n = n) :
    quantumTraceB (w₁ ++ g :: h :: w₂) n = quantumTraceB (w₁ ++ h :: g :: w₂) n := by
  have hn' : colourAfter (w₁ ++ h :: g :: w₂) n = n :=
    (colourAfter_append_congr w₁ (colourAfter_cons_cons_comm g h hgh w₂ n)).symm.trans hn
  rw [quantumTraceB_eq_sum_tau _ _ hn, quantumTraceB_eq_sum_tau _ _ hn']
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [tau_append_cons_cons_comm w₁ g h hgh w₂ n a a (by rw [hn]; exact ha)]

end Far

end ColoredJones
