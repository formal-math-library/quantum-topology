import Canon.Lemmas.ColoredJones.FramedNormalizedTrefoil
import Canon.Lemmas.ColoredJones.MurakamiRMatrix

/-!
# The cyclotomic expansion of the coloured Jones polynomials of the trefoil

The coloured Jones polynomial of the right-handed trefoil for the `N`-dimensional representation,
the state sum of the braid word `σ₀³`, is

`∑_{k < N} (-1)^k v^{k (k + 3)} ∏_{j = 1}^{k} {N + j} {N - j}`, `{m} = v^m - v^{-m}`, `v = T²`,

the expansion of Habiro and Masbaum with the coefficients `(-1)^k q^{k (k + 3) / 2}`, `q = v²`.
The left-handed trefoil has the same expansion with `v⁻¹` for `v`. The proof compares two
recurrences: the polynomials `F_N` of the word and the sums `H_N` both satisfy

`{n + 1} X_{n+1} + T ^ (12 n + 6) {n} X_n = T ^ (6 n) {2 n + 1}`, `X_0 = 0`.

For `F` this is the recurrence of the trefoil sums of the library; for `H` the left side
telescopes.

## Main results

* `ColoredJones.normalized_rightTrefoil_eq_sum_brace`: the expansion for the word `σ₀³`.
* `ColoredJones.normalized_rightTrefoil_zero_writhe_eq_sum_brace`: the same expansion for the
  word `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, the trefoil with the framing `0`.
* `ColoredJones.normalized_leftTrefoil_zero_writhe_eq_sum_brace`: the expansion for its mirror
  image `σ₀⁻³ σ₁ σ₂ σ₃`.
-/

open LaurentPolynomial Finset

namespace ColoredJones

/-- The polynomial of the word `σ₀³` for the colour `N` is `T ^ (4 (N - 1))` times the trefoil
sum at `T⁴`. -/
theorem normalized_rightTrefoil_eq_trefoilSum (N : ℕ) :
    normalized N 2 [(0, true), (0, true), (0, true)] =
      T (4 * ((N : ℤ) - 1)) * QHolonomic.trefoilSum (T 4 : ℤ[T;T⁻¹]) N := by
  rw [normalized_rightTrefoil_eq_sum, QHolonomic.trefoilSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => rightTrefoil_term_eq N k (Finset.mem_range.mp hk)

/-- The recurrence of the polynomials `F_n` of the word `σ₀³`:
`{n + 1} F_{n+1} + T ^ (12 n + 6) {n} F_n = T ^ (6 n) {2 n + 1}`. -/
theorem brace_mul_normalized_rightTrefoil_succ (n : ℕ) :
    brace ((n : ℤ) + 1) * normalized (n + 1) 2 [(0, true), (0, true), (0, true)] +
      T (12 * (n : ℤ) + 6) * (brace n * normalized n 2 [(0, true), (0, true), (0, true)]) =
      T (6 * (n : ℤ)) * brace (2 * (n : ℤ) + 1) := by
  have hg : ∀ m : ℕ, (1 - (T 4 : ℤ[T;T⁻¹])) * ∑ j ∈ range m, (T 4 : ℤ[T;T⁻¹]) ^ j =
      1 - T (4 * (m : ℤ)) := fun m => by
    rw [mul_neg_geom_sum, T_pow, mul_comm]
  have h := congrArg (fun y => (1 - (T 4 : ℤ[T;T⁻¹])) * y)
    (QHolonomic.trefoilCore_succ (T 4 : ℤ[T;T⁻¹]) n)
  simp only [QHolonomic.trefoilCore] at h
  rw [mul_add, ← mul_assoc, hg, mul_left_comm, ← mul_assoc (1 - T 4), hg, hg, T_pow] at h
  rw [normalized_rightTrefoil_eq_trefoilSum, normalized_rightTrefoil_eq_trefoilSum,
    brace_eq_neg, brace_eq_neg, brace_eq_neg]
  push_cast at h ⊢
  have e1 : (T (-(2 * ((n : ℤ) + 1))) : ℤ[T;T⁻¹]) * T (4 * ((n : ℤ) + 1 - 1)) =
      T (2 * (n : ℤ) - 2) := by
    rw [← T_add]
    congr 1
    ring
  have e2 : (T (12 * (n : ℤ) + 6) : ℤ[T;T⁻¹]) * T (-(2 * (n : ℤ))) * T (4 * ((n : ℤ) - 1)) =
      T (2 * (n : ℤ) - 2) * T ((3 * (n : ℤ) + 1) * 4) := by
    rw [← T_add, ← T_add, ← T_add]
    congr 1
    ring
  have e3 : (T (6 * (n : ℤ)) : ℤ[T;T⁻¹]) * T (-(2 * (2 * (n : ℤ) + 1))) =
      T (2 * (n : ℤ) - 2) := by
    rw [← T_add]
    congr 1
    ring
  linear_combination (-(1 - T (4 * ((n : ℤ) + 1))) * QHolonomic.trefoilSum (T 4) (n + 1)) * e1 +
    (-(1 - T (4 * (n : ℤ))) * QHolonomic.trefoilSum (T 4) n) * e2 +
    (1 - T (4 * (2 * (n : ℤ) + 1))) * e3 + (-T (2 * (n : ℤ) - 2)) * h

/-- The identity between brackets behind the telescoping of the cyclotomic sums of the trefoil:
`T ^ (6 n + 2 k²) {2 n + 1} (1 + T ^ (4 k + 2) {n + k + 1} {n - k})` equals
`T ^ (2 k (k + 3)) ({n + k + 1} + T ^ (12 n + 6) {n - k})`. -/
theorem T_mul_brace_add_eq (n k : ℤ) :
    (T (6 * n + 2 * k ^ 2) * brace (2 * n + 1) +
      T (6 * n + 2 * (k + 1) ^ 2) * brace (2 * n + 1) * (brace (n + (k + 1)) * brace (n - k)) :
        ℤ[T;T⁻¹]) =
      T (2 * (k * (k + 3))) * (brace (n + k + 1) + T (12 * n + 6) * brace (n - k)) := by
  simp only [brace, mul_sub, sub_mul, mul_add, ← T_add]
  ring_nf

/-- The recurrence of the cyclotomic sums `H_n` of the trefoil:
`{n + 1} H_{n+1} + T ^ (12 n + 6) {n} H_n = T ^ (6 n) {2 n + 1}`. With
`P_k = ∏_{j < k} {n + j + 1} {n - j}` the left side is the sum over `k ≤ n` of
`(-1)^k T ^ (2 k (k + 3)) P_k ({n + k + 1} + T ^ (12 n + 6) {n - k})`, which telescopes. -/
theorem brace_mul_sum_brace_succ (n : ℕ) :
    brace ((n : ℤ) + 1) * (∑ k ∈ range (n + 1), (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
        ∏ j ∈ range k, brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
          brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1))) +
      T (12 * (n : ℤ) + 6) * (brace n * ∑ k ∈ range n,
        (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
          ∏ j ∈ range k, brace ((n : ℤ) + ((j : ℤ) + 1)) * brace ((n : ℤ) - ((j : ℤ) + 1))) =
      T (6 * (n : ℤ)) * brace (2 * (n : ℤ) + 1) := by
  set P : ℕ → ℤ[T;T⁻¹] := fun k =>
    ∏ j ∈ range k, brace ((n : ℤ) + ((j : ℤ) + 1)) * brace ((n : ℤ) - (j : ℤ)) with hP
  have hPs : ∀ k, P (k + 1) = P k * (brace ((n : ℤ) + ((k : ℤ) + 1)) * brace ((n : ℤ) - k)) :=
    fun k => Finset.prod_range_succ _ k
  have hP1 : ∀ k : ℕ, brace ((n : ℤ) + 1) *
      ∏ j ∈ range k, brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
        brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) = P k * brace ((n : ℤ) + k + 1) := by
    intro k
    induction k with
    | zero => simp [hP]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, hPs]
      push_cast
      rw [show (n : ℤ) + 1 + ((k : ℤ) + 1) = (n : ℤ) + ((k : ℤ) + 1) + 1 by ring,
        show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - k by ring,
        show (n : ℤ) + (k : ℤ) + 1 = (n : ℤ) + ((k : ℤ) + 1) by ring]
      ring
  have hP0 : ∀ k : ℕ, brace (n : ℤ) *
      ∏ j ∈ range k, brace ((n : ℤ) + ((j : ℤ) + 1)) * brace ((n : ℤ) - ((j : ℤ) + 1)) =
        P k * brace ((n : ℤ) - k) := by
    intro k
    induction k with
    | zero => simp [hP]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, hPs]
      push_cast
      ring
  have hPn : P (n + 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n)) (by simp [brace])
  have hPz : P 0 = 1 := Finset.prod_range_zero _
  set G : ℕ → ℤ[T;T⁻¹] := fun k =>
    (-1) ^ k * T (6 * (n : ℤ) + 2 * (k : ℤ) ^ 2) * brace (2 * (n : ℤ) + 1) * P k with hG
  have hGk : ∀ k : ℕ, (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
      (P k * brace ((n : ℤ) + k + 1)) + T (12 * (n : ℤ) + 6) *
        ((-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) * (P k * brace ((n : ℤ) - k))) =
      G k - G (k + 1) := by
    intro k
    have key := T_mul_brace_add_eq (n : ℤ) (k : ℤ)
    simp only [hG]
    rw [hPs, pow_succ (-1 : ℤ[T;T⁻¹]) k]
    push_cast
    linear_combination (-((-1) ^ k * P k)) * key
  have h1 : brace ((n : ℤ) + 1) * (∑ k ∈ range (n + 1),
      (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
        ∏ j ∈ range k, brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
          brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1))) =
      ∑ k ∈ range (n + 1), (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
        (P k * brace ((n : ℤ) + k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hP1 k]
    ring
  have h0 : T (12 * (n : ℤ) + 6) * (brace (n : ℤ) * ∑ k ∈ range n,
      (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
        ∏ j ∈ range k, brace ((n : ℤ) + ((j : ℤ) + 1)) * brace ((n : ℤ) - ((j : ℤ) + 1))) =
      ∑ k ∈ range (n + 1), T (12 * (n : ℤ) + 6) *
        ((-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) * (P k * brace ((n : ℤ) - k))) := by
    rw [Finset.sum_range_succ, sub_self, show brace 0 = 0 by simp [brace], mul_zero, mul_zero,
      mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hP0 k]
    ring
  rw [h1, h0, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hGk k,
    Finset.sum_range_sub', hG]
  simp only [hPn, hPz, mul_zero, sub_zero, pow_zero, one_mul, mul_one, Nat.cast_zero]
  rw [show 6 * (n : ℤ) + 2 * 0 ^ 2 = 6 * (n : ℤ) by ring]

/-- **The cyclotomic expansion of the right-handed trefoil**: the coloured Jones polynomial of
the braid word `σ₀³` for the `N`-dimensional representation is
`∑_{k < N} (-1)^k v^{k (k + 3)} ∏_{j = 1}^{k} {N + j} {N - j}`, with `{m} = v^m - v^{-m}` and
`v = T²`. -/
theorem normalized_rightTrefoil_eq_sum_brace (N : ℕ) :
    normalized N 2 [(0, true), (0, true), (0, true)] =
      ∑ k ∈ Finset.range N, (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
        ∏ j ∈ Finset.range k,
          brace ((N : ℤ) + ((j : ℤ) + 1)) * brace ((N : ℤ) - ((j : ℤ) + 1)) := by
  induction N with
  | zero =>
    rw [normalized_rightTrefoil_eq_trefoilSum, QHolonomic.trefoilSum, Finset.sum_range_zero,
      Finset.sum_range_zero, mul_zero]
  | succ n ih =>
    have hF := brace_mul_normalized_rightTrefoil_succ n
    have hH := brace_mul_sum_brace_succ n
    rw [ih, ← hH] at hF
    exact mul_left_cancel₀ (brace_ne_zero (by positivity)) (add_right_cancel hF)

/-- The cyclotomic expansion of the right-handed trefoil with the framing `0`: the closed braid
`σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands has the polynomial of the word `σ₀³`,
`∑_{k < N} (-1)^k v^{k (k + 3)} ∏_{j = 1}^{k} {N + j} {N - j}`. -/
theorem normalized_rightTrefoil_zero_writhe_eq_sum_brace (N : ℕ) :
    normalized N 5 [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] =
      ∑ k ∈ Finset.range N, (-1) ^ k * T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
        ∏ j ∈ Finset.range k,
          brace ((N : ℤ) + ((j : ℤ) + 1)) * brace ((N : ℤ) - ((j : ℤ) + 1)) := by
  have hw : ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
      List (Fin (5 - 1) × Bool)) =
      stabWord (m := 3) (stabWord (m := 2) (stabWord (m := 1)
        [(0, true), (0, true), (0, true)] false) false) false := rfl
  rw [hw, normalized_stabWord, normalized_stabWord, normalized_stabWord]
  exact normalized_rightTrefoil_eq_sum_brace N

/-- The substitution `T ↦ T⁻¹` changes the sign of a bracket `{m} = v^m - v^{-m}`. -/
theorem invert_brace (m : ℤ) : invert (brace m) = -brace m := by
  rw [brace, map_sub, invert_T, invert_T, neg_neg, neg_sub]

/-- **The cyclotomic expansion of the left-handed trefoil** with the framing `0`: the coloured
Jones polynomial of the closed braid `σ₀⁻³ σ₁ σ₂ σ₃` on five strands for the `N`-dimensional
representation is `∑_{k < N} (-1)^k v^{-k (k + 3)} ∏_{j = 1}^{k} {N + j} {N - j}`. -/
theorem normalized_leftTrefoil_zero_writhe_eq_sum_brace (N : ℕ) :
    normalized N 5 [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] =
      ∑ k ∈ Finset.range N, (-1) ^ k * T (-(2 * ((k : ℤ) * ((k : ℤ) + 3)))) *
        ∏ j ∈ Finset.range k,
          brace ((N : ℤ) + ((j : ℤ) + 1)) * brace ((N : ℤ) - ((j : ℤ) + 1)) := by
  have hw : ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (5 - 1) × Bool)) =
      stabWord (m := 3) (stabWord (m := 2) (stabWord (m := 1)
        [(0, false), (0, false), (0, false)] true) true) true := rfl
  have hm : ([(0, false), (0, false), (0, false)] : List (Fin (1 + 1 - 1) × Bool)) =
      ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool)).map
        fun x => (x.1, !x.2) := rfl
  rw [hw, normalized_stabWord, normalized_stabWord, normalized_stabWord, hm,
    normalized_mirror N 1, normalized_rightTrefoil_eq_sum_brace, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, invert_T, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_mul, invert_brace, invert_brace, neg_mul_neg]

end ColoredJones
