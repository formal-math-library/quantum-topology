import Canon.Lemmas.ColoredJones.FramedNormalized
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TrefoilSum

/-!
# The trefoil with the framing `0` as a closed braid

The closed braid `σ₀³` on two strands is a trefoil whose framing, that of the plane of the closed
braid, is `3`.  Three kinks of the other sign on three more strands give the closed braid
`σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands: the same knot, with the framing `0`.  This file computes
the quotient `ColoredJones.framedNormalized` of this word and of its mirror image for every
colour, as the single sum that Garoufalidis and Lê print in the introduction of their paper.

## Main results

* `ColoredJones.normalized_rightTrefoil_eq_sum_one_sub`: the polynomial of the word `σ₀³` is
  `q^{N-1} ∑_{k < N} q^{kN} (1 - q^{N-1}) ⋯ (1 - q^{N-k})`, where `q = T⁴`.
* `ColoredJones.framedNormalized_rightTrefoil_zero_writhe`: the quotient of the word
  `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` is the same sum.
* `ColoredJones.framedNormalized_leftTrefoil_zero_writhe`: the quotient of the mirror image
  `σ₀⁻³ σ₁ σ₂ σ₃` is `q^{1-N} ∑_{k < N} q^{-kN} (1 - q^{1-N}) ⋯ (1 - q^{k-N})`.
* `ColoredJones.one_sub_mul_unknot_mul_framedNormalized_leftTrefoil`: the polynomial of the
  mirror image itself, `[N]` times the quotient, times `1 - q⁻¹` is
  `q^{1/2 - N/2} ∑_{k < N} q^{-kN} (1 - q^{-N}) (1 - q^{1-N}) ⋯ (1 - q^{k-N})`.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The polynomial of the word `σ₀³` for the colour `N` is
`T ^ (4 (N - 1)) * ∑_{k < N} T ^ (4 k N) * ∏_{j < k} (1 - T ^ (4 (N - 1 - j)))`. -/
theorem normalized_rightTrefoil_eq_sum_one_sub (N : ℕ) :
    normalized N 2 [(0, true), (0, true), (0, true)] =
      T (4 * ((N : ℤ) - 1)) * ∑ k ∈ Finset.range N, T (4 * ((k : ℤ) * N)) *
        ∏ j ∈ Finset.range k, (1 - T (4 * ((N : ℤ) - 1 - j))) := by
  rw [normalized_rightTrefoil_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < N := Finset.mem_range.mp hk
  rw [rightTrefoil_term_eq N k hk', QHolonomic.trefoilTerm, T_pow]
  congr 2
  · congr 1
    push_cast
    ring
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < k := Finset.mem_range.mp hi
    rw [T_pow]
    congr 2
    have h1 : ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i := by omega
    rw [h1]
    ring

/-- The closed braid `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, the trefoil of the word `σ₀³` with
three kinks of the other sign, has the writhe `0`, and its quotient
`ColoredJones.framedNormalized` for the colour `N` is the polynomial of the word `σ₀³`:
`T ^ (4 (N - 1)) * ∑_{k < N} T ^ (4 k N) * ∏_{j < k} (1 - T ^ (4 (N - 1 - j)))`. -/
theorem framedNormalized_rightTrefoil_zero_writhe (N : ℕ) :
    framedNormalized N 5 [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] =
      T (4 * ((N : ℤ) - 1)) * ∑ k ∈ Finset.range N, T (4 * ((k : ℤ) * N)) *
        ∏ j ∈ Finset.range k, (1 - T (4 * ((N : ℤ) - 1 - j))) := by
  have hw : ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
      List (Fin (5 - 1) × Bool)) =
      stabWord (m := 3) (stabWord (m := 2) (stabWord (m := 1)
        [(0, true), (0, true), (0, true)] false) false) false := rfl
  have he : wordExponent ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
      List (Fin (5 - 1) × Bool)) = 0 := by
    simp [wordExponent]
  rw [framedNormalized_eq_T_mul_normalized, he, mul_zero, neg_zero, T_zero, one_mul, hw,
    normalized_stabWord, normalized_stabWord, normalized_stabWord]
  exact normalized_rightTrefoil_eq_sum_one_sub N

/-- The closed braid `σ₀⁻³ σ₁ σ₂ σ₃` on five strands, the mirror image of the closed braid
`σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹`, has the writhe `0`, and its quotient `ColoredJones.framedNormalized` for
the colour `N` is
`T ^ (4 (1 - N)) * ∑_{k < N} T ^ (-4 k N) * ∏_{j < k} (1 - T ^ (4 (j + 1 - N)))`. -/
theorem framedNormalized_leftTrefoil_zero_writhe (N : ℕ) :
    framedNormalized N 5 [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] =
      T (4 * (1 - (N : ℤ))) * ∑ k ∈ Finset.range N, T (-(4 * ((k : ℤ) * N))) *
        ∏ j ∈ Finset.range k, (1 - T (4 * ((j : ℤ) + 1 - N))) := by
  have hw : ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (5 - 1) × Bool)) =
      stabWord (m := 3) (stabWord (m := 2) (stabWord (m := 1)
        [(0, false), (0, false), (0, false)] true) true) true := rfl
  have he : wordExponent ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (5 - 1) × Bool)) = 0 := by
    simp [wordExponent]
  have hm : ([(0, false), (0, false), (0, false)] : List (Fin (1 + 1 - 1) × Bool)) =
      ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool)).map
        fun x => (x.1, !x.2) := rfl
  rw [framedNormalized_eq_T_mul_normalized, he, mul_zero, neg_zero, T_zero, one_mul, hw,
    normalized_stabWord, normalized_stabWord, normalized_stabWord, hm, normalized_mirror N 1,
    normalized_rightTrefoil_eq_sum_one_sub, map_mul, map_sum, invert_T]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_prod, invert_T]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, invert_T]
    congr 2
    ring

/-- The quantum integer times `1 - T⁻⁴`: `(1 - T⁻⁴) [N] = T ^ (2 N - 2) * (1 - T ^ (-4 N))`. -/
theorem one_sub_mul_qInt (N : ℕ) :
    (1 - T (-4) : LaurentPolynomial ℤ) * QuantumGroup.qInt v (N : ℤ) =
      T (2 * (N : ℤ) - 2) * (1 - T (-(4 * (N : ℤ)))) := by
  have h2 := brace_eq_qInt (N : ℤ)
  rw [brace_eq_pos] at h2
  have h3 : (T 2 - T (-2) : LaurentPolynomial ℤ) = T 2 * (1 - T (-4)) := by
    rw [mul_sub, mul_one, ← T_add]
    norm_num
  rw [h3] at h2
  have h4 : (1 - T (-4) : LaurentPolynomial ℤ) * QuantumGroup.qInt v (N : ℤ) =
      T (-2) * (T 2 * (1 - T (-4)) * QuantumGroup.qInt v (N : ℤ)) := by
    rw [← mul_assoc, ← mul_assoc, ← T_add]
    norm_num
  rw [h4, ← h2, ← mul_assoc, ← T_add, show (-2 : ℤ) + 2 * (N : ℤ) = 2 * (N : ℤ) - 2 by ring]

/-- The polynomial of the closed braid `σ₀⁻³ σ₁ σ₂ σ₃` itself, the polynomial `[N]` of the
unknot times the quotient `ColoredJones.framedNormalized`, satisfies
`(1 - T⁻⁴) [N] J' = T ^ (2 (1 - N)) * ∑_{k < N} T ^ (-4 k N) * ∏_{j ≤ k} (1 - T ^ (4 (j - N)))`:
with `q = T⁴` this is `q^{1/2 - N/2} ∑_{k < N} q^{-kN} (1 - q^{-N}) (1 - q^{1-N}) ⋯ (1 - q^{k-N})`,
the formula of the introduction of Garoufalidis and Lê with its denominator `1 - q⁻¹` cleared. -/
theorem one_sub_mul_unknot_mul_framedNormalized_leftTrefoil (N : ℕ) :
    (1 - T (-4)) * (quantumTraceB (m := 1) [] (fun _ => N) *
        framedNormalized N 5
          [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)]) =
      T (2 * (1 - (N : ℤ))) * ∑ k ∈ Finset.range N, T (-(4 * ((k : ℤ) * N))) *
        ∏ j ∈ Finset.range (k + 1), (1 - T (4 * ((j : ℤ) - N))) := by
  have hT : (T (2 * (N : ℤ) - 2) : LaurentPolynomial ℤ) * T (4 * (1 - (N : ℤ))) =
      T (2 * (1 - (N : ℤ))) := by
    rw [← T_add]
    congr 1
    ring
  rw [framedNormalized_leftTrefoil_zero_writhe, quantumTrace_const_one_nil, ← mul_assoc,
    one_sub_mul_qInt, ← hT, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_range_succ']
  have hp : ∏ j ∈ Finset.range k, (1 - T (4 * (((j + 1 : ℕ) : ℤ) - N)) : LaurentPolynomial ℤ) =
      ∏ j ∈ Finset.range k, (1 - T (4 * ((j : ℤ) + 1 - N))) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    rfl
  have h0 : (1 - T (4 * (((0 : ℕ) : ℤ) - N)) : LaurentPolynomial ℤ) =
      1 - T (-(4 * (N : ℤ))) := by
    congr 2
    push_cast
    ring
  rw [hp, h0]
  ring

end ColoredJones
