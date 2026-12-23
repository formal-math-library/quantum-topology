/-
Tests for Kashaev's invariant of a braid word.
-/
import Canon.Kashaev.Invariant
import Canon.Kashaev.RMatrix.Sanity
import Canon.ColoredJones.Braid.Sanity
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.Kashaev.Three
import Canon.Lemmas.Kashaev.Two
import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Tactic

/-!
# Tests for `Kashaev.invariant`

* the operator `μ_K`: its entries, and the two identities that make `(R_K, μ_K, -s, 1)` an
  enhanced Yang–Baxter operator, for every `N`: `R_K` commutes with `μ_K ⊗ μ_K`, and the
  partial trace of `R_K (1 ⊗ μ_K)` over the second factor is `-s`;
* values that hold for every `N`: the unknot as the closure of the braid on one strand and as
  the closure of `σ₀` (a positive kink), the split link closing the trivial braid on two
  strands, and the degenerate cases `N = 0`, `N = 1`, `m = 0`;
* values for `N = 2`, where the invariant is the Jones polynomial at `-1`: the two trefoils,
  the figure-eight knot, a negative kink, an unknot on three strands, the braid relation;
* the scalar read off by the definition is the scalar of the operator whenever the operator is
  a scalar, as it is for the trefoil;
* the invariant of the trefoils for `N = 2` is the value of the coloured Jones polynomial at
  the root of unity;
* values for `N = 3`, computed over `ℤ[ω]`: the trefoil `1 + 6q` and its mirror image, which
  differ, the figure-eight knot `13`, a negative kink;
* the partial trace identity for the inverse of `R_K` and `μ_K`, for `N = 2` and `N = 3`;
* for `N = 3` the invariant of the trefoil is the value of the coloured Jones polynomial at
  `q = exp (-2πi/3)`, which tells this root of unity from its inverse;
* for every `N ≥ 1`, the results of Murakami and Murakami: the change of basis that conjugates
  `R_K` to the R-matrix of the coloured Jones polynomial carries `μ_K` to `K⁻¹` (Lemma 4.6); the
  operator left by closing all strands but the first is the scalar `(-s)^e ⟨L⟩_N`, so the entry
  that the definition reads is any diagonal entry; Kashaev's invariant of a braid word is the
  value of its normalised coloured Jones polynomial of colour `N` at `q = exp (2πi/N)`
  (Theorem 4.9), in absolute value also at the conjugate root of unity; it depends only on the
  braid and is invariant under Markov moves; a negative kink has invariant `1`; the partial
  trace identity for the inverse of `R_K` (Lemma 4.7); the trace over all strands is the trace
  of `μ_K` times the invariant, and it vanishes for `N ≥ 2`.
-/

namespace ColoredJones

open LaurentPolynomial

/-- The sixteen entries of the braiding operator `B₊` for `N = 2`: the entry with indices
`c d a b` of the table is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
private theorem rPlus_two_entries (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The sixteen entries of the inverse braiding operator `B₋` for `N = 2`, in the same
arrangement. -/
private theorem rMinus_two_entries (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The right-handed trefoil, the closure of `σ₀³`: for `N = 2` the polynomial is
`q + q³ - q⁴`, with `q = T⁴`. -/
private theorem normalized_trefoil :
    normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_fin_two_arrow]
  simp only [rPlus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    add_mul, mul_sub, sub_mul, ← T_add]
  norm_num
  ring

/-- The left-handed trefoil, the closure of `σ₀⁻³`: for `N = 2` the polynomial is
`q⁻¹ + q⁻³ - q⁻⁴`. -/
private theorem normalized_trefoil_mirror :
    normalized 2 2 [(0, false), (0, false), (0, false)] = T (-4) + T (-12) - T (-16) := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_fin_two_arrow]
  simp only [rMinus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num
  ring

end ColoredJones

namespace Kashaev

open Complex YangBaxter

/-- The entries of `μ_K`: `-s` in row `j + 1` of column `j`, indices modulo `N`, and zero
elsewhere. -/
theorem mu_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    mu N i j = if i = j + 1 then -s N else 0 := by
  have h : (i : ℕ) = ((j : ℕ) + 1) % N ↔ i = j + 1 := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [mu, h]

/-- For `N = 2` the operator `μ_K` exchanges `e₀` and `e₁` up to the factor `-i`. -/
theorem mu_two : mu 2 = !![0, -I; -I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mu, s_two_eq_I]

/-- For `N = 2` the operator `μ_K` is `-i` times the permutation matrix of the transposition
of `e₀` and `e₁`. -/
theorem mu_two_eq : mu 2 = (-s 2) • shiftTwo.map (Int.castRingHom ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mu, shiftTwo]

/-- The partial trace identity `∑_j (R_K (1 ⊗ μ_K))^{ij}_{kj} = -s δ_{ik}`, for every `N`. -/
theorem sum_rMatrix_mul_mu (N : ℕ) [NeZero N] (i k : Fin N) :
    ∑ j, ∑ j', rMatrix N (i, j) (k, j') * mu N j' j = if i = k then -s N else 0 := by
  simp only [mu_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, sum_rMatrix_apply_add_one]
  split_ifs <;> simp

/-- Kashaev's R-matrix commutes with `μ_K ⊗ μ_K`, for every `N`. -/
theorem kronecker_mu_mul_rMatrix (N : ℕ) [NeZero N] :
    Matrix.kroneckerMap (· * ·) (mu N) (mu N) * rMatrix N =
      rMatrix N * Matrix.kroneckerMap (· * ·) (mu N) (mu N) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, mu_apply]
  have h1 : ∀ x y : Fin N, (if c = x + 1 then -s N else 0) * (if d = y + 1 then -s N else 0) *
      rMatrix N (x, y) (a, b) =
      if x = c - 1 then (if y = d - 1 then s N ^ 2 * rMatrix N (c - 1, d - 1) (a, b) else 0)
        else 0 := by
    intro x y
    by_cases hx : x = c - 1
    · by_cases hy : y = d - 1
      · subst hx hy
        rw [if_pos (sub_add_cancel c 1).symm, if_pos (sub_add_cancel d 1).symm, if_pos rfl,
          if_pos rfl]
        ring
      · have : ¬ d = y + 1 := fun h => hy (by rw [h]; simp)
        simp [hx, hy, this]
    · have : ¬ c = x + 1 := fun h => hx (by rw [h]; simp)
      simp [hx, this]
  have h2 : ∀ x y : Fin N, rMatrix N (c, d) (x, y) *
      ((if x = a + 1 then -s N else 0) * (if y = b + 1 then -s N else 0)) =
      if x = a + 1 then (if y = b + 1 then s N ^ 2 * rMatrix N (c, d) (a + 1, b + 1) else 0)
        else 0 := by
    intro x y
    by_cases hx : x = a + 1
    · by_cases hy : y = b + 1
      · subst hx hy
        rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
        ring
      · simp [hx, hy]
    · simp [hx]
  have h0 : ∀ (x₀ y₀ : Fin N) (t : ℂ),
      (∑ x, ∑ y, if x = x₀ then (if y = y₀ then t else 0) else 0) = t := by
    intro x₀ y₀ t
    rw [Finset.sum_eq_single x₀ (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have h3 := rMatrix_add_one N a b (c - 1) (d - 1)
  rw [sub_add_cancel, sub_add_cancel] at h3
  simp only [h1, h2, h0, h3]

/-- For `N = 0` the invariant has the value `0`. -/
theorem invariant_zero (m : ℕ) (w : List (Fin (m - 1) × Bool)) : invariant 0 m w = 0 := by
  simp [invariant]

/-- The matrix of a word is the identity when the space has dimension one and `R`, `R'` are
the identity. -/
theorem wordMatrix_one_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix (rMatrix 1) (rMatrix 1)⁻¹ m w = 1 := by
  induction w with
  | nil => exact wordMatrix_nil _ _ m
  | cons x w ih =>
    rw [wordMatrix_cons, ih, mul_one]
    ext b a
    have hab : b = a := Subsingleton.elim _ _
    subst hab
    obtain ⟨i, ε⟩ := x
    cases ε <;> simp [letterMatrix, rMatrix_one]

/-- For `N = 1` the invariant of every braid word is `1`. -/
theorem invariant_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) : invariant 1 m w = 1 := by
  have hs : s 1 = -1 := by
    rw [s, Nat.cast_one, div_one, exp_pi_mul_I]
  have h : oneTangle (rMatrix 1) (rMatrix 1)⁻¹ (mu 1) m w = 1 := by
    ext i l
    have hil : i = l := Subsingleton.elim _ _
    subst hil
    simp only [oneTangle, wordMatrix_one_one, Matrix.one_apply_eq]
    rw [Fintype.sum_eq_single (fun _ => i), Fintype.sum_eq_single (fun _ => i)]
    · simp [mu, hs]
    · intro a ha
      exact absurd (Subsingleton.elim _ _) ha
    · intro b hb
      exact absurd (Subsingleton.elim _ _) hb
  rw [invariant, h, hs]
  simp

/-- On zero strands there is only the empty word, and its invariant is `1` for `N ≥ 1`. -/
theorem invariant_zero_strands {N : ℕ} (hN : N ≠ 0) : invariant N 0 [] = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h : ∀ i : Fin N, oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) 0 [] i i = 1 := by
    intro i
    simp only [oneTangle]
    rw [Fintype.sum_eq_single default (fun b hb => absurd (Subsingleton.elim _ _) hb),
      Fintype.sum_eq_single default (fun a ha => absurd (Subsingleton.elim _ _) ha),
      if_pos (fun j => j.elim0), wordMatrix_nil, Matrix.one_apply_eq]
    simp
  rw [invariant, Matrix.trace]
  simp only [Matrix.diag_apply, h, wordExponent_nil, neg_zero, zpow_zero, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-- Kashaev's invariant of the unknot, as the closure of the braid on one strand, is `1`. -/
theorem invariant_unknot {N : ℕ} (hN : N ≠ 0) : invariant N 1 [] = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [invariant, oneTangle_one_nil, wordExponent_nil, neg_zero, zpow_zero, one_mul,
    Matrix.trace_one, Fintype.card_fin]
  field_simp

/-- Kashaev's invariant does not see a positive kink: the closure of `σ₀` on two strands, an
unknot, has invariant `1` for every `N ≥ 1`. -/
theorem invariant_pos_kink (N : ℕ) [NeZero N] : invariant N 2 [(0, true)] = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hs : s N ≠ 0 := exp_ne_zero _
  have h : oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) 2 [(0, true)] =
      (-s N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i l
    rw [oneTangle_two]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true]
    rw [sum_rMatrix_mul_mu, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [invariant, h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have he : wordExponent ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 := rfl
  rw [he, smul_eq_mul, zpow_neg, zpow_one]
  field_simp

/-- Kashaev's invariant vanishes on the closure of the trivial braid on two strands, a split
link of two unknots, for every `N ≥ 2`: the operator `μ_K` has trace zero. -/
theorem invariant_unlink {N : ℕ} (hN : 2 ≤ N) : invariant N 2 [] = 0 := by
  have : NeZero N := ⟨by omega⟩
  have h : oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) 2 [] = 0 := by
    ext i l
    rw [oneTangle_two]
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq, mu_apply,
      Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro j' _
    by_cases h1 : j' = j + 1
    · have h2 : j ≠ j' := by
        intro h3
        rw [← h3] at h1
        have h4 := congrArg Fin.val h1
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at h4
        have hj := j.2
        rcases Nat.lt_or_ge ((j : ℕ) + 1) N with h5 | h5
        · rw [Nat.mod_eq_of_lt h5] at h4
          omega
        · have h6 : (j : ℕ) + 1 = N := by omega
          rw [h6, Nat.mod_self] at h4
          omega
      simp [h2]
    · simp [h1]
  rw [invariant, h]
  simp

/-- Kashaev's invariant for `N = 2` in terms of the integer matrices `rTwo`, `rTwoInv` and the
permutation matrix `shiftTwo`. -/
theorem invariant_two_eq (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    invariant 2 m w = (-I) ^ (-wordExponent w) * 2⁻¹ *
      ((-I) ^ (m - 1) * ((oneTangle rTwo rTwoInv shiftTwo m w).trace : ℤ)) := by
  rw [invariant, rMatrix_two_inv_eq_map, rMatrix_two_eq_map, mu_two_eq, oneTangle_smul,
    oneTangle_map, Matrix.trace_smul, s_two_eq_I]
  congr 1
  rw [smul_eq_mul]
  congr 1
  simp [Matrix.trace, Matrix.map_apply]

/-- A negative kink for `N = 2`: the closure of `σ₀⁻¹` on two strands, an unknot, has
invariant `1`. -/
theorem invariant_two_neg_kink : invariant 2 2 [(0, false)] = 1 := by
  rw [invariant_two_eq, oneTangle_rTwo_neg_kink]
  simp [wordExponent, Matrix.trace]
  linear_combination (-1 : ℂ) * I_mul_I

/-- For `N = 2` the trefoil, the closure of `σ₀³`, has Kashaev invariant `-3`: the value of its
Jones polynomial `q + q³ - q⁴` at `q = -1`. -/
theorem invariant_two_trefoil : invariant 2 2 [(0, true), (0, true), (0, true)] = -3 := by
  rw [invariant_two_eq, oneTangle_rTwo_trefoil]
  simp [wordExponent, Matrix.trace]
  have h3 : (-I) ^ 3 = I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, I_sq]
    ring
  rw [h3]
  field_simp
  norm_num

/-- For `N = 2` the mirror image of the trefoil, the closure of `σ₀⁻³`, has Kashaev invariant
`-3` as well. -/
theorem invariant_two_trefoil_mirror :
    invariant 2 2 [(0, false), (0, false), (0, false)] = -3 := by
  rw [invariant_two_eq, oneTangle_rTwo_trefoil_mirror]
  simp [wordExponent, Matrix.trace]
  have h3 : (-I) ^ 3 = I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, I_sq]
    ring
  rw [h3]
  linear_combination (3 : ℂ) * I_mul_I

/-- For `N = 2` the figure-eight knot, the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, has Kashaev invariant
`5`: the value of its Jones polynomial `q² - q + 1 - q⁻¹ + q⁻²` at `q = -1`. -/
theorem invariant_two_figureEight :
    invariant 2 3 [(0, true), (1, false), (0, true), (1, false)] = 5 := by
  rw [invariant_two_eq, oneTangle_rTwo_figureEight]
  simp [wordExponent, Matrix.trace]
  norm_num

/-- For `N = 2` the closure of `σ₀ σ₁` on three strands, an unknot, has Kashaev invariant
`1`. -/
theorem invariant_two_three_unknot : invariant 2 3 [(0, true), (1, true)] = 1 := by
  rw [invariant_two_eq, oneTangle_rTwo_three_unknot]
  simp [wordExponent, Matrix.trace]

/-- For `N = 2` the invariant respects the braid relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` inside any
word on three strands. -/
theorem invariant_two_braid_relation (u v : List (Fin (3 - 1) × Bool)) :
    invariant 2 3 (u ++ [(0, true), (1, true), (0, true)] ++ v) =
      invariant 2 3 (u ++ [(1, true), (0, true), (1, true)] ++ v) := by
  have h : ∀ w w' : List (Fin (3 - 1) × Bool),
      wordMatrix rTwo rTwoInv 3 w = wordMatrix rTwo rTwoInv 3 w' →
      wordExponent w = wordExponent w' → invariant 2 3 w = invariant 2 3 w' := by
    intro w w' h1 h2
    rw [invariant_two_eq, invariant_two_eq, h2]
    have : oneTangle rTwo rTwoInv shiftTwo 3 w = oneTangle rTwo rTwoInv shiftTwo 3 w' := by
      ext i l
      simp only [oneTangle, h1]
    rw [this]
  apply h
  · rw [wordMatrix_append, wordMatrix_append, wordMatrix_append, wordMatrix_append,
      wordMatrix_rTwo_braid]
  · simp only [wordExponent_append]
    rfl

/-- When the operator left by closing all strands but the first is a scalar `c`, the invariant
is `(-s)^{-e} c`, with `e` the exponent sum of the word: dividing the trace by `N` reads off
that scalar. -/
theorem invariant_eq_of_oneTangle_eq_smul {N : ℕ} (hN : N ≠ 0) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) (c : ℂ)
    (h : oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w = c • (1 : Matrix (Fin N) (Fin N) ℂ)) :
    invariant N m w = (-s N) ^ (-wordExponent w) * c := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [invariant, h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- For `N = 2` the operator left by the trefoil word `σ₀³`, with the second strand closed
through `μ_K`, is the scalar `-3i`. -/
theorem oneTangle_two_trefoil :
    oneTangle (rMatrix 2) (rMatrix 2)⁻¹ (mu 2) 2 [(0, true), (0, true), (0, true)] =
      (-3 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [rMatrix_two_inv_eq_map, rMatrix_two_eq_map, mu_two_eq, oneTangle_smul, oneTangle_map,
    oneTangle_rTwo_trefoil, s_two_eq_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring

/-- The number `exp (-2πi / 8)` has fourth power `-1`. -/
theorem exp_neg_quarter_pow_four :
    exp (-(2 * Real.pi * I / (2 : ℕ) / 4)) ^ 4 = -1 := by
  rw [← exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * -(2 * Real.pi * I / (2 : ℕ) / 4) = -(Real.pi * I) := by
    push_cast
    ring
  rw [this, exp_neg, exp_pi_mul_I]
  norm_num

/-- For `N = 2` Kashaev's invariant of the trefoil word `σ₀³` is the value of the coloured
Jones polynomial of that word at `q = exp (-2πi/2)`, that is, at `T = exp (-2πi/8)`. -/
theorem invariant_two_trefoil_eq_coloredJones :
    invariant 2 2 [(0, true), (0, true), (0, true)] =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * Real.pi * I / (2 : ℕ) / 4))) (exp_ne_zero _))
        (ColoredJones.normalized 2 2 [(0, true), (0, true), (0, true)]) := by
  have h4 := exp_neg_quarter_pow_four
  rw [invariant_two_trefoil, ColoredJones.normalized_trefoil]
  simp only [map_add, map_sub, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  rw [show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) from rfl, show (16 : ℤ) = ((4 * 4 : ℕ) : ℤ) from rfl,
    show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, zpow_natCast, pow_mul,
    pow_mul, h4]
  norm_num

/-- The same for the mirror image of the trefoil, the closure of `σ₀⁻³`. -/
theorem invariant_two_trefoil_mirror_eq_coloredJones :
    invariant 2 2 [(0, false), (0, false), (0, false)] =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * Real.pi * I / (2 : ℕ) / 4))) (exp_ne_zero _))
        (ColoredJones.normalized 2 2 [(0, false), (0, false), (0, false)]) := by
  have h4 := exp_neg_quarter_pow_four
  rw [invariant_two_trefoil_mirror, ColoredJones.normalized_trefoil_mirror]
  simp only [map_add, map_sub, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  rw [show (-12 : ℤ) = -((4 * 3 : ℕ) : ℤ) from rfl, show (-16 : ℤ) = -((4 * 4 : ℕ) : ℤ) from rfl,
    show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast, zpow_natCast, pow_mul, pow_mul, h4]
  norm_num

/-- For `N = 3` the cube of `s` is `-1`. -/
theorem s_three_pow_three : s 3 ^ 3 = -1 := by
  rw [s, ← exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (Real.pi * I / (3 : ℕ)) = Real.pi * I := by
    push_cast
    ring
  rw [this, exp_pi_mul_I]

/-- For `N = 3` one has `-s = q² = -1 - q`. -/
theorem neg_s_three : -s 3 = -1 - s 3 ^ 2 := by
  linear_combination s_three_sq_add - s 3 * s_three_pow_three

/-- For `N = 3` the operator `μ_K` is the image of the matrix `muThree` over `ℤ[ω]`. -/
theorem mu_three_eq_map : mu 3 = muThree.map (eisensteinHom (s 3 ^ 2) s_three_sq_add) := by
  ext i j
  simp only [mu, muThree, Matrix.map_apply]
  split_ifs
  · rw [neg_s_three, eisensteinHom_apply]
    push_cast
    ring
  · rw [map_zero]

/-- Kashaev's invariant for `N = 3` in terms of the matrices `rThree`, `rThreeInv` and `muThree`
over `ℤ[ω]`. -/
theorem invariant_three_eq (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    invariant 3 m w = (-s 3) ^ (-wordExponent w) * 3⁻¹ *
      eisensteinHom (s 3 ^ 2) s_three_sq_add (oneTangle rThree rThreeInv muThree m w).trace := by
  rw [invariant, rMatrix_three_inv_eq_map, rMatrix_three_eq_map, mu_three_eq_map, oneTangle_map]
  congr 1
  simp [Matrix.trace, Matrix.map_apply]

/-- For `N = 3` the number `-s` is a cube root of unity. -/
theorem neg_s_three_pow_three : (-s 3) ^ 3 = 1 := by
  rw [neg_pow, s_three_pow_three]
  norm_num

/-- For `N = 3` the trefoil, the closure of `σ₀³`, has Kashaev invariant `1 + 6q`, where
`q = exp (2πi/3)`. -/
theorem invariant_three_trefoil :
    invariant 3 2 [(0, true), (0, true), (0, true)] = 1 + 6 * s 3 ^ 2 := by
  rw [invariant_three_eq, oneTangle_rThree_trefoil]
  simp [wordExponent, Matrix.trace, eisensteinHom_apply]
  rw [neg_s_three_pow_three]
  ring

/-- For `N = 3` the mirror image of the trefoil, the closure of `σ₀⁻³`, has Kashaev invariant
`-5 - 6q = 1 + 6q²`, the complex conjugate of the invariant of the trefoil. -/
theorem invariant_three_trefoil_mirror :
    invariant 3 2 [(0, false), (0, false), (0, false)] = -5 - 6 * s 3 ^ 2 := by
  rw [invariant_three_eq, oneTangle_rThree_trefoil_mirror]
  simp [wordExponent, Matrix.trace, eisensteinHom_apply]
  rw [neg_s_three_pow_three]
  ring

/-- For `N = 3` the figure-eight knot, the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, has Kashaev invariant
`13 = 1 + |1 - q|² + |(1 - q)(1 - q²)|²`. -/
theorem invariant_three_figureEight :
    invariant 3 3 [(0, true), (1, false), (0, true), (1, false)] = 13 := by
  rw [invariant_three_eq, oneTangle_rThree_figureEight]
  simp [wordExponent, Matrix.trace, eisensteinHom_apply]
  norm_num

/-- A negative kink for `N = 3`: the closure of `σ₀⁻¹` on two strands, an unknot, has invariant
`1`. -/
theorem invariant_three_neg_kink : invariant 3 2 [(0, false)] = 1 := by
  rw [invariant_three_eq, oneTangle_rThree_neg_kink]
  simp [wordExponent, Matrix.trace, eisensteinHom_apply]
  linear_combination (-1 : ℂ) * s_three_pow_three

/-- The partial trace identity for the inverse, `∑_j (R_K⁻¹ (1 ⊗ μ_K))^{ij}_{kj} = (-s)⁻¹ δ_{ik}`,
for `N = 2`. -/
theorem sum_rMatrix_two_inv_mul_mu (i k : Fin 2) :
    ∑ j, ∑ j', (rMatrix 2)⁻¹ (i, j) (k, j') * mu 2 j' j = if i = k then (-s 2)⁻¹ else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (sum_rTwoInv_mul_shiftTwo i k)
  simp only [rMatrix_two_inv_eq_map, mu_two_eq, Matrix.map_apply, Matrix.smul_apply,
    Int.coe_castRingHom, smul_eq_mul, s_two_eq_I]
  push_cast at h
  have e : ∀ x y : Fin 2, (rTwoInv (i, x) (k, y) : ℂ) * (-I * (shiftTwo y x : ℂ)) =
      -I * ((rTwoInv (i, x) (k, y) : ℂ) * (shiftTwo y x : ℂ)) := fun x y => by ring
  simp only [e, ← Finset.mul_sum, h]
  split_ifs
  · rw [inv_neg, inv_I]
    ring
  · rw [mul_zero]

/-- The partial trace identity for the inverse, `∑_j (R_K⁻¹ (1 ⊗ μ_K))^{ij}_{kj} = (-s)⁻¹ δ_{ik}`,
for `N = 3`. -/
theorem sum_rMatrix_three_inv_mul_mu (i k : Fin 3) :
    ∑ j, ∑ j', (rMatrix 3)⁻¹ (i, j) (k, j') * mu 3 j' j = if i = k then (-s 3)⁻¹ else 0 := by
  have h := congrArg (eisensteinHom (s 3 ^ 2) s_three_sq_add) (sum_rThreeInv_mul_muThree i k)
  simp only [rMatrix_three_inv_eq_map, mu_three_eq_map, Matrix.map_apply]
  simp only [map_sum, map_mul] at h
  rw [h]
  split_ifs
  · rw [neg_s_three]
    symm
    apply inv_eq_of_mul_eq_one_left
    simp only [eisensteinHom_apply]
    push_cast
    linear_combination -s_three_sq_add
  · rw [map_zero]

/-- The number `exp (-2πi / 12)` has fourth power `q⁻¹`, where `q = exp (2πi / 3)`. -/
theorem exp_neg_twelfth_pow_four :
    exp (-(2 * Real.pi * I / (3 : ℕ) / 4)) ^ 4 = (s 3 ^ 2)⁻¹ := by
  rw [s_sq_eq_exp, ← exp_nat_mul, ← exp_neg]
  congr 1
  push_cast
  ring

/-- For `N = 3` Kashaev's invariant of the trefoil word `σ₀³` is the value of the coloured
Jones polynomial of that word at `q = exp (-2πi/3)`, that is, at `T = exp (-2πi/12)`; the value
at `q = exp (2πi/3)` is its complex conjugate, a different number. -/
theorem invariant_three_trefoil_eq_coloredJones :
    invariant 3 2 [(0, true), (0, true), (0, true)] =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * Real.pi * I / (3 : ℕ) / 4))) (exp_ne_zero _))
        (ColoredJones.normalized 3 2 [(0, true), (0, true), (0, true)]) := by
  have h4 := exp_neg_twelfth_pow_four
  have h1 := s_three_sq_add
  have hinv : (s 3 ^ 2)⁻¹ = -1 - s 3 ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -h1)
  rw [invariant_three_trefoil, ColoredJones.normalized_three_trefoil]
  simp only [map_add, map_sub, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  rw [show (8 : ℤ) = ((4 * 2 : ℕ) : ℤ) from rfl, show (20 : ℤ) = ((4 * 5 : ℕ) : ℤ) from rfl,
    show (28 : ℤ) = ((4 * 7 : ℕ) : ℤ) from rfl, show (32 : ℤ) = ((4 * 8 : ℕ) : ℤ) from rfl,
    show (36 : ℤ) = ((4 * 9 : ℕ) : ℤ) from rfl, show (40 : ℤ) = ((4 * 10 : ℕ) : ℤ) from rfl,
    show (44 : ℤ) = ((4 * 11 : ℕ) : ℤ) from rfl]
  simp only [zpow_natCast, pow_mul, h4, hinv]
  generalize s 3 ^ 2 = q at h1
  linear_combination (6 * q + 18 * q ^ 2 + 96 * q ^ 3 + 200 * q ^ 4 + 216 * q ^ 5 + 137 * q ^ 6 +
    52 * q ^ 7 + 11 * q ^ 8 + q ^ 9) * h1

section ColoredJones

open Kronecker

/-- **The change of basis carries `μ_K` to the operator `K⁻¹` of the coloured Jones polynomial**
(Murakami–Murakami, Lemma 4.6), for every `N ≥ 1`: `μ_K V_p = V_p μ_J`, where `μ_J` is the
diagonal matrix with the entries `v^{-(N-1-2a)}` at `T = exp (-2πi/(4N))`. -/
theorem mu_mul_siteGauge {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    mu N * siteGauge (zeta N) N p =
      siteGauge (zeta N) N p *
        (Matrix.diagonal fun a : Fin N =>
          (LaurentPolynomial.T (-(2 * ((N : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)))) :
            LaurentPolynomial ℤ)).map (evalAt (zeta N)) := by
  have h2N := pow_two_mul_eq_neg_one (isPrimitiveRoot_zeta hN) hN
  have hs : s N = ((zeta N : ℂˣ) : ℂ) ^ (-2 : ℤ) := (zeta_zpow_neg_two N).symm
  rw [shift_mul_siteGauge (isPrimitiveRoot_zeta hN) hN (-s N) (mu N) (fun x y => rfl) p,
    Matrix.diagonal_map (map_zero _)]
  congr 2
  funext a
  rw [evalAt_T, hs,
    show -(2 * ((N : ℤ) - 1 - 2 * ((a : ℕ) : ℤ))) =
      -(2 * (N : ℤ)) + (-2 + 4 * (((a : ℕ) : ℤ) + 1)) by ring,
    zpow_neg_two_mul_natCast_add h2N, zpow_add₀ (zeta N).ne_zero]
  ring

/-- **The operator left by closing all strands but the first is a scalar, and the scalar is a
value of the coloured Jones polynomial**, for every `N ≥ 1` and every braid word on at least one
strand: it is `(-s)^e J`, where `e` is the exponent sum of the word and `J` is the value of the
normalised coloured Jones polynomial of colour `N` at `T = exp (-2πi/(4N))`. -/
theorem oneTangle_eq_smul {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      ((-s N) ^ wordExponent w * evalAt (zeta N) (ColoredJones.normalized N m w)) •
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hz := isPrimitiveRoot_zeta hN
  have h2N := pow_two_mul_eq_neg_one hz hN
  have hs : s N = ((zeta N : ℂˣ) : ℂ) ^ (-2 : ℤ) := (zeta_zpow_neg_two N).symm
  set V : Fin m → Matrix (Fin N) (Fin N) ℂ := fun j => siteGauge (zeta N) N j with hV
  set V' : Fin m → Matrix (Fin N) (Fin N) ℂ := fun j => siteGaugeInv (zeta N) N j with hV'
  set u : ℂˣ := zeta N ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)) with hu
  have hW : wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w * siteTensor V =
      siteTensor V * wordMatrix ((u : ℂ) • (ColoredJones.rPlus N).map (evalAt (zeta N)))
        (((u⁻¹ : ℂˣ) : ℂ) • (ColoredJones.rMinus N).map (evalAt (zeta N))) m w := by
    rw [wordMatrix_units_smul, wordMatrix_map, Matrix.mul_smul,
      wordMatrix_rMatrix_mul_siteTensor hN m w, hu, ← zpow_mul, Units.val_zpow_eq_zpow_val]
    rfl
  have hT := oneTangle_mul_gauge hm (rMatrix N) (rMatrix N)⁻¹
    ((u : ℂ) • (ColoredJones.rPlus N).map (evalAt (zeta N)))
    (((u⁻¹ : ℂˣ) : ℂ) • (ColoredJones.rMinus N).map (evalAt (zeta N))) (mu N)
    ((Matrix.diagonal fun a : Fin N =>
      (LaurentPolynomial.T (-(2 * ((N : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)))) :
        LaurentPolynomial ℤ)).map (evalAt (zeta N))) V V'
    (fun j => siteGauge_mul_siteGaugeInv hz hN j) (fun j => mu_mul_siteGauge hN j) w hW
  rw [oneTangle_units_smul, oneTangle_map,
    ColoredJones.oneTangle_eq_smul_one N m (by omega) (by omega) w,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, Matrix.mul_smul, mul_one, smul_smul] at hT
  have hc : ((u ^ wordExponent w : ℂˣ) : ℂ) *
      evalAt (zeta N) (LaurentPolynomial.T (-(((N : ℤ) ^ 2 - 1) * ColoredJones.wordExponent w)) *
        ColoredJones.normalized N m w) =
      (-s N) ^ wordExponent w * evalAt (zeta N) (ColoredJones.normalized N m w) := by
    have he : ColoredJones.wordExponent w = wordExponent w := rfl
    have hneg : -s N = ((zeta N : ℂˣ) : ℂ) ^ (-(2 * (N : ℤ)) + -2) := by
      rw [zpow_neg_two_mul_natCast_add h2N, hs]
    rw [map_mul, evalAt_T, he, hneg, hu, ← zpow_mul, Units.val_zpow_eq_zpow_val, ← zpow_mul,
      ← mul_assoc, ← zpow_add₀ (zeta N).ne_zero]
    congr 2
    ring
  rw [hc] at hT
  have hfin := congrArg (· * V' ⟨0, hm⟩) hT
  simp only [mul_assoc, Matrix.smul_mul] at hfin
  rw [show V ⟨0, hm⟩ * V' ⟨0, hm⟩ = 1 from siteGauge_mul_siteGaugeInv hz hN _, mul_one] at hfin
  exact hfin

/-- **Kashaev's invariant is a value of the coloured Jones polynomial** (Murakami–Murakami,
Theorem 4.9), for every `N ≥ 1` and every braid word on at least one strand: `⟨L⟩_N` is the
value of the normalised coloured Jones polynomial of colour `N` at `T = exp (-2πi/(4N))`, that
is, at `q = T⁻⁴ = exp (2πi/N)` in the variable of the source. -/
theorem invariant_eq_coloredJones {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    invariant N m w =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _))
        (ColoredJones.normalized N m w) := by
  have hs0 : -s N ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)
  rw [invariant_eq_of_oneTangle_eq_smul hN m w _ (oneTangle_eq_smul hN hm w), ← mul_assoc,
    ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, one_mul]
  rfl

/-- **The absolute value of Kashaev's invariant is the absolute value of the coloured Jones
polynomial at `T = exp (2πi/(4N))`**, the root of unity with the other sign: the two values are
complex conjugates. -/
theorem norm_invariant_eq {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    ‖invariant N m w‖ =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (2 * Real.pi * I / N / 4)) (exp_ne_zero _))
        (ColoredJones.normalized N m w)‖ := by
  rw [invariant_eq_coloredJones hN hm w, ColoredJones.norm_eval₂_exp_neg]

/-- **The operator left by closing all strands but the first is `(-s)^e ⟨L⟩_N` times the
identity**, for every `N ≥ 1` and every braid word on at least one strand, `e` its exponent sum:
the scalar that the definition reads off at one entry is the scalar of the whole operator, so
the choice of the entry is harmless, and `⟨L⟩_N` is the number with
`∑_{j₂ … j_m} (b (1 ⊗ μ_K ⊗ ⋯ ⊗ μ_K))^{i j₂ … j_m}_{l j₂ … j_m} = (-s)^e ⟨L⟩_N δ_{il}`. -/
theorem oneTangle_eq_invariant_smul {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      ((-s N) ^ wordExponent w * invariant N m w) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [oneTangle_eq_smul hN hm w, invariant_eq_coloredJones hN hm w]
  rfl

/-- **Kashaev's invariant of a braid word depends only on the braid**, for every `N ≥ 1`. -/
theorem invariant_congr {N : ℕ} (hN : N ≠ 0) {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    invariant N m w = invariant N m w' := by
  have he : wordExponent w = wordExponent w' := ColoredJones.wordExponent_congr h
  have ho : oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w' := by
    ext i l
    simp only [oneTangle, wordMatrix_rMatrix_congr hN h]
  rw [invariant, invariant, he, ho]

/-- **Kashaev's invariant is a Markov function**, for every `N ≥ 1`: braid words whose braids
are Markov equivalent, on any numbers of strands, have the same invariant.  So it depends only
on the closure of the braid. -/
theorem invariant_eq_of_markovEquiv {N : ℕ} (hN : N ≠ 0) {m m' : ℕ}
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    invariant N m w = invariant N m' w' := by
  have h0 := ColoredJones.fst_eq_zero_iff_of_markovEquiv h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hm' : m' = 0 := h0.mp rfl
    subst hm'
    have : IsEmpty (Fin (0 - 1) × Bool) := ⟨fun x => Fin.elim0 x.1⟩
    rw [Subsingleton.elim w w']
  · have hm' : 0 < m' := Nat.pos_of_ne_zero fun e => by
      have := h0.mpr e
      simp at this
      omega
    rw [invariant_eq_coloredJones hN hm, invariant_eq_coloredJones hN hm',
      ColoredJones.normalized_eq_of_markovEquiv N w w' h]

/-- A negative kink, for every `N ≥ 1`: the closure of `σ₀⁻¹` on two strands, an unknot, has
Kashaev invariant `1`. -/
theorem invariant_neg_kink {N : ℕ} (hN : N ≠ 0) : invariant N 2 [(0, false)] = 1 := by
  rw [invariant_eq_coloredJones hN (by norm_num),
    show ColoredJones.normalized N 2 [(0, false)] = ColoredJones.normalized N 1 [] from
      ColoredJones.normalized_stabWord N 0 [] false,
    ColoredJones.normalized_unknot N (Nat.pos_of_ne_zero hN), map_one]

/-- **The partial trace identity for the inverse**
`∑_j (R_K⁻¹ (1 ⊗ μ_K))^{ij}_{kj} = (-s)⁻¹ δ_{ik}` (Murakami–Murakami, Lemma 4.7), for every
`N ≥ 1`. -/
theorem sum_rMatrix_inv_mul_mu {N : ℕ} (hN : N ≠ 0) (i k : Fin N) :
    ∑ j, ∑ j', (rMatrix N)⁻¹ (i, j) (k, j') * mu N j' j = if i = k then (-s N)⁻¹ else 0 := by
  have h := congrFun (congrFun (oneTangle_eq_smul hN (by norm_num : 0 < 2) [(0, false)]) i) k
  rw [oneTangle_two,
    show ColoredJones.normalized N 2 [(0, false)] = ColoredJones.normalized N 1 [] from
      ColoredJones.normalized_stabWord N 0 [] false,
    ColoredJones.normalized_unknot N (Nat.pos_of_ne_zero hN), map_one, mul_one] at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_false, mul_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero] at h
  rw [h]
  simp [wordExponent]

/-- The trace of `μ_K` vanishes for `N ≥ 2`: its nonzero entries are off the diagonal. -/
theorem trace_mu {N : ℕ} (hN : 2 ≤ N) : (mu N).trace = 0 := by
  unfold Matrix.trace
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := i.2
  rw [Matrix.diag_apply, mu, if_neg]
  intro h
  by_cases h1 : (i : ℕ) + 1 < N
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  · have h2 : (i : ℕ) + 1 = N := by omega
    rw [h2, Nat.mod_self] at h
    omega

/-- **The full trace is the trace of `μ_K` times the invariant**: for every `N ≥ 1` and every
braid word on at least one strand, `Sp₁(μ_K) ⟨L⟩_N = T_{S_K}(ξ)`, where
`T_{S_K}(ξ) = (-s)^{-w(ξ)} Tr (b(ξ) μ_K^{⊗n})` is the invariant of the enhanced Yang–Baxter
operator `(R_K, μ_K, -s, 1)` with all strands closed. -/
theorem trace_mu_mul_invariant {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    (mu N).trace * invariant N m w =
      (-s N) ^ (-wordExponent w) *
        (wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w *
          Matrix.of fun a b : Fin m → Fin N => ∏ j, mu N (a j) (b j)).trace := by
  have hs0 : -s N ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)
  have h := trace_oneTangle_mul hm (rMatrix N) (rMatrix N)⁻¹ (mu N) (mu N) w
  rw [oneTangle_eq_invariant_smul hN hm w, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul] at h
  have e : (siteTensor fun j : Fin m => if j.val = 0 then mu N else mu N) =
      Matrix.of fun a b : Fin m → Fin N => ∏ j, mu N (a j) (b j) := by
    ext a b
    simp [siteTensor]
  rw [e] at h
  rw [← h, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, one_mul,
    mul_comm]

/-- **With all strands closed the invariant of Kashaev's enhanced Yang–Baxter operator vanishes
identically**, for every `N ≥ 2`: `Tr (b(ξ) μ_K^{⊗n}) = 0` for every braid word on at least one
strand.  This is why one strand is left open in the definition. -/
theorem trace_wordMatrix_mul_mu {N : ℕ} (hN : 2 ≤ N) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    (wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w *
      Matrix.of fun a b : Fin m → Fin N => ∏ j, mu N (a j) (b j)).trace = 0 := by
  have hs0 : -s N ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)
  have h := trace_mu_mul_invariant (by omega : N ≠ 0) hm w
  rw [trace_mu hN, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (zpow_ne_zero _ hs0)

end ColoredJones

end Kashaev
