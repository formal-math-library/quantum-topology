import Canon.ColoredJones.FramedNormalized
import Canon.Lemmas.ColoredJones.FramedNormalized
import Canon.Lemmas.ColoredJones.FramedNormalizedHolonomic
import Canon.Lemmas.ColoredJones.FramedNormalizedTrefoil
import Canon.ColoredJones.Braid.Sanity

/-!
# Tests for `ColoredJones.framedNormalized`

* The division: on at least one strand the quotient times the polynomial of the unknot is the
  polynomial of the closed braid, for every colour; for a colour `N ≥ 1` the quotient is the
  only such polynomial, so that nothing is chosen; the quotient is the state sum of the word
  with its first strand cut open.
* The other polynomials of a braid word: the framed polynomial `ColoredJones.framed` is `[N]`
  times the quotient, and the polynomial `ColoredJones.normalized`, from which the framing has
  been taken off, is the quotient times the power of `T` for the writhe of the closed braid;
  for a word with exponent sum `0` the two agree.
* Values: the unknot with the framing `0`; the trivial representation; a positive and a negative
  kink for every colour; the unlink, the Hopf link and the two trefoils for `N = 2`; the
  figure-eight knot with the framing `0`, whose value is its Jones polynomial.
* The example of the source's introduction: the trefoil with the framing `0`, a closed braid on
  five strands, for every colour, as the single sum printed there, and its mirror image.
* The colour `2`: the skein relation of the Jones polynomial with the framing kept, for all
  words.
* The colour as a variable: the quotient is a `q`-holonomic function of the colour.
* Knots with the framing `0`: the value lies in `ℤ[q, q⁻¹]`; this fails for the unknot with the
  framing `1`.
* The value depends on the framing: a kink changes it, and a stabilisation multiplies it by the
  factor of a kink; it is invariant under conjugation and depends only on the braid.
* The colour `0`, the words on no strand, and the evaluation at a root of unity.

In these tests a letter `(i, true)`, on which the source's operator `B₊` acts, is read as a
positive crossing.  Then the exponent sum of a word is the writhe of its closed braid, the closed
braid `σ₀³` is the right-handed trefoil, and `T⁴` is the variable `t` of Jones.
-/

namespace ColoredJones

open LaurentPolynomial

open scoped Manifold

/-! ### State sums for the colour `2`

The values of `ColoredJones.normalized` from which the values for `N = 2` below are read off. -/

/-- The sixteen entries of the braiding operator `B₊` for `N = 2`. -/
private theorem rPlus_two_table (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The sixteen entries of the inverse braiding operator `B₋` for `N = 2`. -/
private theorem rMinus_two_table (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- A sum over the states of two strands. -/
private theorem sum_two_strands {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ k, f k = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p => ![p.1, p.2], fun k => (k 0, k 1), fun _ => rfl,
      fun k => by funext i; fin_cases i <;> rfl⟩
  calc ∑ k, f k = ∑ p : Fin 2 × Fin 2, f ![p.1, p.2] := (e.sum_comp f).symm
    _ = _ := by simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

/-- A sum over the states of three strands. -/
private theorem sum_three_strands {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    ∑ k, f k = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    ⟨fun p => ![p.1, p.2.1, p.2.2], fun k => (k 0, k 1, k 2), fun _ => rfl,
      fun k => by funext i; fin_cases i <;> rfl⟩
  calc ∑ k, f k = ∑ p : Fin 2 × Fin 2 × Fin 2, f ![p.1, p.2.1, p.2.2] := (e.sum_comp f).symm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The positive Hopf link, the closure of `σ₀²`, for `N = 2`. -/
private theorem normalized_hopf : normalized 2 2 [(0, true), (0, true)] = T 2 + T 10 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_two_strands]
  simp only [rPlus_two_table, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The right-handed trefoil, the closure of `σ₀³`, for `N = 2`. -/
private theorem normalized_trefoil :
    normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_two_strands]
  simp only [rPlus_two_table, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The left-handed trefoil, the closure of `σ₀⁻³`, for `N = 2`. -/
private theorem normalized_trefoil_mirror :
    normalized 2 2 [(0, false), (0, false), (0, false)] = T (-4) + T (-12) - T (-16) := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_two_strands]
  simp only [rMinus_two_table, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

set_option maxHeartbeats 1000000 in
-- up to sixty-four entries are compared one by one
/-- The entries of the operator of `σ₀` on three strands. -/
private theorem braidMatrix_three_first (a b c p q r : Fin 2) :
    braidMatrix 2 3 [(0, true)] ![a, b, c] ![p, q, r] =
      if c = r then rPlus 2 (a, b) (p, q) else 0 := by
  first
    | (simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, Fin.forall_fin_succ]
       done)
    | (simp [braidMatrix, YangBaxter.wordMatrix]
       fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases p <;> fin_cases q <;>
         fin_cases r <;> first | rfl | simp (decide := true) [YangBaxter.letterMatrix])

set_option maxHeartbeats 1000000 in
-- up to sixty-four entries are compared one by one
/-- The entries of the operator of `σ₁⁻¹` on three strands. -/
private theorem braidMatrix_three_second (a b c p q r : Fin 2) :
    braidMatrix 2 3 [(1, false)] ![a, b, c] ![p, q, r] =
      if a = p then rMinus 2 (b, c) (q, r) else 0 := by
  first
    | (simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, Fin.forall_fin_succ]
       done)
    | (simp [braidMatrix, YangBaxter.wordMatrix]
       fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases p <;> fin_cases q <;>
         fin_cases r <;> first | rfl | simp (decide := true) [YangBaxter.letterMatrix])

/-- The entries of the operator of `σ₀ σ₁⁻¹` on three strands. -/
private theorem braidMatrix_three_mul (a b c p q r : Fin 2) :
    (braidMatrix 2 3 [(0, true)] * braidMatrix 2 3 [(1, false)]) ![a, b, c] ![p, q, r] =
      ∑ s : Fin 2, rPlus 2 (a, b) (p, s) * rMinus 2 (s, c) (q, r) := by
  rw [Matrix.mul_apply, sum_three_strands]
  simp only [braidMatrix_three_first, braidMatrix_three_second]
  fin_cases c <;> fin_cases p <;> simp [Fin.sum_univ_two]

/-- The diagonal entries of the operator of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, as sums over the inner states. -/
private noncomputable def figureEightState (a b c : Fin 2) : LaurentPolynomial ℤ :=
  ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
    (∑ s : Fin 2, rPlus 2 (a, b) (p, s) * rMinus 2 (s, c) (q, r)) *
      ∑ s : Fin 2, rPlus 2 (p, q) (a, s) * rMinus 2 (s, r) (b, c)

private theorem braidMatrix_figure_eight (a b c : Fin 2) :
    braidMatrix 2 3 [(0, true), (1, false), (0, true), (1, false)] ![a, b, c] ![a, b, c] =
      figureEightState a b c := by
  have hw : braidMatrix 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      (braidMatrix 2 3 [(0, true)] * braidMatrix 2 3 [(1, false)]) *
        (braidMatrix 2 3 [(0, true)] * braidMatrix 2 3 [(1, false)]) := by
    simp [braidMatrix, YangBaxter.wordMatrix, Matrix.mul_assoc]
  rw [hw, Matrix.mul_apply, sum_three_strands]
  simp only [braidMatrix_three_mul, figureEightState]

set_option maxHeartbeats 1000000 in
-- the state sum on three strands is written out
/-- The figure-eight knot, the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, for `N = 2`. -/
private theorem normalized_figure_eight :
    normalized 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      T 8 - T 4 + 1 - T (-4) + T (-8) := by
  first
    | rw [normalized_eq_brokenTrace 2 (by decide : (3 : ℕ) ≠ 0), brokenTrace]
    | rw [normalized_eq_brokenTrace 2 two_ne_zero, brokenTrace]
  simp only [sum_three_strands, Fin.sum_univ_two, braidMatrix_figure_eight]
  simp [wordExponent, Fin.prod_univ_three, Fin.sum_univ_three, Fin.forall_fin_succ]
  simp only [figureEightState, Fin.sum_univ_two]
  simp only [rPlus_two_table, rMinus_two_table, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-! ### The division -/

/-- **The division is exact.**  On at least one strand and for every colour, the quantum trace
of a word is the quantum trace of the unknot with the framing `0` times the quotient. -/
theorem quantumTrace_eq_unknot_mul_framedNormalized (N : ℕ) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB w (fun _ => N) =
      quantumTraceB (m := 1) [] (fun _ => N) * framedNormalized N m w :=
  (unknot_mul_framedNormalized N hm w).symm

/-- **Nothing is chosen.**  For a colour `N ≥ 1` and a word on at least one strand exactly one
Laurent polynomial has the quantum trace of the word as its product with the quantum trace of
the unknot: the value is this quotient. -/
theorem existsUnique_quotient_of_pos (N : ℕ) (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m)
    (w : List (Fin (m - 1) × Bool)) :
    (∃! P : LaurentPolynomial ℤ,
      quantumTraceB (m := 1) [] (fun _ => N) * P = quantumTraceB w (fun _ => N)) ∧
      ∀ P : LaurentPolynomial ℤ,
        quantumTraceB (m := 1) [] (fun _ => N) * P = quantumTraceB w (fun _ => N) →
        framedNormalized N m w = P :=
  ⟨existsUnique_unknot_mul_eq_quantumTrace hN (by omega) w,
    fun _ hP => framedNormalized_eq_of_unknot_mul_eq hN hP.symm⟩

/-- **The quotient is the polynomial of the braid with a strand cut open.**  On at least one
strand the value is the state sum in which the first strand carries the basis vector `e₀` at
both ends and the other strands are closed up: the sum of the diagonal entries `τ(w)^a_a` over
the labellings `a` with `a₀ = 0`, each with the entry
`v^{-((N - 1)(m - 1) - 2 (a₁ + ⋯ + a_{m-1}))}` of `K⁻¹` on the closed strands only. -/
theorem framedNormalized_eq_brokenSum (N : ℕ) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    framedNormalized N m w =
      ∑ a : Fin m → Fin N,
        if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
          braidMatrix N m w a a *
            T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
        else 0 :=
  framedNormalized_eq_sum_open N hm w

/-! ### The other polynomials of a braid word -/

/-- The framed coloured Jones polynomial `ColoredJones.framed` of a word on at least one strand
is the quantum integer `[N]` times the quotient, for every colour: the value is the framed
polynomial divided by `[N]`. -/
theorem framed_eq_qInt_mul_framedNormalized (N : ℕ) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    framed N m w = QuantumGroup.qInt v N * framedNormalized N m w :=
  (qInt_mul_framedNormalized N hm w).symm

/-- The polynomial `ColoredJones.normalized`, the quotient by `[N]` of the polynomial from which
the framing has been taken off, is the quotient of the framed polynomial times the factor
`T ^ ((N² - 1) e)` of the framing, where `e` is the exponent sum of the word; this holds for
every colour, every number of strands and every word, the values `0` included. -/
theorem normalized_eq_writheFactor_mul_framedNormalized (N m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    normalized N m w = T (((N : ℤ) ^ 2 - 1) * wordExponent w) * framedNormalized N m w :=
  normalized_eq_T_mul_framedNormalized N m w

/-- For a word with exponent sum `0`, whose closed braid has the writhe `0`, the quotient of the
framed polynomial is the polynomial `ColoredJones.normalized`: for a knot with the framing `0`
it is the polynomial `J'` of the knot. -/
theorem framedNormalized_eq_normalized_of_wordExponent_eq_zero (N m : ℕ)
    (w : List (Fin (m - 1) × Bool)) (hw : wordExponent w = 0) :
    framedNormalized N m w = normalized N m w := by
  rw [framedNormalized_eq_T_mul_normalized, hw, mul_zero, neg_zero, T_zero, one_mul]

/-! ### Values -/

/-- The unknot with the framing `0`, the closure of the braid with one strand, has the value
`1`, for every colour. -/
theorem framedNormalized_unknot (N : ℕ) (hN : 1 ≤ N) : framedNormalized N 1 [] = 1 := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_unknot N hN]
  simp [wordExponent]

/-- For the trivial representation, `N = 1`, every braid word has the value `1`, whatever the
framing. -/
theorem framedNormalized_colour_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    framedNormalized 1 m w = 1 := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_one]
  simp

/-- A positive kink: the closure of the generator on two strands, its letter `(0, true)` read
as a positive crossing, is the unknot with the framing `1`, and its value is
`T ^ (-(N² - 1)) = v ^ (-(N² - 1) / 2)`, the inverse of the twist of the representation. -/
theorem framedNormalized_pos_kink (N : ℕ) (hN : 1 ≤ N) :
    framedNormalized N 2 [(0, true)] = T (-((N : ℤ) ^ 2 - 1)) := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_pos_kink N hN]
  simp [wordExponent]

/-- A negative kink: the closure of the inverse of the generator on two strands is the unknot
with the framing `-1`, and its value is `T ^ (N² - 1)`. -/
theorem framedNormalized_neg_kink (N : ℕ) (hN : 1 ≤ N) :
    framedNormalized N 2 [(0, false)] = T ((N : ℤ) ^ 2 - 1) := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_neg_kink N hN]
  simp [wordExponent]

/-- The closure of the empty word on two strands is the unlink of two components with the
framings `0`: for `N = 2` its polynomial `[2]²` divided by `[2]` is `[2] = v + v⁻¹`. -/
theorem framedNormalized_unlink_two : framedNormalized 2 2 [] = T 2 + T (-2) := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_unlink_two]
  simp [wordExponent]

/-- The positive Hopf link with the framings `0`, the closure of `σ₀²` with the framing of its
plane: for `N = 2` the value is `v² + v⁻²`, with no correction by the linking number. -/
theorem framedNormalized_hopf : framedNormalized 2 2 [(0, true), (0, true)] = T 4 + T (-4) := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_hopf]
  simp only [wordExponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cond_true,
    mul_add, ← T_add]
  norm_num
  abel

/-- The right-handed trefoil with the framing `3` of the closed braid `σ₀³`, the word of the
source's Figure 1: for `N = 2` the value is `T⁻⁵ + T³ - T⁷`, and not `T⁴ + T¹² - T¹⁶`, the Jones
polynomial `t + t³ - t⁴` of the knot in the variable `t = T⁴` of Jones. -/
theorem framedNormalized_trefoil :
    framedNormalized 2 2 [(0, true), (0, true), (0, true)] = T (-5) + T 3 - T 7 := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_trefoil]
  simp only [wordExponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cond_true,
    mul_add, mul_sub, ← T_add]
  norm_num

/-- The left-handed trefoil with the framing `-3` of the closed braid `σ₀⁻³`: for `N = 2` the
value is that of the right-handed trefoil with `T` inverted. -/
theorem framedNormalized_trefoil_mirror :
    framedNormalized 2 2 [(0, false), (0, false), (0, false)] = T 5 + T (-3) - T (-7) := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_trefoil_mirror]
  simp only [wordExponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cond_false,
    mul_add, mul_sub, ← T_add]
  norm_num

/-- A knot with the framing `0`: the closed braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands is the
figure-eight knot, and its writhe is `0`.  For `N = 2` the value is the Jones polynomial
`q² - q + 1 - q⁻¹ + q⁻²` of the knot, with `q = T⁴`. -/
theorem framedNormalized_figure_eight :
    framedNormalized 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      T 8 - T 4 + 1 - T (-4) + T (-8) := by
  rw [framedNormalized_eq_normalized_of_wordExponent_eq_zero _ _ _ (by simp [wordExponent]),
    normalized_figure_eight]

/-! ### The example of the source's introduction -/

/-- **The right-handed trefoil with the framing `0`.**  The closed braid `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on
five strands is the closed braid `σ₀³` with three negative kinks: the same knot, with the writhe
`0`.  For every colour `N` the value is the single sum
`q^{N-1} ∑_{k < N} q^{kN} (1 - q^{N-1}) (1 - q^{N-2}) ⋯ (1 - q^{N-k})` with `q = T⁴`, and for
`N = 2` it is `T⁴ + T¹² - T¹⁶`, the Jones polynomial of the knot, which the closed braid `σ₀³`
with its framing `3` does not have. -/
theorem framedNormalized_trefoil_zero_framing (N : ℕ) :
    framedNormalized N 5 [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] =
        T (4 * ((N : ℤ) - 1)) * ∑ k ∈ Finset.range N, T (4 * ((k : ℤ) * N)) *
          ∏ j ∈ Finset.range k, (1 - T (4 * ((N : ℤ) - 1 - j))) ∧
      framedNormalized 2 5 [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] =
        T 4 + T 12 - T 16 := by
  refine ⟨framedNormalized_rightTrefoil_zero_writhe N, ?_⟩
  rw [framedNormalized_rightTrefoil_zero_writhe]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero, mul_add, mul_sub, mul_one, one_mul, zero_add, ← T_add]
  norm_num
  abel

/-- **The example of the source's introduction.**  For a trefoil with the framing `0` the source
prints
`J_K(n) = q^{1/2 - n/2} / (1 - q⁻¹) ∑_{k < n} q^{-kn} (1 - q^{-n}) (1 - q^{1-n}) ⋯ (1 - q^{k-n})`,
where `J_K(n)` is `[n]` on the unknot.  With `q = T⁴` this holds for the closed braid
`σ₀⁻³ σ₁ σ₂ σ₃` on five strands, the mirror image of the closed braid of the last test, and
every colour `n`: the quotient is
`J'_K(n) = q^{1-n} ∑_{k < n} q^{-kn} (1 - q^{1-n}) ⋯ (1 - q^{k-n})`, the product
`(1 - q⁻¹) [n] J'_K(n)` is `q^{1/2 - n/2}` times the printed sum, and `J'_K(2)` is
`q⁻¹ + q⁻³ - q⁻⁴`.  The source prints the formula for its right-hand trefoil: with a letter
`(i, true)` read as a positive crossing it is the formula of the left-handed trefoil in the
variable `q = T⁴` of the operators `B₊` and `B₋`, and that of the right-handed trefoil, the closed
braid of the last test, in the variable `q = T⁻⁴`. -/
theorem framedNormalized_trefoil_mirror_zero_framing (N : ℕ) :
    framedNormalized N 5 [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] =
        T (4 * (1 - (N : ℤ))) * ∑ k ∈ Finset.range N, T (-(4 * ((k : ℤ) * N))) *
          ∏ j ∈ Finset.range k, (1 - T (4 * ((j : ℤ) + 1 - N))) ∧
      (1 - T (-4)) * (quantumTraceB (m := 1) [] (fun _ => N) *
          framedNormalized N 5
            [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)]) =
        T (2 * (1 - (N : ℤ))) * ∑ k ∈ Finset.range N, T (-(4 * ((k : ℤ) * N))) *
          ∏ j ∈ Finset.range (k + 1), (1 - T (4 * ((j : ℤ) - N))) ∧
      framedNormalized 2 5 [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] =
        T (-4) + T (-12) - T (-16) := by
  refine ⟨framedNormalized_leftTrefoil_zero_writhe N,
    one_sub_mul_unknot_mul_framedNormalized_leftTrefoil N, ?_⟩
  rw [framedNormalized_leftTrefoil_zero_writhe]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero, mul_add, mul_sub, mul_one, one_mul, zero_add, ← T_add]
  norm_num
  abel

/-! ### Knots with the framing `0` -/

/-- Integrality: for a braid word with exponent sum `0` whose closure is a knot, a knot with the
framing `0`, the value for every colour `N ≥ 1` lies in `ℤ[q, q⁻¹]`, `q = T⁴`: it is the image
of a Laurent polynomial under `q ↦ T⁴`. -/
theorem framedNormalized_integral_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (hw : wordExponent w = 0)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ J : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) J = framedNormalized N m w := by
  rw [framedNormalized_eq_normalized_of_wordExponent_eq_zero N m w hw]
  exact normalized_integral_of_isClosure w K h N hN

/-- Integrality needs the framing `0`: the value `T⁻³` of the unknot with the framing `1` for
`N = 2` is not the image of a Laurent polynomial under `q ↦ T⁴`. -/
theorem framedNormalized_pos_kink_not_integral :
    ¬ ∃ J : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) J = framedNormalized 2 2 [(0, true)] := by
  rintro ⟨J, hJ⟩
  rw [framedNormalized_pos_kink 2 (by norm_num)] at hJ
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-3)) hJ
  have h2 : (AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) J).coeff (-3) = 0 := by
    change Finsupp.mapDomain (fun k : ℤ => 4 * k) J.coeff (-3) = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    simp only at hk
    omega
  simp only [h2] at h1
  norm_num at h1

/-! ### The colour `2` -/

/-- **The colour `2` is the Jones polynomial with the framing kept.**  For three words on `m`
strands that differ in one letter, a generator `σ_i` (closure `L₊`), its inverse (`L₋`), or no
letter (`L₀`), the values for `N = 2` satisfy `T⁻¹ J'(L₊) - T J'(L₋) = (T⁻² - T²) J'(L₀)`, the
skein relation of the Kauffman bracket in the variable `A = T⁻¹`; it is the skein relation of
the Jones polynomial in `t = T⁴` for `ColoredJones.normalized`, with the factors `T^{∓3}` of
the framing. -/
theorem framedNormalized_two_skein (m : ℕ) (u w : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) :
    T (-1) * framedNormalized 2 m (u ++ (i, true) :: w) -
        T 1 * framedNormalized 2 m (u ++ (i, false) :: w) =
      (T (-2) - T 2) * framedNormalized 2 m (u ++ w) := by
  have h := normalized_two_skein m u w i
  have hep : wordExponent (u ++ (i, true) :: w) = wordExponent (u ++ w) + 1 := by
    simp [wordExponent]; ring
  have hem : wordExponent (u ++ (i, false) :: w) = wordExponent (u ++ w) - 1 := by
    simp [wordExponent]; ring
  rw [normalized_eq_T_mul_framedNormalized, normalized_eq_T_mul_framedNormalized,
    normalized_eq_T_mul_framedNormalized, hep, hem] at h
  have h3 : (T (3 * wordExponent (u ++ w)) : LaurentPolynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : LaurentPolynomial ℤ => p * T (-(3 * wordExponent (u ++ w)))) h0
    simp only [← T_add, add_neg_cancel, T_zero, zero_mul] at this
    exact one_ne_zero this
  apply mul_left_cancel₀ h3
  have e1 : (T (-4) : LaurentPolynomial ℤ) * (T ((((2 : ℕ) : ℤ) ^ 2 - 1) *
      (wordExponent (u ++ w) + 1)) * framedNormalized 2 m (u ++ (i, true) :: w)) =
      T (3 * wordExponent (u ++ w)) * (T (-1) * framedNormalized 2 m (u ++ (i, true) :: w)) := by
    rw [← mul_assoc, ← mul_assoc, ← T_add, ← T_add]; congr 2; push_cast; ring
  have e2 : (T 4 : LaurentPolynomial ℤ) * (T ((((2 : ℕ) : ℤ) ^ 2 - 1) *
      (wordExponent (u ++ w) - 1)) * framedNormalized 2 m (u ++ (i, false) :: w)) =
      T (3 * wordExponent (u ++ w)) * (T 1 * framedNormalized 2 m (u ++ (i, false) :: w)) := by
    rw [← mul_assoc, ← mul_assoc, ← T_add, ← T_add]; congr 2; push_cast; ring
  have e3 : (T (-2) - T 2 : LaurentPolynomial ℤ) * (T ((((2 : ℕ) : ℤ) ^ 2 - 1) *
      wordExponent (u ++ w)) * framedNormalized 2 m (u ++ w)) =
      T (3 * wordExponent (u ++ w)) * ((T (-2) - T 2) * framedNormalized 2 m (u ++ w)) := by
    have : ((((2 : ℕ) : ℤ) ^ 2 - 1) * wordExponent (u ++ w)) = 3 * wordExponent (u ++ w) := by
      push_cast; ring
    rw [this]; ring
  rw [e1, e2, e3, ← mul_sub] at h
  exact h

/-! ### The colour as a variable -/

/-- **The quotient is `q`-holonomic in the colour.**  For a braid word on at least one strand,
the quotient of the framed polynomial by the polynomial of the unknot, as a function of the
colour `N` of the strands, with its values read in a commutative algebra `R` over `ℤ[q, q⁻¹]`
with a fourth root `s` of `q` and `T` sent to `s⁻¹`, is a `q`-holonomic function of one
variable, as the quantum trace is. -/
theorem isQHolonomic_framedNormalized_colour {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n : Unit → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹ (framedNormalized (n ()) m w) :=
  isQHolonomic_framedNormalized s hs hm w

/-! ### Dependence on the framing, invariance -/

/-- The value depends on the framing: the closures of the generator on two strands and of the
braid with one strand are both unknots, with the framings `1` and `0`, and they have different
values for `N = 2`, while `ColoredJones.normalized` has the value `1` on both. -/
theorem framedNormalized_pos_kink_ne :
    framedNormalized 2 2 [(0, true)] ≠ framedNormalized 2 1 [] ∧
      normalized 2 2 [(0, true)] = normalized 2 1 [] := by
  refine ⟨?_, by rw [normalized_pos_kink 2 (by norm_num), normalized_unknot 2 (by norm_num)]⟩
  rw [framedNormalized_pos_kink 2 (by norm_num), framedNormalized_unknot 2 (by norm_num)]
  intro h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h
  simp only [map_one, eval₂_T] at h2
  norm_num at h2

/-- A kink on a new strand: adding a strand and one crossing of the two last strands to a word
on `m + 1` strands multiplies the value by `T ^ (-(N² - 1))` for a positive crossing and by
`T ^ (N² - 1)` for a negative one; here on the words `σ₀ σ₁^{±1}` and `σ₀`. -/
theorem framedNormalized_stab_test (N : ℕ) :
    framedNormalized N 3 [(0, true), (1, true)] =
        T (-((N : ℤ) ^ 2 - 1)) * framedNormalized N 2 [(0, true)] ∧
      framedNormalized N 3 [(0, true), (1, false)] =
        T ((N : ℤ) ^ 2 - 1) * framedNormalized N 2 [(0, true)] := by
  have h1 := framedNormalized_stabWord N 1 [(0, true)] true
  have h2 := framedNormalized_stabWord N 1 [(0, true)] false
  simp only [cond_true, cond_false, mul_one, mul_neg, neg_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- Conjugation: the words `w w'` and `w' w` have the same value, for every colour. -/
theorem framedNormalized_append_comm_test (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    framedNormalized N m (w ++ w') = framedNormalized N m (w' ++ w) :=
  framedNormalized_append_comm N m w w'

/-- The value of a braid word depends only on the braid of the word: in particular it satisfies
the braid relation, and a generator followed by its inverse may be cancelled. -/
theorem framedNormalized_eq_of_braid_eq (N m : ℕ) (w w' : List (Fin (m - 1) × Bool))
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    framedNormalized N m w = framedNormalized N m w' :=
  framedNormalized_congr N m h

/-! ### The colour `0`, no strand, roots of unity -/

/-- The colour `0` belongs to no representation.  With at least one strand the quantum traces
vanish, every Laurent polynomial is a quotient, and the value is `0`, stated with the
definition. -/
theorem framedNormalized_zero_colour (m : ℕ) (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    framedNormalized 0 m w = 0 ∧
      ∀ P : LaurentPolynomial ℤ,
        quantumTraceB (m := 1) [] (fun _ => 0) * P = quantumTraceB w (fun _ => 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨framedNormalized_zero_succ m w, fun P => ?_⟩
  rw [quantumTrace_const_one_nil, quantumTrace_const_eq_framed, framed_eq_T_mul_unnormalized,
    unnormalized_zero, mul_zero]
  simp [QuantumGroup.qInt]

/-- With no strand there is no strand to cut open.  The quantum trace of the empty braid, whose
closure is the empty link, is `1`; it is a multiple of `[N]` for `N = 1` only, so the value is
`1` for the colour `1` and `0`, stated with the definition, for every other colour. -/
theorem framedNormalized_zero_strands (N : ℕ) :
    framedNormalized N 0 [] = (if N = 1 then 1 else 0) ∧
      quantumTraceB (m := 0) [] (fun _ => N) = 1 := by
  refine ⟨framedNormalized_no_strand N [], ?_⟩
  rw [quantumTrace_const_eq_framed, framed_eq_T_mul_unnormalized, unnormalized_zero_strands]
  simp [wordExponent]

/-- On no strand and for `N = 2` there is nothing to choose from: no Laurent polynomial times
the polynomial `[2] = v + v⁻¹` of the unknot is the polynomial `1` of the empty link. -/
theorem not_exists_unknot_mul_eq_quantumTrace_zero_strands :
    ¬ ∃ P : LaurentPolynomial ℤ,
      quantumTraceB (m := 1) [] (fun _ => 2) * P = quantumTraceB (m := 0) [] (fun _ => 2) := by
  rw [(framedNormalized_zero_strands 2).2, quantumTrace_const_one_nil]
  exact not_exists_qInt_mul_eq_one (by norm_num)

/-- The division comes before the evaluation.  At `T = exp (-π i / 4)`, where `v = -i` and the
polynomial `[2] = v + v⁻¹` of the unknot vanishes, the value of the positive Hopf link with the
framings `0` for `N = 2` is `T⁴ + T⁻⁴ = -2`, while the polynomial of the closed braid itself
vanishes there. -/
theorem eval₂_framedNormalized_hopf :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / 4)) (Complex.exp_ne_zero _))
        (framedNormalized 2 2 [(0, true), (0, true)]) = -2 ∧
      eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / 4)) (Complex.exp_ne_zero _))
        (quantumTraceB (m := 2) [(0, true), (0, true)] (fun _ => 2)) = 0 := by
  have h4 : Complex.exp (-(Real.pi * Complex.I) / 4) ^ (4 : ℤ) = -1 := by
    rw [← Complex.exp_int_mul]
    have : ((4 : ℤ) : ℂ) * (-(Real.pi * Complex.I) / 4) = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hm4 : Complex.exp (-(Real.pi * Complex.I) / 4) ^ (-4 : ℤ) = -1 := by
    rw [zpow_neg, h4]
    norm_num
  have hv : eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / 4)) (Complex.exp_ne_zero _))
      (framedNormalized 2 2 [(0, true), (0, true)]) = -2 := by
    rw [framedNormalized_hopf, map_add, eval₂_T, eval₂_T]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, h4, hm4]
    norm_num
  refine ⟨hv, ?_⟩
  rw [quantumTrace_eq_unknot_mul_framedNormalized 2 two_ne_zero, map_mul, hv,
    quantumTrace_const_one_nil]
  have h2 : Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ) *
      Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ) = -1 := by
    rw [← zpow_add₀ (Complex.exp_ne_zero _)]
    exact h4
  have hq : eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / 4)) (Complex.exp_ne_zero _))
      (QuantumGroup.qInt v ((2 : ℕ) : ℤ)) = 0 := by
    have hq2 : QuantumGroup.qInt v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
      have := unnormalized_unknot
      rw [← unnormalized_unknot_eq_qInt 2]
      exact this.1
    rw [hq2, map_add, eval₂_T, eval₂_T]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    have h5 : Complex.exp (-(Real.pi * Complex.I) / 4) ^ (-2 : ℤ) =
        (Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ))⁻¹ := zpow_neg _ _
    rw [h5]
    have h6 : Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ) ≠ 0 :=
      zpow_ne_zero _ (Complex.exp_ne_zero _)
    have h7 : Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ) *
        (Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ) +
          (Complex.exp (-(Real.pi * Complex.I) / 4) ^ (2 : ℤ))⁻¹) = 0 := by
      rw [mul_add, mul_inv_cancel₀ h6, h2]
      norm_num
    exact (mul_eq_zero.1 h7).resolve_left h6
  rw [hq, zero_mul]

end ColoredJones
