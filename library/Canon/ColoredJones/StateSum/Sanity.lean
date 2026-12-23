import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BraidingHolonomic
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.QHolonomic
import Canon.Lemmas.ColoredJones.VermaAction

/-!
# Tests for `ColoredJones.tau` and `ColoredJones.quantumTraceB`

* The braiding operators of two colours: the coefficients `ColoredJones.coeffPlus`,
  `ColoredJones.coeffMinus` and the entries `ColoredJones.crossingPlus`,
  `ColoredJones.crossingMinus` are, as functions, the coefficients `ColoredJones.fPlus`,
  `ColoredJones.fMinus` and the entries `ColoredJones.bPlus`, `ColoredJones.bMinus` of the module
  `Canon.ColoredJones.Braid`, in whose terms the tests below are stated.  The product `{n}_k` of
  the coefficients is `(v - v⁻¹)^k [k]! [n choose k]` for `n ≥ 0` and vanishes for `0 ≤ n < k`;
  hence the entries of `B₊` and `B₋` from a label at or above the colour of its strand to a
  label below it vanish, and the operators on Verma modules act on the modules `V(n)`.
* The operator of a braid word: a generator and its inverse act by the braiding operators `B₊`,
  `B₋` on two neighbouring strands and by the identity on the others; the operator of a product
  of words is the composite of the operators, the last letter acting first; two words in
  generators that do not commute have different operators; when all strands carry one colour the
  entries are those of the matrix `ColoredJones.braidMatrix`; from a label tuple outside the
  range of the colours the entries of a nonempty word are zero.
* The quantum trace: an unlink gets the product of the quantum integers of its colours; a
  positive and a negative kink on a strand of colour `2` multiply `[2]` by `v^{-3/2}` and
  `v^{3/2}`; the Hopf link with colours `(n₁, n₂)` gets `[n₁ n₂]` for `(2, 2)`, `(1, 2)`,
  `(2, 3)` and `(3, 2)`, and so does the negative Hopf link for `(2, 3)` and `(3, 2)`; the
  closure of `σ₁³` with colour `2` gets the Jones polynomial of the trefoil times
  `[2]` and the factor of its framing; a generator followed by its inverse, and a strand with two
  kinks, get the values of the corresponding unlink and unknot.  Off the diagonal, where the
  colours do not come back to their places, one positive crossing of strands of colours `1` and
  `2` gets `v⁻¹`, which fixes the sign of the exponent of `K`, and one negative crossing gets
  `v`, through an entry of the action on Verma modules; on three strands of colours `(1, 1, 2)`
  the word `σ₀⁻¹ σ₁⁻¹` gets `v`, where the sum of the entries of `τ(w) K⁻¹` alone gives `v⁻¹`.
* The action on Verma modules: a letter acts by the entries of `B₊` or `B₋` for all labels; the
  sum between two letters is finite; products act by composites; the sum of the labels is
  preserved; towards a basis vector of the target the entries are those of `τ(w)`; the action
  has entries that `τ(w)` does not have and depends only on the braid.
* Any colours: a letter next to the opposite letter can be removed anywhere in a word, and two
  neighbouring letters on disjoint pairs of strands can be exchanged, without changing the
  operator or the quantum trace of the word; on two strands of colours `n₁`, `n₂` the words
  `σ₀⁻¹ σ₀` and `σ₀ σ₀⁻¹` have the operator of the empty word, so the inverse braiding operator
  `B₋` is the inverse of `B₊` for strands of different colours as well, and their quantum trace
  is `[n₁] [n₂]`.
* Any colours: the colours at the end of a word, its operator and its quantum trace depend
  only on the braid that the word represents, so the operator of a braid is well defined; on
  three strands of three colours the words `σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁` have the same operator.
* Strands of one colour `N`: the quantum trace does not change under conjugation; it is the
  factor of the blackboard framing times the unnormalised coloured Jones polynomial
  `ColoredJones.unnormalized N m w`, which is read off with the first strand cut open.
* Any colours: the operator of a word preserves the weight, the sum of the labels, and the
  quantum trace does not change under conjugation, when `w₁ w₂` is replaced by `w₂ w₁` and the
  colours are carried along.
* Any colours: reading a word on one more strand, of colour `x`, multiplies the quantum trace
  by `[x]`, the value of the unknot that is split off; a stabilisation, which adds a strand of
  the colour `N` of the last strand and one crossing, multiplies it by `T^(∓(N² - 1))`, so an
  unknot with one kink next to an unknot gets `T^(∓(n₂² - 1)) [n₁] [n₂]`.
* The broken quantum trace: with all strands of one colour `N` the quantum trace is `[N]` times
  the trace with the first strand cut open, and so it is for the Hopf link with colours `(2, 3)`,
  where the broken trace is `[6] / [2]`.
* The quantum trace of a word is a `q`-holonomic function of the colours of its strands, and
  the entries of its operator, and those of the operator times a power of `K` such as
  `τ(w) K⁻¹`, are `q`-holonomic functions of the colours and the labels.  So are the entries of
  the braiding operators, as functions of two colours and four labels, also when all natural
  numbers are allowed as labels, and the coefficients `f₊`, `f₋` as functions of five variables.
-/

namespace ColoredJones

open LaurentPolynomial Finset

/-! ### The braiding operators of two colours -/

/-- The coefficients `f₊` of the braiding operator of two colours are those of the module
`Canon.ColoredJones.Braid`: the two functions are equal. -/
theorem coeffPlus_eq_fPlus : coeffPlus = fPlus :=
  rfl

/-- The coefficients `f₋` of the inverse braiding operator of two colours are those of the
module `Canon.ColoredJones.Braid`: the two functions are equal. -/
theorem coeffMinus_eq_fMinus : coeffMinus = fMinus :=
  rfl

/-- The entries of the braiding operator `B₊(n₁, n₂)` are those of the module
`Canon.ColoredJones.Braid`: the two functions are equal. -/
theorem crossingPlus_eq_bPlus : crossingPlus = bPlus :=
  rfl

/-- The entries of the inverse braiding operator `B₋(n₁, n₂)` are those of the module
`Canon.ColoredJones.Braid`: the two functions are equal. -/
theorem crossingMinus_eq_bMinus : crossingMinus = bMinus :=
  rfl

/-- The product `{n}_k` of the coefficients is the product `ColoredJones.braceFactorial` of the
module `Canon.ColoredJones.Braid`: the two functions are equal. -/
theorem braceProduct_eq_braceFactorial : braceProduct = braceFactorial :=
  rfl

/-- The product `{M}_k = {M} {M - 1} ⋯ {M - k + 1}`, for a natural number `M`, is
`(v - v⁻¹)^k [k]! [M choose k]`. -/
theorem braceProduct_natCast (M k : ℕ) :
    braceProduct (M : ℤ) k =
      (T 2 - T (-2)) ^ k * (QuantumGroup.qFactorial v k * QuantumGroup.qBinomial v M k) :=
  braceFactorial_natCast M k

/-- The product `{M}_k` vanishes for `0 ≤ M < k`, where it has the factor `{0}`. -/
theorem braceProduct_eq_zero {M k : ℕ} (h : M < k) : braceProduct (M : ℤ) k = 0 := by
  rw [braceProduct_natCast, QuantumGroup.qBinomial_eq_zero_of_lt v h, mul_zero, mul_zero]

/-- **The braiding operator acts on the finite-dimensional modules.**  With all labels allowed
the entries of `B₊(n₁, n₂)` are those of an operator on Verma modules; the entry from
`e_a ⊗ e_b` with `a ≥ n₁` to `e_c ⊗ e_d` with `d < n₁` vanishes, so the vectors whose label on
the strand of colour `n₁` is at least `n₁` span a subspace that the operator preserves, and the
operator acts on the quotient `V(n₁) ⊗ V(n₂)`. -/
theorem crossingPlus_eq_zero_of_le {n₁ n₂ a b c d : ℕ} (ha : n₁ ≤ a) (hd : d < n₁) :
    crossingPlus n₁ n₂ a b c d = 0 := by
  rw [crossingPlus]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hk : (n₁ : ℤ) - 1 + ((c - b : ℕ) : ℤ) - (a : ℤ) = ((n₁ - 1 - d : ℕ) : ℤ) := by omega
    rw [coeffPlus, hk, braceProduct_eq_zero (by omega), mul_zero]
  · rfl

/-- **The inverse braiding operator acts on the finite-dimensional modules.**  The entry of
`B₋(n₁, n₂)` from `e_a ⊗ e_b` with `b ≥ n₂` to `e_c ⊗ e_d` with `c < n₂` vanishes, so the
operator on Verma modules preserves the span of the vectors whose label on the strand of
colour `n₂` is at least `n₂`, and acts on the quotient `V(n₁) ⊗ V(n₂)`. -/
theorem crossingMinus_eq_zero_of_le {n₁ n₂ a b c d : ℕ} (hb : n₂ ≤ b) (hc : c < n₂) :
    crossingMinus n₁ n₂ a b c d = 0 := by
  rw [crossingMinus]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hk : (n₂ : ℤ) - 1 + ((b - c : ℕ) : ℤ) - (b : ℤ) = ((n₂ - 1 - c : ℕ) : ℤ) := by omega
    rw [coeffMinus, hk, braceProduct_eq_zero (by omega), mul_zero]
  · rfl

/-! ### Plumbing -/

/-- A pair of labels below the colours of two strands is a state. -/
theorem pair_mem_states {n₁ n₂ x y : ℕ} (hx : x < n₁) (hy : y < n₂) :
    ![x, y] ∈ states ![n₁, n₂] := by
  rw [mem_states_iff]
  intro k
  fin_cases k
  · simpa using hx
  · simpa using hy

/-- A triple of labels below the colours of three strands is a state. -/
theorem triple_mem_states {n₀ n₁ n₂ x y z : ℕ} (hx : x < n₀) (hy : y < n₁) (hz : z < n₂) :
    ![x, y, z] ∈ states ![n₀, n₁, n₂] := by
  rw [mem_states_iff]
  intro k
  fin_cases k
  · simpa using hx
  · simpa using hy
  · simpa using hz

/-- A sum over the states of two strands is an iterated sum over the labels. -/
theorem sum_states_pair {M : Type*} [AddCommMonoid M] (n₁ n₂ : ℕ) (f : (Fin 2 → ℕ) → M) :
    ∑ a ∈ states ![n₁, n₂], f a = ∑ i ∈ range n₁, ∑ j ∈ range n₂, f ![i, j] :=
  sum_piFinset_range_two n₁ n₂ f

/-- A sum over the states of three strands is an iterated sum over the labels. -/
theorem sum_states_triple {M : Type*} [AddCommMonoid M] (n₀ n₁ n₂ : ℕ) (f : (Fin 3 → ℕ) → M) :
    ∑ a ∈ states ![n₀, n₁, n₂], f a =
      ∑ i ∈ range n₀, ∑ j ∈ range n₁, ∑ k ∈ range n₂, f ![i, j, k] :=
  sum_piFinset_range_three n₀ n₁ n₂ f

/-- The colours after the empty word are the colours at the start. -/
theorem colourAfter_nil_eq {α : Type*} {m : ℕ} (n : Fin m → α) :
    colourAfter ([] : List (Fin (m - 1) × Bool)) n = n :=
  rfl

/-- The colours after a product of two words. -/
theorem colourAfter_append_eq {α : Type*} {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool))
    (n : Fin m → α) : colourAfter (w₁ ++ w₂) n = colourAfter w₁ (colourAfter w₂ n) := by
  induction w₁ with
  | nil => rfl
  | cons g w₁ ih => rw [List.cons_append, colourAfter, colourAfter, ih]

/-- A constant colouring is not changed by a braid word. -/
theorem colourAfter_const_eq {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool)) (x : α) :
    colourAfter w (fun _ : Fin m => x) = fun _ => x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [colourAfter, ih]
    rfl

/-- Three strands of one colour keep their colours. -/
theorem colourAfter_triple_const {α : Type*} (w : List (Fin (3 - 1) × Bool)) (x : α) :
    colourAfter w ![x, x, x] = ![x, x, x] := by
  have h : (![x, x, x] : Fin 3 → α) = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  rw [h, colourAfter_const_eq]

/-- On two strands the only generator crosses the strands `0` and `1`: its left strand. -/
theorem leftStrand_pair (i : Fin (2 - 1)) : leftStrand (m := 2) i = 0 := by
  apply Fin.ext
  have := i.isLt
  simp only [leftStrand]
  omega

/-- On two strands the only generator crosses the strands `0` and `1`: its right strand. -/
theorem rightStrand_pair (i : Fin (2 - 1)) : rightStrand (m := 2) i = 1 := by
  apply Fin.ext
  have := i.isLt
  simp only [rightStrand]
  omega

/-- On two strands every letter exchanges the two colours. -/
theorem colourAfter_cons_pair {α : Type*} (g : Fin (2 - 1) × Bool)
    (w : List (Fin (2 - 1) × Bool)) (n : Fin 2 → α) :
    colourAfter (g :: w) n = ![colourAfter w n 1, colourAfter w n 0] := by
  rw [colourAfter, leftStrand_pair, rightStrand_pair]
  funext i
  fin_cases i <;> rfl

/-- The entries of the operator of a letter on two strands. -/
theorem letterEntry_pair (i : Fin (2 - 1)) (s : Bool) (n a b : Fin 2 → ℕ) :
    letterEntry (m := 2) (i, s) n a b =
      (if s then bPlus else bMinus) (n 0) (n 1) (a 0) (a 1) (b 0) (b 1) := by
  have h : ∀ j : Fin 2, j ≠ leftStrand (m := 2) i → j ≠ rightStrand (m := 2) i → b j = a j := by
    intro j h0 h1
    rw [leftStrand_pair] at h0
    rw [rightStrand_pair] at h1
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl h1
  rw [letterEntry, if_pos h, leftStrand_pair, rightStrand_pair, crossingPlus_eq_bPlus,
    crossingMinus_eq_bMinus]

/-- The entries of the operator of a letter on the first two of three strands. -/
theorem letterEntry_triple_left (s : Bool) (n a b : Fin 3 → ℕ) :
    letterEntry (m := 3) (0, s) n a b =
      if b 2 = a 2 then (if s then bPlus else bMinus) (n 0) (n 1) (a 0) (a 1) (b 0) (b 1)
      else 0 := by
  have hiff : (∀ j : Fin 3, j ≠ leftStrand (m := 3) 0 → j ≠ rightStrand (m := 3) 0 → b j = a j) ↔
      b 2 = a 2 := by
    constructor
    · intro h
      exact h 2 (by decide) (by decide)
    · intro h j h0 h1
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact h
  rw [letterEntry]
  simp only [hiff]
  rfl

/-- The entries of the operator of a letter on the last two of three strands. -/
theorem letterEntry_triple_right (s : Bool) (n a b : Fin 3 → ℕ) :
    letterEntry (m := 3) (1, s) n a b =
      if b 0 = a 0 then (if s then bPlus else bMinus) (n 1) (n 2) (a 1) (a 2) (b 1) (b 2)
      else 0 := by
  have hiff : (∀ j : Fin 3, j ≠ leftStrand (m := 3) 1 → j ≠ rightStrand (m := 3) 1 → b j = a j) ↔
      b 0 = a 0 := by
    constructor
    · intro h
      exact h 0 (by decide) (by decide)
    · intro h j h0 h1
      fin_cases j
      · exact h
      · exact absurd rfl h0
      · exact absurd rfl h1
  rw [letterEntry]
  simp only [hiff]
  rfl

/-- The recursion for the operator of a word: the first letter of the word acts last. -/
theorem tau_cons_eq {m : ℕ} (g : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) :
    tau (g :: w) n a b =
      ∑ c ∈ states (colourAfter w n), tau w n a c * letterEntry g (colourAfter w n) c b :=
  rfl

/-- The operator of a word of one letter. -/
theorem tau_singleton_eq {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) : tau [g] n a b = letterEntry g n a b := by
  rw [tau_cons_eq]
  simp only [tau, colourAfter, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos ha]

/-- **Labels outside the range.**  For a label tuple `a` that is not below the colours `n`, a
case that the source does not consider, the entries `τ(w)^b_a` of a nonempty word are zero; for
the empty word they are `1` for `b = a` and `0` otherwise, as for all labels. -/
theorem tau_cons_eq_zero_of_notMem {m : ℕ} (g : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ) (ha : a ∉ states n) :
    tau (g :: w) n a b = 0 := by
  induction w generalizing g b with
  | nil =>
    rw [tau_cons_eq]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hne : a ≠ c := fun h => ha (h ▸ hc)
    simp [tau, hne]
  | cons h w ih =>
    rw [tau_cons_eq]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ih, zero_mul]

/-- The operator of a word of two letters. -/
theorem tau_pair_eq {m : ℕ} (g₁ g₂ : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) :
    tau [g₁, g₂] n a b =
      ∑ c ∈ states (colourAfter [g₂] n),
        letterEntry g₂ n a c * letterEntry g₁ (colourAfter [g₂] n) c b := by
  rw [tau_cons_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tau_singleton_eq _ _ _ _ ha]

/-- The operator of a word of three letters. -/
theorem tau_triple_eq {m : ℕ} (g₁ g₂ g₃ : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) :
    tau [g₁, g₂, g₃] n a b =
      ∑ c ∈ states (colourAfter [g₂, g₃] n), (∑ e ∈ states (colourAfter [g₃] n),
        letterEntry g₃ n a e * letterEntry g₂ (colourAfter [g₃] n) e c) *
          letterEntry g₁ (colourAfter [g₂, g₃] n) c b := by
  rw [tau_cons_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tau_pair_eq _ _ _ _ _ ha]

/-- The quantum trace of a word of one letter. -/
theorem quantumTrace_singleton_eq {m : ℕ} (g : Fin (m - 1) × Bool) (n : Fin m → ℕ) :
    quantumTraceB [g] n =
      ∑ a ∈ states n, letterEntry g n a a * T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
  rw [quantumTraceB_eq_sum_vermaTau]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vermaTau, finsum_eq_single _ a]
  · rw [vermaTau, if_pos rfl, one_mul, colourAfter]
  · intro c hc
    rw [vermaTau, if_neg (Ne.symm hc), zero_mul]

/-- Two strands of one colour keep their colours. -/
theorem colourAfter_pair_const {α : Type*} (w : List (Fin (2 - 1) × Bool)) (x : α) :
    colourAfter w ![x, x] = ![x, x] := by
  have h : (![x, x] : Fin 2 → α) = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  rw [h, colourAfter_const_eq]

/-- On two strands a word of two letters brings the colours back to their places. -/
theorem colourAfter_pair_pair {α : Type*} (g₁ g₂ : Fin (2 - 1) × Bool) (n₁ n₂ : α) :
    colourAfter [g₁, g₂] ![n₁, n₂] = ![n₁, n₂] := by
  rw [colourAfter_cons_pair, colourAfter_cons_pair, colourAfter_nil_eq]
  funext i
  fin_cases i <;> rfl

/-- The quantum trace of a word of two letters on two strands. -/
theorem quantumTrace_pair_eq (g₁ g₂ : Fin (2 - 1) × Bool) (n₁ n₂ : ℕ) :
    quantumTraceB [g₁, g₂] ![n₁, n₂] =
      ∑ i ∈ range n₁, ∑ j ∈ range n₂, (∑ k ∈ range n₂, ∑ l ∈ range n₁,
        letterEntry g₂ ![n₁, n₂] ![i, j] ![k, l] * letterEntry g₁ ![n₂, n₁] ![k, l] ![i, j]) *
          T (-(2 * (((n₁ : ℤ) - 1 - 2 * (i : ℤ)) + ((n₂ : ℤ) - 1 - 2 * (j : ℤ))))) := by
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_pair_pair g₁ g₂ n₁ n₂), sum_states_pair]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [tau_pair_eq _ _ _ _ _ (pair_mem_states (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)),
    colourAfter_cons_pair, colourAfter_nil_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
  rw [sum_states_pair]

/-- The quantum trace of a word of three letters on two strands of one colour. -/
theorem quantumTrace_triple_eq (g₁ g₂ g₃ : Fin (2 - 1) × Bool) (n : ℕ) :
    quantumTraceB [g₁, g₂, g₃] ![n, n] =
      ∑ i ∈ range n, ∑ j ∈ range n, (∑ k ∈ range n, ∑ l ∈ range n,
        (∑ p ∈ range n, ∑ q ∈ range n,
          letterEntry g₃ ![n, n] ![i, j] ![p, q] * letterEntry g₂ ![n, n] ![p, q] ![k, l]) *
            letterEntry g₁ ![n, n] ![k, l] ![i, j]) *
          T (-(2 * (((n : ℤ) - 1 - 2 * (i : ℤ)) + ((n : ℤ) - 1 - 2 * (j : ℤ))))) := by
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_pair_const _ n), sum_states_pair]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [tau_triple_eq _ _ _ _ _ _
    (pair_mem_states (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))]
  simp only [colourAfter_cons_pair, colourAfter_nil_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_two]
  rw [sum_states_pair]
  simp only [sum_states_pair]

/-- When all strands carry the colour `N`, the entries of the operator of a letter are the
entries of the matrix of that letter built from the matrices of `B₊(N, N)` and `B₋(N, N)`. -/
theorem letterEntry_eq_letterMatrix (N m : ℕ) (g : Fin (m - 1) × Bool) (a b : Fin m → Fin N) :
    letterEntry g (fun _ => N) (fun i => (a i : ℕ)) (fun i => (b i : ℕ)) =
      YangBaxter.letterMatrix (rPlus N) (rMinus N) m g b a := by
  have hiff : (∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → (b j : ℕ) = (a j : ℕ)) ↔
      ∀ j : Fin m, j.val ≠ g.1.val → j.val ≠ g.1.val + 1 → b j = a j := by
    refine forall_congr' fun j => ?_
    have h1 : j ≠ leftStrand g.1 ↔ j.val ≠ g.1.val := by
      rw [Ne, Fin.ext_iff]
      rfl
    have h2 : j ≠ rightStrand g.1 ↔ j.val ≠ g.1.val + 1 := by
      rw [Ne, Fin.ext_iff]
      rfl
    rw [h1, h2, Fin.val_inj]
  rw [letterEntry, YangBaxter.letterMatrix]
  by_cases h : ∀ j : Fin m, j.val ≠ g.1.val → j.val ≠ g.1.val + 1 → b j = a j
  · rw [if_pos (hiff.2 h), if_pos h]
    rcases g with ⟨i, s⟩
    cases s <;> rfl
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-! ### The operator of a braid word -/

/-- On two strands of colours `n₁`, `n₂` the generator acts by the braiding operator
`B₊(n₁, n₂)`: the entry from `e_a ⊗ e_b` to `e_c ⊗ e_d` is `bPlus n₁ n₂ a b c d`. -/
theorem tau_generator_pair (n₁ n₂ a b c d : ℕ) (ha : a < n₁) (hb : b < n₂) :
    tau (m := 2) [(0, true)] ![n₁, n₂] ![a, b] ![c, d] = bPlus n₁ n₂ a b c d := by
  rw [tau_singleton_eq _ _ _ _ (pair_mem_states ha hb), letterEntry_pair]
  rfl

/-- On two strands of colours `n₁`, `n₂` the inverse of the generator acts by the inverse
braiding operator `B₋(n₁, n₂)`. -/
theorem tau_inverse_generator_pair (n₁ n₂ a b c d : ℕ) (ha : a < n₁) (hb : b < n₂) :
    tau (m := 2) [(0, false)] ![n₁, n₂] ![a, b] ![c, d] = bMinus n₁ n₂ a b c d := by
  rw [tau_singleton_eq _ _ _ _ (pair_mem_states ha hb), letterEntry_pair]
  rfl

/-- On three strands the first generator acts by `B₊` on the strands `0`, `1` and by the
identity on the strand `2`. -/
theorem tau_generator_triple_left (n₀ n₁ n₂ a b x c d y : ℕ) (ha : a < n₀) (hb : b < n₁)
    (hx : x < n₂) :
    tau (m := 3) [(0, true)] ![n₀, n₁, n₂] ![a, b, x] ![c, d, y] =
      if y = x then bPlus n₀ n₁ a b c d else 0 := by
  rw [tau_singleton_eq _ _ _ _ (triple_mem_states ha hb hx), letterEntry_triple_left]
  rfl

/-- On three strands the second generator acts by the identity on the strand `0` and by `B₊`
on the strands `1`, `2`. -/
theorem tau_generator_triple_right (n₀ n₁ n₂ x a b y c d : ℕ) (hx : x < n₀) (ha : a < n₁)
    (hb : b < n₂) :
    tau (m := 3) [(1, true)] ![n₀, n₁, n₂] ![x, a, b] ![y, c, d] =
      if y = x then bPlus n₁ n₂ a b c d else 0 := by
  rw [tau_singleton_eq _ _ _ _ (triple_mem_states hx ha hb), letterEntry_triple_right]
  rfl

/-- The entry of the generator from `e₀ ⊗ e₀` to itself on two strands of colour `2` is
`v^{-1/2}`, and that of its inverse is `v^{1/2}`: the two are different. -/
theorem tau_generator_ne_inverse :
    tau (m := 2) [(0, true)] ![2, 2] ![0, 0] ![0, 0] ≠
      tau (m := 2) [(0, false)] ![2, 2] ![0, 0] ![0, 0] := by
  rw [tau_generator_pair 2 2 0 0 0 0 (by norm_num) (by norm_num),
    tau_inverse_generator_pair 2 2 0 0 0 0 (by norm_num) (by norm_num)]
  norm_num [-T_mul, bPlus, bMinus, fPlus_at_zero, fMinus_at_zero]
  intro h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h
  simp only [eval₂_T] at h2
  norm_num at h2

/-- The operator of a product of two braid words is the composite of the operators of the
words, the second word acting first. -/
theorem tau_append_eq {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter (w₁ ++ w₂) n)) :
    tau (w₁ ++ w₂) n a b =
      ∑ c ∈ states (colourAfter w₂ n), tau w₂ n a c * tau w₁ (colourAfter w₂ n) c b := by
  induction w₁ generalizing b with
  | nil =>
    rw [List.nil_append] at hb
    simp only [List.nil_append, tau, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos hb]
  | cons g w₁ ih =>
    rw [List.cons_append, tau_cons_eq]
    simp only [tau_cons_eq, Finset.mul_sum]
    rw [Finset.sum_comm, colourAfter_append_eq]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ih c (by rw [colourAfter_append_eq]; exact hc), Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_assoc]

/-- In the word `σ₀ σ₁` on three strands of colour `2` the last letter acts first: the entry
from `e₁ ⊗ e₀ ⊗ e₀` to `e₀ ⊗ e₁ ⊗ e₀` is `1`. -/
theorem tau_last_letter_first :
    tau (m := 3) [(0, true), (1, true)] ![2, 2, 2] ![1, 0, 0] ![0, 1, 0] = 1 := by
  rw [tau_pair_eq _ _ _ _ _ (triple_mem_states (by norm_num) (by norm_num) (by norm_num)),
    colourAfter_triple_const, sum_states_triple]
  simp only [letterEntry_triple_left, letterEntry_triple_right, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul, mul_sub,
    ← T_add]

/-- The word `σ₁ σ₀` has another operator than `σ₀ σ₁`: its entry from `e₁ ⊗ e₀ ⊗ e₀` to
`e₀ ⊗ e₁ ⊗ e₀` is `1 - v²`. -/
theorem tau_reversed_word :
    tau (m := 3) [(1, true), (0, true)] ![2, 2, 2] ![1, 0, 0] ![0, 1, 0] = 1 - T 4 := by
  rw [tau_pair_eq _ _ _ _ _ (triple_mem_states (by norm_num) (by norm_num) (by norm_num)),
    colourAfter_triple_const, sum_states_triple]
  simp only [letterEntry_triple_left, letterEntry_triple_right, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul, mul_sub,
    ← T_add]

/-- After the first crossing of the word `σ₀²` on strands of colours `1` and `2` the colours
are exchanged, so that the intermediate labels are bounded by `(2, 1)`: the entry from
`e₀ ⊗ e₁` to itself is `1`. -/
theorem tau_exchanged_colours :
    tau (m := 2) [(0, true), (0, true)] ![1, 2] ![0, 1] ![0, 1] = 1 := by
  rw [tau_pair_eq _ _ _ _ _ (pair_mem_states (by norm_num) (by norm_num)),
    colourAfter_cons_pair, colourAfter_nil_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sum_states_pair]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-- When all strands carry the colour `N`, the entries of the operator of a braid word are the
entries of the matrix `ColoredJones.braidMatrix N m w`. -/
theorem tau_eq_braidMatrix (N m : ℕ) (w : List (Fin (m - 1) × Bool)) (a b : Fin m → Fin N) :
    tau w (fun _ => N) (fun i => (a i : ℕ)) (fun i => (b i : ℕ)) = braidMatrix N m w b a := by
  have hinj : Function.Injective (fun (c : Fin m → Fin N) (i : Fin m) => (c i : ℕ)) := by
    intro c c' h
    funext i
    have h2 : (c i : ℕ) = (c' i : ℕ) := congrFun h i
    exact Fin.val_injective h2
  have hstates : states (fun _ : Fin m => N) = Finset.univ.map ⟨_, hinj⟩ := by
    ext c
    rw [mem_states_iff, Finset.mem_map]
    constructor
    · intro h
      exact ⟨fun i => ⟨c i, h i⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨c', _, rfl⟩ i
      exact (c' i).isLt
  induction w generalizing b with
  | nil =>
    rw [tau, braidMatrix, YangBaxter.wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : b = a
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (fun h' => h (hinj h').symm)]
  | cons g w ih =>
    rw [tau_cons_eq, colourAfter_const_eq, hstates, Finset.sum_map, braidMatrix,
      YangBaxter.wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
    congr 1
    · exact letterEntry_eq_letterMatrix N m g c b
    · exact ih c

/-! ### The quantum trace -/

/-- The quantum trace of the empty braid word is the product of the quantum integers of the
colours: an unlink whose components carry the colours `n i` gets `∏ i, [n i]`. -/
theorem quantumTrace_nil_eq {m : ℕ} (n : Fin m → ℕ) :
    quantumTraceB ([] : List (Fin (m - 1) × Bool)) n = ∏ i, QuantumGroup.qInt v (n i) := by
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_nil_eq n)]
  simp only [tau, if_true, one_mul, mul_sum, ← sum_neg_distrib, T_sum]
  rw [states, ← Finset.prod_univ_sum (fun i => range (n i))
    (fun i a => (T (-(2 * ((n i : ℤ) - 1 - 2 * (a : ℤ)))) : LaurentPolynomial ℤ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_T_eq_qInt]

/-- The unknot with colour `n`, the closure of the trivial braid on one strand, gets the
quantum integer `[n]`. -/
theorem quantumTrace_unknot (n : ℕ) :
    quantumTraceB (m := 1) [] ![n] = QuantumGroup.qInt v n := by
  rw [quantumTrace_nil_eq]
  simp

/-- The unknot with colour `2` gets `v + v⁻¹`. -/
theorem quantumTrace_unknot_two : quantumTraceB (m := 1) [] ![2] = T 2 + T (-2) := by
  rw [quantumTrace_unknot, ← sum_T_eq_qInt]
  norm_num [Finset.sum_range_succ]
  abel

/-- A positive kink on a strand of colour `2` multiplies the value `[2]` of the unknot by
`v^{-3/2}`. -/
theorem quantumTrace_positive_kink :
    quantumTraceB (m := 2) [(0, true)] ![2, 2] = T (-3) * (T 2 + T (-2)) := by
  rw [quantumTrace_singleton_eq, sum_states_pair]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul, ← T_add]
  abel

/-- A negative kink on a strand of colour `2` multiplies the value `[2]` of the unknot by
`v^{3/2}`. -/
theorem quantumTrace_negative_kink :
    quantumTraceB (m := 2) [(0, false)] ![2, 2] = T 3 * (T 2 + T (-2)) := by
  rw [quantumTrace_singleton_eq, sum_states_pair]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  norm_num [-T_mul, bMinus, fMinus_at_zero, fMinus_two_two_one, mul_add, add_mul, sub_mul, ← T_add]
  abel

/-- The quantum trace depends on the framing: the closures of a generator and of its inverse,
two unknots with framings `1` and `-1`, get different values. -/
theorem quantumTrace_kinks_ne :
    quantumTraceB (m := 2) [(0, true)] ![2, 2] ≠ quantumTraceB (m := 2) [(0, false)] ![2, 2] := by
  rw [quantumTrace_positive_kink, quantumTrace_negative_kink]
  intro h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h
  simp only [map_add, map_mul, eval₂_T] at h2
  norm_num at h2

/-- **The sign of the exponent of `K`.**  The source defines the quantum trace by the same sum
also when the colours do not come back to their places.  One positive crossing of two strands of
colours `1` and `2` has the single nonzero diagonal entry `1`, at the labels `(0, 0)`, which
`K⁻¹` multiplies by `v⁻¹`: its quantum trace is `v⁻¹ = T⁻²`, where `K` in place of `K⁻¹` would
give `v`. -/
theorem quantumTrace_generator_one_two :
    quantumTraceB (m := 2) [(0, true)] ![1, 2] = T (-2) := by
  rw [quantumTrace_singleton_eq, sum_states_pair]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, mul_add, add_mul, sub_mul, ← T_add]

/-- The Hopf link with both components of colour `2`, the closure of `σ₀²`, gets `[4]`. -/
theorem quantumTrace_hopf_two_two :
    quantumTraceB (m := 2) [(0, true), (0, true)] ![2, 2] = T 6 + T 2 + T (-2) + T (-6) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul, mul_sub,
    ← T_add]
  abel

/-- The Hopf link with components of colours `1` and `2` gets `[2]`. -/
theorem quantumTrace_hopf_one_two :
    quantumTraceB (m := 2) [(0, true), (0, true)] ![1, 2] = T 2 + T (-2) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- The Hopf link with components of colours `2` and `3` gets `[6]`. -/
theorem quantumTrace_hopf_two_three :
    quantumTraceB (m := 2) [(0, true), (0, true)] ![2, 3] =
      T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_three_one_zero, fPlus_two_three_one_one,
    fPlus_three_two_one, fPlus_three_two_two, mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- The Hopf link with components of colours `3` and `2` gets `[6]` as well: the value is
symmetric in the two colours. -/
theorem quantumTrace_hopf_three_two :
    quantumTraceB (m := 2) [(0, true), (0, true)] ![3, 2] =
      T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus, braceFactorial, brace,
    QuantumGroup.qBinomial, val_v, val_v_inv, Finset.prod_range_succ, mul_add, add_mul, sub_mul,
    mul_sub, ← T_add]
  abel

/-- **The broken quantum trace at two colours.**  For the Hopf link with components of colours
`2` and `3`, cutting the first strand open, that is keeping the diagonal entries with first label
`0` and the entry of `K⁻¹` on the second strand only, gives `[6] / [2] = v⁴ + 1 + v⁻⁴`; the
quantum trace is `[2]`, the quantum integer of the colour of the broken component, times this. -/
theorem quantumTrace_hopf_two_three_broken :
    (∑ j ∈ range 3, tau (m := 2) [(0, true), (0, true)] ![2, 3] ![0, j] ![0, j] *
        T (-(2 * ((3 : ℤ) - 1 - 2 * (j : ℤ))))) = T 8 + 1 + T (-8) ∧
      quantumTraceB (m := 2) [(0, true), (0, true)] ![2, 3] =
        (T 2 + T (-2)) * (T 8 + 1 + T (-8)) := by
  constructor
  · have h : ∀ j ∈ range 3, tau (m := 2) [(0, true), (0, true)] ![2, 3] ![0, j] ![0, j] =
        ∑ k ∈ range 3, ∑ l ∈ range 2,
          letterEntry (m := 2) (0, true) ![2, 3] ![0, j] ![k, l] *
            letterEntry (m := 2) (0, true) ![3, 2] ![k, l] ![0, j] := by
      intro j hj
      rw [tau_pair_eq _ _ _ _ _ (pair_mem_states (by norm_num) (Finset.mem_range.1 hj)),
        colourAfter_cons_pair, colourAfter_nil_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sum_states_pair]
    rw [Finset.sum_congr rfl fun j hj => by rw [h j hj]]
    simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
    norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_three_one_zero, fPlus_two_three_one_one,
      fPlus_three_two_one, fPlus_three_two_two, mul_add, add_mul, sub_mul, mul_sub, ← T_add]
    abel
  · rw [quantumTrace_hopf_two_three]
    simp only [mul_add, add_mul, mul_one, ← T_add]
    norm_num
    abel

/-- The negative Hopf link, the closure of `σ₀⁻²`, with components of colours `2` and `3` gets
`[6]`, the value of the positive Hopf link with `T` inverted: here the inverse braiding operator
`B₋` acts on strands of different colours with a transfer of labels. -/
theorem quantumTrace_negative_hopf_two_three :
    quantumTraceB (m := 2) [(0, false), (0, false)] ![2, 3] =
      T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  norm_num [-T_mul, bMinus, fMinus_at_zero, fMinus, braceFactorial, brace,
    QuantumGroup.qBinomial, val_v, val_v_inv, Finset.prod_range_succ, mul_add, add_mul, sub_mul,
    mul_sub, ← T_add]
  abel

/-- The negative Hopf link with components of colours `3` and `2` gets `[6]`. -/
theorem quantumTrace_negative_hopf_three_two :
    quantumTraceB (m := 2) [(0, false), (0, false)] ![3, 2] =
      T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  norm_num [-T_mul, bMinus, fMinus_at_zero, fMinus, braceFactorial, brace,
    QuantumGroup.qBinomial, val_v, val_v_inv, Finset.prod_range_succ, mul_add, add_mul, sub_mul,
    mul_sub, ← T_add]
  abel

/-- A generator followed by its inverse on strands of colours `2` and `3` gets the value
`[2] [3]` of the unlink with these colours. -/
theorem quantumTrace_generator_inverse :
    quantumTraceB (m := 2) [(0, true), (0, false)] ![2, 3] =
      (T 2 + T (-2)) * (T 4 + 1 + T (-4)) := by
  rw [quantumTrace_pair_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, bMinus, fPlus_at_zero, fMinus_at_zero, fMinus_two_three_one,
    fMinus_two_three_two, fPlus_three_two_one, fPlus_three_two_two, mul_add, add_mul, sub_mul,
    mul_sub, ← T_add]
  abel

/-- The closure of `σ₀³` with colour `2` is a trefoil with framing `3`: its value is the factor
`v^{-9/2}` of the framing times `[2]` times the Jones polynomial `q + q³ - q⁴`, `q = T⁴`. -/
theorem quantumTrace_trefoil_two :
    quantumTraceB (m := 2) [(0, true), (0, true), (0, true)] ![2, 2] =
      T (-9) * (T 2 + T (-2)) * (T 4 + T 12 - T 16) := by
  rw [quantumTrace_triple_eq]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul, mul_sub,
    ← T_add]
  abel

/-- The closure of `σ₀ σ₁` on three strands of colour `2` is an unknot with two positive
kinks: its value is `v^{-3} [2]`. -/
theorem quantumTrace_two_kinks :
    quantumTraceB (m := 3) [(0, true), (1, true)] ![2, 2, 2] = T (-6) * (T 2 + T (-2)) := by
  rw [quantumTraceB_eq_sum_tau _ _ (by funext i; fin_cases i <;> rfl), sum_states_triple]
  have h : ∀ i ∈ range 2, ∀ j ∈ range 2, ∀ k ∈ range 2,
      tau (m := 3) [(0, true), (1, true)] ![2, 2, 2] ![i, j, k] ![i, j, k] =
        ∑ p ∈ range 2, ∑ q ∈ range 2, ∑ r ∈ range 2,
          letterEntry (m := 3) (1, true) ![2, 2, 2] ![i, j, k] ![p, q, r] *
            letterEntry (m := 3) (0, true) ![2, 2, 2] ![p, q, r] ![i, j, k] := by
    intro i hi j hj k hk
    rw [tau_pair_eq _ _ _ _ _ (triple_mem_states (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
      (Finset.mem_range.1 hk)), colourAfter_triple_const, sum_states_triple]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => by rw [h i hi j hj k hk]]
  simp only [letterEntry_triple_left, letterEntry_triple_right, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.sum_univ_three, if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul, mul_sub,
    ← T_add]
  abel

/-! ### Strands of one colour -/

/-- When all strands carry the colour `N`, the quantum trace is the sum of the diagonal entries
of the matrix `ColoredJones.braidMatrix N m w` times the entries of `K⁻¹`. -/
theorem quantumTrace_const_eq_sum (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin m => N) =
      ∑ a : Fin m → Fin N, braidMatrix N m w a a *
        T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) := by
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_const_eq w N), states,
    sum_piFinset_range_eq_sum_fin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tau_eq_braidMatrix]

/-- **The colours at the end of a coloured braid word depend only on the braid**: two words
that are equal in the braid group move the colours of the strands in the same way. -/
theorem colourAfter_eq_of_braid_eq {α : Type*} {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n : Fin m → α) : colourAfter w n = colourAfter w' n :=
  colourAfter_congr h n

/-- **The operator of a braid is well defined, for any colours of the strands**: two words that
are equal in the braid group have the same entries `τ(w)^b_a`, for label tuples `a` below the
colours `n` at the start of the word and `b` below the colours at its end.  The relation
`σ_i σ_(i+1) σ_i = σ_(i+1) σ_i σ_(i+1)` of the braid group holds for the braiding operators of
three strands of three different colours. -/
theorem tau_eq_of_braid_eq {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n a b : Fin m → ℕ) (ha : a ∈ states n) (hb : b ∈ states (colourAfter w n)) :
    tau w n a b = tau w' n a b :=
  tau_congr h n a b ha hb

/-- **The quantum trace depends only on the braid, for any colours of the strands**: two words
that are equal in the braid group have the same quantum trace, when the colours come back to
their places at the end of the word. -/
theorem quantumTrace_eq_of_braid_eq {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n : Fin m → ℕ) (hn : colourAfter w n = n) : quantumTraceB w n = quantumTraceB w' n :=
  quantumTrace_congr h n hn

/-- **The braid relation for three colours.**  On three strands of arbitrary colours
`n₁`, `n₂`, `n₃` the words `σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁` have the same operator: the braiding
operators satisfy the Yang–Baxter equation
`(B₊ ⊗ id) (id ⊗ B₊) (B₊ ⊗ id) = (id ⊗ B₊) (B₊ ⊗ id) (id ⊗ B₊)` from
`V(n₁) ⊗ V(n₂) ⊗ V(n₃)` to `V(n₃) ⊗ V(n₂) ⊗ V(n₁)`. -/
theorem tau_braid_relation (n₁ n₂ n₃ : ℕ) (a b : Fin 3 → ℕ) (ha : a ∈ states ![n₁, n₂, n₃])
    (hb : b ∈ states ![n₃, n₂, n₁]) :
    tau (m := 3) [(0, true), (1, true), (0, true)] ![n₁, n₂, n₃] a b =
      tau (m := 3) [(1, true), (0, true), (1, true)] ![n₁, n₂, n₃] a b := by
  have h : Braid.BraidGroup.mk 3 (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) :=
    Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  have hc : colourAfter (m := 3) [(0, true), (1, true), (0, true)] ![n₁, n₂, n₃] =
      ![n₃, n₂, n₁] := by
    funext k
    fin_cases k <;> rfl
  exact tau_eq_of_braid_eq h _ a b ha (by rw [hc]; exact hb)

/-- When all strands carry one colour, the quantum trace does not change under conjugation:
the words `w w'` and `w' w`, which have the same closure, have the same quantum trace. -/
theorem quantumTrace_append_comm (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    quantumTraceB (w ++ w') (fun _ : Fin m => N) = quantumTraceB (w' ++ w) (fun _ : Fin m => N) := by
  rw [quantumTrace_const_eq_sum, quantumTrace_const_eq_sum, sum_braidMatrix_diag_append_comm]

/-- When all strands carry the colour `N ≥ 1`, the quantum trace of a braid word `w` on `m ≥ 1`
strands is the unnormalised coloured Jones polynomial `ColoredJones.unnormalized N m w`, which
has framing zero and is read off with the first strand cut open, times the factor
`v^{-(N² - 1) e / 2}` of the blackboard framing of the closed braid, `e` being the exponent sum
of `w`. -/
theorem quantumTrace_eq_unnormalized (N m : ℕ) (hN : 1 ≤ N) (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin m => N) =
      T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * unnormalized N m w := by
  rw [quantumTrace_const_eq_sum, sum_braidMatrix_diag_eq_unnormalized N m hN hm w]

/-- **The broken quantum trace.**  When all strands carry the colour `N ≥ 1`, the quantum trace
of a braid word on `m ≥ 1` strands is the quantum integer `[N]` times its trace with the first
strand cut open: the sum of the diagonal entries `τ(w)^a_a` over the label tuples `a` whose
first label is `0`, each with the entry of `K⁻¹` on the other strands only. -/
theorem quantumTrace_eq_qInt_mul_broken (N m : ℕ) (hN : 1 ≤ N) (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin m => N) =
      QuantumGroup.qInt v N *
        ∑ a ∈ states (fun _ : Fin m => N) with a ⟨0, hm⟩ = 0,
          tau w (fun _ => N) a a *
            T (-(2 * ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), ((N : ℤ) - 1 - 2 * (a i : ℤ)))) := by
  rw [quantumTrace_eq_unnormalized N m hN hm w, unnormalized_of_ne_zero N hm.ne',
    normalized_eq_brokenTrace N hm.ne', brokenTrace,
    mul_left_comm,
    ← mul_assoc (T _) (T _), ← T_add, neg_add_cancel, T_zero, one_mul, Finset.sum_filter, states,
    sum_piFinset_range_eq_sum_fin]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hiff : (∀ j : Fin m, j.val = 0 → (a j).val = 0) ↔ ((a ⟨0, hm⟩ : Fin N) : ℕ) = 0 := by
    constructor
    · intro h
      exact h ⟨0, hm⟩ rfl
    · intro h j hj
      have hj' : j = ⟨0, hm⟩ := Fin.ext hj
      rw [hj']
      exact h
  by_cases h0 : ((a ⟨0, hm⟩ : Fin N) : ℕ) = 0
  · rw [if_pos (hiff.mpr h0), if_pos h0, tau_eq_braidMatrix]
    congr 2
    have hsum : ∑ j, (((a j : Fin N) : ℕ) : ℤ) =
        ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (((a i : Fin N) : ℕ) : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)), h0]
      simp
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
    have hm' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hm']
    ring
  · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]

/-! ### Free reduction and far commutation, for any colours -/

/-- **Free reduction, for any colours.**  A letter next to the opposite letter on the same two
strands can be removed anywhere in a coloured braid word without changing its operator: the
braiding operators `B₊` and `B₋` are inverse to each other for strands of different colours as
well.  Here `b` is a label tuple below the colours of the strands at the end of the word. -/
theorem tau_cons_inverse_cons {m : ℕ} (w₁ : List (Fin (m - 1) × Bool)) (i : Fin (m - 1))
    (s : Bool) (w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter (w₁ ++ w₂) n)) :
    tau (w₁ ++ (i, !s) :: (i, s) :: w₂) n a b = tau (w₁ ++ w₂) n a b := by
  have hcol : colourAfter ((i, !s) :: (i, s) :: w₂) n = colourAfter w₂ n := by
    funext x
    simp [colourAfter, Function.comp_apply]
  exact tau_append_cons_cons_cancel w₁ i s w₂ n a b
    (by rw [colourAfter_append_congr w₁ hcol]; exact hb)

/-- Free reduction anywhere in a word does not change the quantum trace of a coloured braid
word, for any colours that come back to their places at the end of the word. -/
theorem quantumTrace_cons_inverse_cons {m : ℕ} (w₁ : List (Fin (m - 1) × Bool))
    (i : Fin (m - 1)) (s : Bool) (w₂ : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ)
    (h : colourAfter (w₁ ++ w₂) n = n) :
    quantumTraceB (w₁ ++ (i, !s) :: (i, s) :: w₂) n = quantumTraceB (w₁ ++ w₂) n := by
  have h' : colourAfter (w₁ ++ (i, !s) :: (i, s) :: w₂) n = n := by
    refine Eq.trans ?_ h
    refine colourAfter_append_congr w₁ ?_
    funext x
    simp [colourAfter, Function.comp_apply]
  rw [quantumTraceB_eq_sum_tau _ _ h', quantumTraceB_eq_sum_tau _ _ h]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [tau_cons_inverse_cons w₁ i s w₂ n a a (by rw [h]; exact ha)]

/-- **Far commutation, for any colours.**  Two neighbouring letters on disjoint pairs of strands
can be exchanged anywhere in a coloured braid word without changing its operator.  Here `b` is
a label tuple below the colours of the strands at the end of the word. -/
theorem tau_far_comm {m : ℕ} (w₁ : List (Fin (m - 1) × Bool)) (g h : Fin (m - 1) × Bool)
    (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1) (w₂ : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) (hb : b ∈ states (colourAfter (w₁ ++ g :: h :: w₂) n)) :
    tau (w₁ ++ g :: h :: w₂) n a b = tau (w₁ ++ h :: g :: w₂) n a b :=
  tau_append_cons_cons_comm w₁ g h hgh w₂ n a b hb

/-- Far commutation anywhere in a word does not change the quantum trace of a coloured braid
word, for any colours that come back to their places at the end of the word. -/
theorem quantumTrace_far_comm {m : ℕ} (w₁ : List (Fin (m - 1) × Bool))
    (g h : Fin (m - 1) × Bool) (hgh : (g.1 : ℕ) + 1 < h.1 ∨ (h.1 : ℕ) + 1 < g.1)
    (w₂ : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ)
    (hn : colourAfter (w₁ ++ g :: h :: w₂) n = n) :
    quantumTraceB (w₁ ++ g :: h :: w₂) n = quantumTraceB (w₁ ++ h :: g :: w₂) n :=
  quantumTrace_append_cons_cons_comm w₁ g h hgh w₂ n hn

/-- **The inverse of a generator undoes the generator, for any two colours.**  On two strands of
colours `n₁`, `n₂` the word `σ₀⁻¹ σ₀`, in which the generator acts first, by `B₊(n₁, n₂)`, and
its inverse acts last, by `B₋(n₂, n₁)`, has the operator of the empty word: the entry from
`e_a ⊗ e_b` to `e_c ⊗ e_d` is `1` if `(c, d) = (a, b)` and `0` otherwise. -/
theorem tau_inverse_generator_mul_generator (n₁ n₂ a b c d : ℕ) (ha : a < n₁) (hb : b < n₂)
    (hd : d < n₂) :
    tau (m := 2) [(0, false), (0, true)] ![n₁, n₂] ![a, b] ![c, d] =
      if c = a ∧ d = b then 1 else 0 := by
  rw [tau_pair_eq _ _ _ _ _ (pair_mem_states ha hb), colourAfter_cons_pair, colourAfter_nil_eq]
  have hcol : (![(![n₁, n₂] : Fin 2 → ℕ) 1, (![n₁, n₂] : Fin 2 → ℕ) 0] : Fin 2 → ℕ) =
      ![n₂, n₁] := rfl
  rw [hcol, sum_states_pair]
  simp only [letterEntry_pair]
  exact (sum_bPlus_mul_bMinus n₁ n₂ a b c d ha hd).trans
    (if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl)

/-- **A generator undoes its inverse, for any two colours.**  On two strands of colours `n₁`,
`n₂` the word `σ₀ σ₀⁻¹`, in which the inverse of the generator acts first, by `B₋(n₁, n₂)`, and
the generator acts last, by `B₊(n₂, n₁)`, has the operator of the empty word. -/
theorem tau_generator_mul_inverse_generator (n₁ n₂ a b c d : ℕ) (ha : a < n₁) (hb : b < n₂)
    (hc : c < n₁) :
    tau (m := 2) [(0, true), (0, false)] ![n₁, n₂] ![a, b] ![c, d] =
      if c = a ∧ d = b then 1 else 0 := by
  rw [tau_pair_eq _ _ _ _ _ (pair_mem_states ha hb), colourAfter_cons_pair, colourAfter_nil_eq]
  have hcol : (![(![n₁, n₂] : Fin 2 → ℕ) 1, (![n₁, n₂] : Fin 2 → ℕ) 0] : Fin 2 → ℕ) =
      ![n₂, n₁] := rfl
  rw [hcol, sum_states_pair]
  simp only [letterEntry_pair]
  exact (sum_bMinus_mul_bPlus n₁ n₂ a b c d hb hc).trans
    (if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl)

/-- For any two colours a generator followed by its inverse, in either order, has the quantum
trace `[n₁] [n₂]` of the unlink with these colours. -/
theorem quantumTrace_generator_inverse_eq (n₁ n₂ : ℕ) (s : Bool) :
    quantumTraceB (m := 2) [(0, s), (0, !s)] ![n₁, n₂] =
      QuantumGroup.qInt v n₁ * QuantumGroup.qInt v n₂ := by
  have hnil := quantumTrace_nil_eq (m := 2) ![n₁, n₂]
  rw [Fin.prod_univ_two] at hnil
  have hnil' : QuantumGroup.qInt v n₁ * QuantumGroup.qInt v n₂ =
      quantumTraceB (m := 2) [] ![n₁, n₂] := hnil.symm
  rw [hnil', quantumTraceB_eq_sum_tau ([(0, s), (0, !s)] : List (Fin (2 - 1) × Bool)) ![n₁, n₂]
      (colourAfter_pair_pair _ _ n₁ n₂),
    quantumTraceB_eq_sum_tau ([] : List (Fin (2 - 1) × Bool)) ![n₁, n₂] (colourAfter_nil_eq _),
    sum_states_pair, sum_states_pair]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  refine congrArg (· * _) ?_
  have h1 : tau (m := 2) [] ![n₁, n₂] ![i, j] ![i, j] = 1 := by simp [tau]
  rw [h1]
  cases s
  · exact (tau_inverse_generator_mul_generator n₁ n₂ i j i j hi hj hj).trans (if_pos ⟨rfl, rfl⟩)
  · exact (tau_generator_mul_inverse_generator n₁ n₂ i j i j hi hj hi).trans (if_pos ⟨rfl, rfl⟩)

/-! ### Weight and conjugation, for any colours -/

/-- The colours of the positions at the end of a word are a rearrangement of the colours at the
start: their sum is the same. -/
theorem sum_colourAfter {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    ∑ i, colourAfter w n i = ∑ i, n i := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [colourAfter, ← ih]
    exact Equiv.sum_comp (Equiv.swap (leftStrand g.1) (rightStrand g.1)) (colourAfter w n)

/-- The operator of a letter preserves the weight: its entry from the label tuple `a` to the
label tuple `b` is zero unless the labels of `a` and of `b` have the same sum. -/
theorem sum_eq_of_letterEntry_ne_zero {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (h : letterEntry g n a b ≠ 0) : ∑ i, a i = ∑ i, b i := by
  have hrest : ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j := by
    by_contra hrest
    exact h (if_neg hrest)
  have hlr : rightStrand g.1 ≠ leftStrand g.1 := by
    intro h'
    have := congrArg Fin.val h'
    simp [leftStrand, rightStrand] at this
  have hpair : b (leftStrand g.1) + b (rightStrand g.1) =
      a (leftStrand g.1) + a (rightStrand g.1) := by
    unfold letterEntry at h
    split_ifs at h with h1
    · by_contra hne
      exact h (if_neg fun hc => hne hc.2)
    · by_contra hne
      exact h (if_neg fun hc => hne hc.2)
  have hsplit : ∀ f : Fin m → ℕ, ∑ i, f i = f (leftStrand g.1) + f (rightStrand g.1) +
      ∑ i ∈ (Finset.univ.erase (leftStrand g.1)).erase (rightStrand g.1), f i := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (leftStrand g.1)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlr, Finset.mem_univ _⟩), add_assoc]
  rw [hsplit a, hsplit b, hpair]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hi
  exact (hrest i hi.2.1 hi.1).symm

/-- **The operator of a braid word preserves the weight**: the entry of `τ(w)` from the label
tuple `a` to the label tuple `b` is zero unless the labels of `a` and of `b` have the same
sum. -/
theorem sum_eq_of_tau_ne_zero {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (h : tau w n a b ≠ 0) : ∑ i, a i = ∑ i, b i := by
  induction w generalizing b with
  | nil =>
    rw [tau] at h
    split_ifs at h with hab
    · rw [hab]
    · exact absurd rfl h
  | cons g w ih =>
    rw [tau_cons_eq] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [ih c (left_ne_zero_of_mul hc)]
    exact sum_eq_of_letterEntry_ne_zero g _ c b (right_ne_zero_of_mul hc)

/-- **The quantum trace does not change under conjugation, for any colours**: if the colours
`n` come back to their places at the end of the word `w₁ w₂`, then `w₁ w₂` with the colours `n`
and `w₂ w₁` with the colours that `w₂` leaves, two words with the same closure, have the same
quantum trace. -/
theorem quantumTrace_append_comm_of_colourAfter {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ) (h : colourAfter (w₁ ++ w₂) n = n) :
    quantumTraceB (w₁ ++ w₂) n = quantumTraceB (w₂ ++ w₁) (colourAfter w₂ n) := by
  have h1 : colourAfter w₁ (colourAfter w₂ n) = n := by
    rw [← colourAfter_append_eq]
    exact h
  have h2 : colourAfter (w₂ ++ w₁) (colourAfter w₂ n) = colourAfter w₂ n := by
    rw [colourAfter_append_eq, h1]
  have hL : quantumTraceB (w₁ ++ w₂) n = ∑ a ∈ states n, ∑ c ∈ states (colourAfter w₂ n),
      tau w₂ n a c * tau w₁ (colourAfter w₂ n) c a *
        T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
    rw [quantumTraceB_eq_sum_tau _ _ h]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [tau_append_eq w₁ w₂ n a a (by rw [h]; exact ha), Finset.sum_mul]
  have hR : quantumTraceB (w₂ ++ w₁) (colourAfter w₂ n) =
      ∑ c ∈ states (colourAfter w₂ n), ∑ a ∈ states n,
        tau w₁ (colourAfter w₂ n) c a * tau w₂ n a c *
          T (-(2 * ∑ i, (((colourAfter w₂ n i : ℕ) : ℤ) - 1 - 2 * (c i : ℤ)))) := by
    rw [quantumTraceB_eq_sum_tau _ _ h2]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [tau_append_eq w₂ w₁ (colourAfter w₂ n) c c (by rw [h2]; exact hc), h1, Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : tau w₂ n a c = 0
  · rw [h0, zero_mul, zero_mul, mul_zero, zero_mul]
  · have hac := sum_eq_of_tau_ne_zero w₂ n a c h0
    have hn := sum_colourAfter w₂ n
    have hexp : ∑ i, (((colourAfter w₂ n i : ℕ) : ℤ) - 1 - 2 * (c i : ℤ)) =
        ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hn' : ∑ i, ((colourAfter w₂ n i : ℕ) : ℤ) = ∑ i, (n i : ℤ) := by exact_mod_cast hn
      have hac' : ∑ i, (a i : ℤ) = ∑ i, (c i : ℤ) := by exact_mod_cast hac
      rw [hn', hac']
    rw [hexp, mul_comm (tau w₂ n a c)]

/-! ### One more strand, and stabilisation for any colours -/

/-- A sum over the states of `m + 1` strands is a sum over the states of the first `m` strands
and the labels of the last strand. -/
theorem sum_states_snoc {M : Type*} [AddCommMonoid M] {m : ℕ} (n : Fin m → ℕ) (x : ℕ)
    (f : (Fin (m + 1) → ℕ) → M) :
    ∑ a ∈ states (Fin.snoc n x : Fin (m + 1) → ℕ), f a =
      ∑ e ∈ states n, ∑ u ∈ range x, f (Fin.snoc e u : Fin (m + 1) → ℕ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun a => (Fin.init a, a (Fin.last m)))
    (fun p => (Fin.snoc p.1 p.2 : Fin (m + 1) → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_states_iff] at ha
    rw [Finset.mem_product, mem_states_iff, Finset.mem_range]
    refine ⟨fun j => ?_, ?_⟩
    · have h := ha (Fin.castSucc j)
      rwa [Fin.snoc_castSucc] at h
    · have h := ha (Fin.last m)
      rwa [Fin.snoc_last] at h
  · intro p hp
    rw [Finset.mem_product, mem_states_iff, Finset.mem_range] at hp
    rw [mem_states_iff]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hp.2
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hp.1 i
  · intro a _
    exact Fin.snoc_init_self a
  · intro p _
    ext
    · simp [Fin.init_snoc]
    · simp
  · intro a _
    rw [Fin.snoc_init_self]

/-- The colours at the end of a word read on one more strand: the new strand keeps its
colour. -/
theorem colourAfter_inclWord {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → α) (x : α) :
    colourAfter (inclWord w) (Fin.snoc n x : Fin (m + 1) → α) =
      (Fin.snoc (colourAfter w n) x : Fin (m + 1) → α) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hcons : inclWord (g :: w) = (⟨g.1.val, by omega⟩, g.2) :: inclWord w := rfl
    rw [hcons, colourAfter, ih, colourAfter]
    have hl : leftStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
        Fin.castSucc (leftStrand g.1) := rfl
    have hr : rightStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
        Fin.castSucc (rightStrand g.1) := rfl
    rw [hl, hr]
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h1 : Equiv.swap (Fin.castSucc (leftStrand g.1)) (Fin.castSucc (rightStrand g.1))
          (Fin.last m) = Fin.last m :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne'
      rw [Function.comp_apply, h1, Fin.snoc_last, Fin.snoc_last]
    · have h1 : Equiv.swap (Fin.castSucc (leftStrand g.1)) (Fin.castSucc (rightStrand g.1))
          (Fin.castSucc i) = Fin.castSucc (Equiv.swap (leftStrand g.1) (rightStrand g.1) i) :=
        (Fin.castSucc_injective m).swap_apply _ _ _
      rw [Function.comp_apply, h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]

/-- The operator of a letter read on one more strand does not touch the new strand. -/
theorem letterEntry_snoc {m : ℕ} (g : Fin (m - 1) × Bool) (n e b : Fin m → ℕ) (x u z : ℕ) :
    letterEntry (m := m + 1) (⟨g.1.val, by omega⟩, g.2) (Fin.snoc n x : Fin (m + 1) → ℕ)
        (Fin.snoc e u : Fin (m + 1) → ℕ) (Fin.snoc b z : Fin (m + 1) → ℕ) =
      if u = z then letterEntry g n e b else 0 := by
  have hl : leftStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
      Fin.castSucc (leftStrand g.1) := rfl
  have hr : rightStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
      Fin.castSucc (rightStrand g.1) := rfl
  have hiff : (∀ j : Fin (m + 1), j ≠ Fin.castSucc (leftStrand g.1) →
      j ≠ Fin.castSucc (rightStrand g.1) →
        (Fin.snoc b z : Fin (m + 1) → ℕ) j = (Fin.snoc e u : Fin (m + 1) → ℕ) j) ↔
      u = z ∧ ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = e j := by
    constructor
    · intro h
      refine ⟨?_, fun j h1 h2 => ?_⟩
      · have h0 := h (Fin.last m) (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne'
        rw [Fin.snoc_last, Fin.snoc_last] at h0
        exact h0.symm
      · have h0 := h (Fin.castSucc j) (fun h' => h1 (Fin.castSucc_injective _ h'))
          (fun h' => h2 (Fin.castSucc_injective _ h'))
        rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h0
    · rintro ⟨huz, h⟩ j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _ _
        rw [Fin.snoc_last, Fin.snoc_last, huz]
      · intro h1 h2
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h i (fun h' => h1 (by rw [h'])) (fun h' => h2 (by rw [h']))
  unfold letterEntry
  simp only [hl, hr]
  rw [if_congr hiff rfl rfl]
  simp only [Fin.snoc_castSucc]
  by_cases huz : u = z
  · rw [if_pos huz]
    by_cases h : ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = e j
    · rw [if_pos ⟨huz, h⟩, if_pos h]
    · rw [if_neg fun h' => h h'.2, if_neg h]
  · rw [if_neg huz, if_neg fun h' => huz h'.1]

/-- **A strand that a word does not touch carries its label through**: the operator of a word
on `m` strands, read on `m + 1` strands, is the operator of the word on the first `m` labels
and the identity on the last label. -/
theorem tau_inclWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n c b : Fin m → ℕ)
    (x y z : ℕ) (hy : y < x) :
    tau (inclWord w) (Fin.snoc n x : Fin (m + 1) → ℕ) (Fin.snoc c y : Fin (m + 1) → ℕ)
        (Fin.snoc b z : Fin (m + 1) → ℕ) =
      if y = z then tau w n c b else 0 := by
  induction w generalizing b z with
  | nil =>
    have hnil : inclWord ([] : List (Fin (m - 1) × Bool)) = [] := rfl
    rw [hnil, tau, tau]
    by_cases hyz : y = z
    · rw [if_pos hyz]
      refine if_congr ?_ rfl rfl
      rw [Fin.snoc_inj]
      exact ⟨fun h => h.1, fun h => ⟨h, hyz⟩⟩
    · rw [if_neg hyz, if_neg]
      rw [Fin.snoc_inj]
      exact fun h => hyz h.2
  | cons g w ih =>
    have hcons : inclWord (g :: w) = (⟨g.1.val, by omega⟩, g.2) :: inclWord w := rfl
    rw [hcons, tau_cons_eq, colourAfter_inclWord, sum_states_snoc, tau_cons_eq]
    have hterm : ∀ e ∈ states (colourAfter w n), ∑ u ∈ range x,
        tau (inclWord w) (Fin.snoc n x : Fin (m + 1) → ℕ) (Fin.snoc c y : Fin (m + 1) → ℕ)
            (Fin.snoc e u : Fin (m + 1) → ℕ) *
          letterEntry (m := m + 1) (⟨g.1.val, by omega⟩, g.2)
            (Fin.snoc (colourAfter w n) x : Fin (m + 1) → ℕ)
            (Fin.snoc e u : Fin (m + 1) → ℕ) (Fin.snoc b z : Fin (m + 1) → ℕ) =
        if y = z then tau w n c e * letterEntry g (colourAfter w n) e b else 0 := by
      intro e _
      rw [Finset.sum_eq_single y]
      · rw [ih, letterEntry_snoc, if_pos rfl, mul_ite, mul_zero]
      · intro u _ hu
        rw [ih, if_neg (Ne.symm hu), zero_mul]
      · intro h
        exact absurd (Finset.mem_range.2 hy) h
    rw [Finset.sum_congr rfl hterm]
    by_cases hyz : y = z
    · simp only [if_pos hyz]
    · simp only [if_neg hyz, Finset.sum_const_zero]

/-- **An unknot split off.**  Reading a braid word on one more strand, which adds to the closed
braid an unknot that is not linked with the rest, multiplies the quantum trace by the quantum
integer `[x]` of the colour `x` of the new strand, when the colours of the word come back to
their places. -/
theorem quantumTrace_inclWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) (x : ℕ)
    (hn : colourAfter w n = n) :
    quantumTraceB (inclWord w) (Fin.snoc n x : Fin (m + 1) → ℕ) =
      quantumTraceB w n * QuantumGroup.qInt v x := by
  have hn' : colourAfter (inclWord w) (Fin.snoc n x : Fin (m + 1) → ℕ) =
      (Fin.snoc n x : Fin (m + 1) → ℕ) := by
    rw [colourAfter_inclWord, hn]
  rw [quantumTraceB_eq_sum_tau _ _ hn', quantumTraceB_eq_sum_tau _ _ hn, sum_states_snoc,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_T_eq_qInt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [tau_inclWord w n a a x y y (Finset.mem_range.1 hy), if_pos rfl, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [mul_add, neg_add, T_add, mul_assoc]

/-- The operator of the letter on the last two of `m + 2` strands: the identity on the first
`m` labels and the braiding operator on the last two. -/
theorem letterEntry_last_snoc {m : ℕ} (s : Bool) (n a c : Fin (m + 1) → ℕ) (x y z : ℕ) :
    letterEntry ((Fin.last m : Fin (m + 2 - 1)), s) (Fin.snoc n x : Fin (m + 2) → ℕ)
        (Fin.snoc a y : Fin (m + 2) → ℕ) (Fin.snoc c z : Fin (m + 2) → ℕ) =
      if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
        (if s then bPlus else bMinus) (n (Fin.last m)) x (a (Fin.last m)) y (c (Fin.last m)) z
      else 0 := by
  have hl : leftStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) =
      Fin.castSucc (Fin.last m) := rfl
  have hr : rightStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) = Fin.last (m + 1) := rfl
  have hiff : (∀ j : Fin (m + 2), j ≠ leftStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) →
      j ≠ rightStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) →
        (Fin.snoc c z : Fin (m + 2) → ℕ) j = (Fin.snoc a y : Fin (m + 2) → ℕ) j) ↔
      ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i := by
    rw [hl, hr]
    constructor
    · intro h i hi
      have h0 := h (Fin.castSucc i) (fun h' => hi (Fin.castSucc_injective _ h'))
        (Fin.castSucc_lt_last i).ne
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h0
    · intro h j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _ h2
        exact absurd rfl h2
      · intro h1 _
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h i fun h' => h1 (by rw [h'])
  unfold letterEntry
  rw [if_congr hiff rfl rfl, crossingPlus_eq_bPlus, crossingMinus_eq_bMinus]
  simp only [hl, hr, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Stabilisation, for any colours.**  Let the colours `n` of the `m + 1` strands of a braid
word `w` come back to their places at the end of the word.  A stabilisation of `w`, which adds a
strand with the colour `N` of the last strand and one crossing of the two, and so a kink to the
component of the last strand of the closed braid, multiplies the quantum trace by
`T^(-(N² - 1))` if the new crossing is positive and by `T^(N² - 1)` if it is negative. -/
theorem quantumTrace_stabWord_of_colourAfter {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (s : Bool) (n : Fin (m + 1) → ℕ) (h : colourAfter w n = n) :
    quantumTraceB (stabWord w s) (Fin.snoc n (n (Fin.last m)) : Fin (m + 2) → ℕ) =
      T (-(((n (Fin.last m) : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) * quantumTraceB w n := by
  set N : ℕ := n (Fin.last m) with hN
  have hstab : stabWord w s =
      (inclWord w : List (Fin (m + 2 - 1) × Bool)) ++
        ([(Fin.last m, s)] : List (Fin (m + 2 - 1) × Bool)) := rfl
  have hcol1 : colourAfter ([(Fin.last m, s)] : List (Fin (m + 2 - 1) × Bool))
      (Fin.snoc n N : Fin (m + 2) → ℕ) = (Fin.snoc n N : Fin (m + 2) → ℕ) := by
    have hl : leftStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) =
        Fin.castSucc (Fin.last m) := rfl
    have hr : rightStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) = Fin.last (m + 1) := rfl
    rw [colourAfter, colourAfter, hl, hr]
    funext j
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, Fin.snoc_last, Fin.snoc_castSucc]
    · rw [h2, Fin.snoc_last, Fin.snoc_castSucc]
    · rfl
  have hcolw : colourAfter (inclWord w : List (Fin (m + 2 - 1) × Bool))
      (Fin.snoc n N : Fin (m + 2) → ℕ) = (Fin.snoc n N : Fin (m + 2) → ℕ) := by
    have h1 := colourAfter_inclWord w n N
    rw [h] at h1
    exact h1
  have htau : ∀ (c a : Fin (m + 1) → ℕ) (y z : ℕ), z < N →
      tau (inclWord w : List (Fin (m + 2 - 1) × Bool)) (Fin.snoc n N : Fin (m + 2) → ℕ)
          (Fin.snoc c z : Fin (m + 2) → ℕ) (Fin.snoc a y : Fin (m + 2) → ℕ) =
        if z = y then tau w n c a else 0 :=
    fun c a y z hz => tau_inclWord w n c a N z y hz
  have hF : ∀ a c : ℕ, a < N → c < N →
      ∑ y ∈ range N, (if s then bPlus else bMinus) N N a y c y *
          T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) =
        if c = a then T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) else 0 := by
    intro a c ha hc
    cases s
    · have h1 := sum_bMinus_mul_T N a c ha hc
      simp only [Bool.false_eq_true, if_false, cond_false]
      rw [h1]
      congr 2
      ring
    · have h1 := sum_bPlus_mul_T N a c ha hc
      simp only [if_true, cond_true]
      rw [h1]
      congr 2
      ring
  have hentry : ∀ a ∈ states n, ∀ y ∈ range N,
      tau (stabWord w s) (Fin.snoc n N : Fin (m + 2) → ℕ) (Fin.snoc a y : Fin (m + 2) → ℕ)
          (Fin.snoc a y : Fin (m + 2) → ℕ) =
        ∑ c ∈ states n, (if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
          (if s then bPlus else bMinus) N N (a (Fin.last m)) y (c (Fin.last m)) y else 0) *
            tau w n c a := by
    intro a ha y hy
    have hay : (Fin.snoc a y : Fin (m + 2) → ℕ) ∈ states (Fin.snoc n N : Fin (m + 2) → ℕ) := by
      rw [mem_states_iff] at ha ⊢
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact Finset.mem_range.1 hy
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ha i
    rw [hstab, tau_append_eq _ _ _ _ _ (by rw [colourAfter_append_eq, hcol1, hcolw]; exact hay),
      hcol1, sum_states_snoc]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [tau_singleton_eq _ _ _ _ hay, htau _ _ _ _ (Finset.mem_range.1 hy), if_pos rfl,
        letterEntry_last_snoc]
    · intro z hz hzy
      rw [htau _ _ _ _ (Finset.mem_range.1 hz), if_neg hzy, mul_zero]
    · intro hy'
      exact absurd hy hy'
  have hexp : ∀ (a : Fin (m + 1) → ℕ) (y : ℕ),
      ∑ i : Fin (m + 2), ((((Fin.snoc n N : Fin (m + 2) → ℕ) i : ℕ) : ℤ) - 1 -
          2 * (((Fin.snoc a y : Fin (m + 2) → ℕ) i : ℕ) : ℤ)) =
        ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ)) + ((N : ℤ) - 1 - 2 * (y : ℤ)) := by
    intro a y
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hcols : colourAfter (stabWord w s) (Fin.snoc n N : Fin (m + 2) → ℕ) =
      (Fin.snoc n N : Fin (m + 2) → ℕ) := by
    rw [hstab, colourAfter_append_eq, hcol1, hcolw]
  rw [quantumTraceB_eq_sum_tau _ _ hcols, quantumTraceB_eq_sum_tau _ _ h, sum_states_snoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hterm : ∀ y ∈ range N,
      tau (stabWord w s) (Fin.snoc n N : Fin (m + 2) → ℕ) (Fin.snoc a y : Fin (m + 2) → ℕ)
          (Fin.snoc a y : Fin (m + 2) → ℕ) *
        T (-(2 * ∑ i : Fin (m + 2), ((((Fin.snoc n N : Fin (m + 2) → ℕ) i : ℕ) : ℤ) - 1 -
          2 * (((Fin.snoc a y : Fin (m + 2) → ℕ) i : ℕ) : ℤ)))) =
      ∑ c ∈ states n, (if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
          (if s then bPlus else bMinus) N N (a (Fin.last m)) y (c (Fin.last m)) y *
            T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) else 0) *
          (tau w n c a * T (-(2 * ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ))))) := by
    intro y hy
    rw [hentry a ha y hy, hexp, mul_add, neg_add, T_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcond : ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i
    · simp only [if_pos hcond]
      ring
    · simp only [if_neg hcond, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hc : ∀ c ∈ states n, ∑ y ∈ range N,
      (if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
          (if s then bPlus else bMinus) N N (a (Fin.last m)) y (c (Fin.last m)) y *
            T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) else 0) *
          (tau w n c a * T (-(2 * ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ))))) =
      if c = a then T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
        (tau w n a a * T (-(2 * ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ))))) else 0 := by
    intro c hc
    rw [← Finset.sum_mul]
    by_cases hcond : ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i
    · simp only [if_pos hcond]
      rw [hF _ _ (mem_states_iff.1 ha (Fin.last m)) (mem_states_iff.1 hc (Fin.last m))]
      by_cases hlast : c (Fin.last m) = a (Fin.last m)
      · have hca : c = a := by
          funext i
          by_cases hi : i = Fin.last m
          · rw [hi, hlast]
          · exact hcond i hi
        rw [if_pos hlast, if_pos hca, hca]
      · rw [if_neg hlast, if_neg fun hca => hlast (by rw [hca]), zero_mul]
    · simp only [if_neg hcond, Finset.sum_const_zero, zero_mul]
      rw [if_neg fun hca => hcond fun i _ => by rw [hca]]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (states n) a, if_pos ha]

/-- **A kink next to an unknot, for any colours.**  The closed braid of the last generator on
three strands, or of its inverse, is an unknot with colour `n₁` and, not linked with it, an
unknot with one kink and colour `n₂`: its quantum trace is `[n₁] [n₂]` times the factor
`T^(∓(n₂² - 1))` of the kink. -/
theorem quantumTrace_unknot_kink (n₁ n₂ : ℕ) (s : Bool) :
    quantumTraceB (m := 3) [(1, s)] ![n₁, n₂, n₂] =
      T (-(((n₂ : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
        (QuantumGroup.qInt v n₁ * QuantumGroup.qInt v n₂) := by
  have h := quantumTrace_stabWord_of_colourAfter (m := 1) [] s ![n₁, n₂] rfl
  have hn : (Fin.snoc (![n₁, n₂] : Fin 2 → ℕ) ((![n₁, n₂] : Fin 2 → ℕ) (Fin.last 1)) :
      Fin 3 → ℕ) = ![n₁, n₂, n₂] := by
    funext i
    fin_cases i <;> rfl
  have hw : stabWord (m := 1) [] s = [(1, s)] := rfl
  have hlast : (![n₁, n₂] : Fin 2 → ℕ) (Fin.last 1) = n₂ := rfl
  rw [hn, hw, hlast, quantumTrace_nil_eq, Fin.prod_univ_two] at h
  exact h

/-! ### Colours `0` and `1`, and kinks -/

/-- When all strands carry the colour `1` of the trivial module, the quantum trace of every
braid word is `1`. -/
theorem quantumTrace_colour_one {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB w (fun _ => 1) = 1 := by
  have hst : states (fun _ : Fin m => 1) = {fun _ => 0} := by
    ext a
    rw [mem_states_iff, Finset.mem_singleton]
    constructor
    · intro h
      funext j
      have := h j
      omega
    · rintro rfl j
      exact Nat.zero_lt_one
  have htau : ∀ w : List (Fin (m - 1) × Bool),
      tau w (fun _ => 1) (fun _ => 0) (fun _ => 0) = 1 := by
    intro w
    induction w with
    | nil => simp [tau]
    | cons g w ih =>
      rw [tau_cons_eq, colourAfter_const_eq, hst, Finset.sum_singleton, ih, one_mul, letterEntry,
        if_pos (fun _ _ _ => rfl), crossingPlus_eq_bPlus, crossingMinus_eq_bMinus]
      cases g.2 <;> simp [bPlus, bMinus, fPlus_at_zero, fMinus_at_zero]
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_const_eq w 1), hst, Finset.sum_singleton, htau,
    one_mul]
  simp

/-- The quantum trace of a braid word vanishes as soon as one strand carries the colour `0` of
the zero module. -/
theorem quantumTrace_eq_zero_of_colour_zero {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ) (k : Fin m) (hk : n k = 0) : quantumTraceB w n = 0 := by
  have hst : states n = ∅ := by
    rw [states, Fintype.piFinset_eq_empty]
    exact ⟨k, by rw [hk, Finset.range_zero]⟩
  rw [quantumTraceB, hst, Finset.sum_empty]

/-- The exponent sum of a stabilised word. -/
theorem wordExponent_stabWord {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    wordExponent (stabWord w s) = wordExponent w + (bif s then 1 else -1) := by
  simp [wordExponent, stabWord, Function.comp_def]

/-- When all strands carry the colour `N`, a stabilisation of a braid word, which adds a strand
and one crossing of it with the last strand, and so a kink to the closed braid, multiplies the
quantum trace by `T^(-(N² - 1))` if the new crossing is positive and by `T^(N² - 1)` if it is
negative: the factor of one unit of framing. -/
theorem quantumTrace_stabWord (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    quantumTraceB (stabWord w s) (fun _ : Fin (m + 2) => N) =
      T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
        quantumTraceB w (fun _ : Fin (m + 1) => N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [quantumTrace_eq_zero_of_colour_zero _ _ 0 rfl, quantumTrace_eq_zero_of_colour_zero _ _ 0 rfl,
      mul_zero]
  · rw [quantumTrace_eq_unnormalized N (m + 2) hN (by omega),
      quantumTrace_eq_unnormalized N (m + 1) hN (by omega), unnormalized_stabWord,
      wordExponent_stabWord, ← mul_assoc, ← T_add]
    congr 2
    ring

/-- The quantum trace of one crossing of two strands of colour `N`, of either sign: the value
`[N]` of the unknot times `T^(-(N² - 1))` for the generator and `T^(N² - 1)` for its inverse. -/
theorem quantumTrace_kink (N : ℕ) (s : Bool) :
    quantumTraceB (m := 2) [(0, s)] (fun _ => N) =
      T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) * QuantumGroup.qInt v N := by
  have h : quantumTraceB (m := 2) [(0, s)] (fun _ => N) =
      T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
        quantumTraceB (m := 1) [] (fun _ => N) := quantumTrace_stabWord N 0 [] s
  rw [h, quantumTrace_nil_eq]
  simp

/-- The closed braid of `σ₀ σ₁⁻¹` on three strands is an unknot with a positive and a negative
kink, whose framings cancel: for every colour `N` its quantum trace is the value `[N]` of the
closed braid of the trivial braid on one strand. -/
theorem quantumTrace_opposite_kinks (N : ℕ) :
    quantumTraceB (m := 3) [(0, true), (1, false)] (fun _ => N) = QuantumGroup.qInt v N := by
  have h : quantumTraceB (m := 3) [(0, true), (1, false)] (fun _ => N) =
      T (-(((N : ℤ) ^ 2 - 1) * (bif false then 1 else -1))) *
        quantumTraceB (m := 2) [(0, true)] (fun _ => N) :=
    quantumTrace_stabWord N 1 [(0, true)] false
  rw [h, quantumTrace_kink N true, ← mul_assoc, ← T_add]
  simp

/-- The closed braid of `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands is a right-handed trefoil whose
blackboard framing is `0`: three positive crossings and three negative kinks.  For the colour
`2` its quantum trace is `[2] (t + t³ - t⁴)` with `t = T⁴`: the value `[2]` of the unknot times
the Jones polynomial of the right-handed trefoil. -/
theorem quantumTrace_trefoil_framing_zero :
    quantumTraceB (m := 5)
        [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] (fun _ => 2) =
      (T 2 + T (-2)) * (T 4 + T 12 - T 16) := by
  have h3 : quantumTraceB (m := 5)
      [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] (fun _ => 2) =
      T (-((((2 : ℕ) : ℤ) ^ 2 - 1) * (bif false then 1 else -1))) * quantumTraceB (m := 4)
        [(0, true), (0, true), (0, true), (1, false), (2, false)] (fun _ => 2) :=
    quantumTrace_stabWord 2 3 [(0, true), (0, true), (0, true), (1, false), (2, false)] false
  have h2 : quantumTraceB (m := 4)
      [(0, true), (0, true), (0, true), (1, false), (2, false)] (fun _ => 2) =
      T (-((((2 : ℕ) : ℤ) ^ 2 - 1) * (bif false then 1 else -1))) * quantumTraceB (m := 3)
        [(0, true), (0, true), (0, true), (1, false)] (fun _ => 2) :=
    quantumTrace_stabWord 2 2 [(0, true), (0, true), (0, true), (1, false)] false
  have h1 : quantumTraceB (m := 3) [(0, true), (0, true), (0, true), (1, false)] (fun _ => 2) =
      T (-((((2 : ℕ) : ℤ) ^ 2 - 1) * (bif false then 1 else -1))) * quantumTraceB (m := 2)
        [(0, true), (0, true), (0, true)] (fun _ => 2) :=
    quantumTrace_stabWord 2 1 [(0, true), (0, true), (0, true)] false
  have h0 : quantumTraceB (m := 2) [(0, true), (0, true), (0, true)] (fun _ => 2) =
      T (-9) * (T 2 + T (-2)) * (T 4 + T 12 - T 16) := by
    rw [← quantumTrace_trefoil_two]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h3, h2, h1, h0]
  simp only [← mul_assoc, ← T_add]
  norm_num

/-! ### The colours as variables -/

/-- **The quantum trace is `q`-holonomic in the colours.**  For a braid word on `m` strands
whose colours are read from the variables of the components of its closure, through a map `col`
that the word carries to itself, the quantum trace, as a function of these variables, with its
values read in a commutative algebra `R` over `ℤ[q, q⁻¹]` with a fourth root `s` of `q` and `T`
sent to `s⁻¹`, is a `q`-holonomic function. -/
theorem isQHolonomic_quantumTrace_colours {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) {p : ℕ} (col : Fin m → Fin p)
    (hcol : colourAfter w col = col) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n : Fin p → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹ (quantumTraceB w fun j => n (col j)) :=
  isQHolonomic_quantumTrace s hs col w hcol

/-- **The operator of a braid word, times a power of `K`, is `q`-holonomic in the colours and
the labels.**  For a braid word on `m` strands and an integer `c`, take the entry `τ(w)^b_a`
times `T ^ (c ∑ j, (n j - 1 - 2 a j))`, the factor by which a power of `K` multiplies `e_a`.
As a function of the `m` colours of the strands and of the `2 m` labels of the two basis
vectors, with its values read in a commutative algebra `R` over `ℤ[q, q⁻¹]` with a fourth root
`s` of `q` and `T` sent to `s⁻¹`, it is a `q`-holonomic function of `3 m` variables. -/
theorem isQHolonomic_tau_mul_T {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) {m : ℕ} (c : ℤ)
    (w : List (Fin (m - 1) × Bool)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin m ⊕ (Fin m ⊕ Fin m) → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (tau w (fun j => x (Sum.inl j)) (fun j => x (Sum.inr (Sum.inl j)))
            (fun j => x (Sum.inr (Sum.inr j))) *
          T (c * ∑ j, ((x (Sum.inl j) : ℤ) - 1 - 2 * (x (Sum.inr (Sum.inl j)) : ℤ)))) := by
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  obtain ⟨t, ht⟩ := isUnit_T (R := ℤ) 1
  set u : (FractionRing ℤ[T;T⁻¹])ˣ :=
    Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).toMonoidHom t with hudef
  have hu : (u : FractionRing ℤ[T;T⁻¹]) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) := by
    rw [hudef, Units.coe_map, ht]
    rfl
  have hzpow : ∀ n : ℤ, ((u ^ n : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T n) := by
    intro n
    rw [hudef, ← map_zpow, Units.coe_map, val_zpow_of_val_eq_T ht]
    rfl
  have hroot : ∀ n : ℤ, n ≠ 0 → u⁻¹ ^ n ≠ 1 := by
    intro n hn h
    have h1 : ((u ^ (-n) : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) = 1 := by
      rw [zpow_neg, ← inv_zpow, h, Units.val_one]
    rw [hzpow] at h1
    have h2 : (T (-n) : ℤ[T;T⁻¹]) = 1 := hinj (by rw [map_one]; exact h1)
    exact T_ne_one (neg_ne_zero.2 hn) h2
  have hφ : ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp
      (invert (R := ℤ)).toAlgHom.toRingHom) (T 1) = ((u⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) :
        FractionRing ℤ[T;T⁻¹]) := by
    have h1 := hzpow (-1)
    rw [zpow_neg, zpow_one] at h1
    rw [h1]
    simp
  obtain ⟨F, hF, hFval⟩ := exists_isQMultisum_tau _ hφ hroot (id : Fin m → Fin m) w
  set C : (Fin m ⊕ (Fin m ⊕ Fin m) → ℤ) → FractionRing ℤ[T;T⁻¹] := fun z =>
    ((u⁻¹ ^ (c * ∑ j : Fin m, (z (Sum.inl j) - 1 - 2 * z (Sum.inr (Sum.inl j)))) :
      (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) with hC
  have hCproper : QHolonomic.IsQProper u⁻¹ C :=
    QHolonomic.isQProper_exp_aff u⁻¹ ((QHolonomic.isAff_sum _ _ fun j _ =>
      ((QHolonomic.isAff_coord _).sub (QHolonomic.isAff_const 1)).sub
        ((QHolonomic.isAff_coord _).const_mul 2)).const_mul c)
  have hval : ∀ x : Fin m ⊕ (Fin m ⊕ Fin m) → ℕ,
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (invert (tau w (fun j => x (Sum.inl j)) (fun j => x (Sum.inr (Sum.inl j)))
            (fun j => x (Sum.inr (Sum.inr j))) *
          T (c * ∑ j, ((x (Sum.inl j) : ℤ) - 1 - 2 * (x (Sum.inr (Sum.inl j)) : ℤ))))) =
        F (fun i => (x i : ℤ)) * C fun i => (x i : ℤ) := by
    intro x
    have h := hFval (fun j => x (Sum.inl j)) (fun j => x (Sum.inr (Sum.inl j)))
      (fun j => x (Sum.inr (Sum.inr j)))
    have hx : (Sum.elim (fun i => ((x (Sum.inl i) : ℕ) : ℤ))
        (Sum.elim (fun j => ((x (Sum.inr (Sum.inl j)) : ℕ) : ℤ))
          fun j => ((x (Sum.inr (Sum.inr j)) : ℕ) : ℤ)) : Fin m ⊕ (Fin m ⊕ Fin m) → ℤ) =
        fun i => (x i : ℤ) := by
      funext i
      rcases i with i | i | i <;> rfl
    rw [map_mul, map_mul, ← hx]
    exact congrArg₂ (· * ·) h (map_T _ hφ _)
  have h := QHolonomic.isQHolonomic_eval₂_of_hasGrowth s hs hu
    (hF.mul_isQProper hCproper).hasGrowth.inv hval
  simpa only [QHolonomic.eval₂_inv_eq_eval₂_invert] using h

/-- **The operator of a braid word is `q`-holonomic in the colours and the labels.**  For a
braid word on `m` strands the entry `τ(w)^b_a`, as a function of the `m` colours of the strands
and of the `2 m` labels of the two basis vectors, with its values read in a commutative algebra
`R` over `ℤ[q, q⁻¹]` with a fourth root `s` of `q` and `T` sent to `s⁻¹`, is a `q`-holonomic
function of `3 m` variables. -/
theorem isQHolonomic_tau {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin m ⊕ (Fin m ⊕ Fin m) → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (tau w (fun j => x (Sum.inl j)) (fun j => x (Sum.inr (Sum.inl j)))
          fun j => x (Sum.inr (Sum.inr j))) := by
  have h := isQHolonomic_tau_mul_T s hs 0 w
  simpa only [zero_mul, T_zero, mul_one] using h

/-- **The operator `τ(w) K⁻¹` of a braid word is `q`-holonomic in the colours and the
labels.**  The entry of `τ(w) K⁻¹` from `e_a` to `e_b` is `τ(w)^b_a` times the factor
`T ^ (-2 ∑ j, (n j - 1 - 2 a j))` by which `K⁻¹` multiplies `e_a`; the quantum trace is the sum
of the diagonal entries of this operator.  As a function of the colours and of the labels of
the two basis vectors, read in `R` as above, it is a `q`-holonomic function of `3 m`
variables. -/
theorem isQHolonomic_tau_mul_inverse_K {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin m ⊕ (Fin m ⊕ Fin m) → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (tau w (fun j => x (Sum.inl j)) (fun j => x (Sum.inr (Sum.inl j)))
            (fun j => x (Sum.inr (Sum.inr j))) *
          T (-(2 * ∑ j, ((x (Sum.inl j) : ℤ) - 1 - 2 * (x (Sum.inr (Sum.inl j)) : ℤ))))) := by
  have h := isQHolonomic_tau_mul_T s hs (-2) w
  simpa only [neg_mul] using h

/-- **The entries of the braiding operators are `q`-holonomic.**  The entry of the operator of
a generator (`sg = true`, the braiding operator `B₊(n₁, n₂)`) or of its inverse (the operator
`B₋(n₁, n₂)`) on two strands, from `e_a ⊗ e_b` to `e_c ⊗ e_d`, is a `q`-holonomic function of
the six variables `(n₁, n₂, a, b, c, d)`, with its values read in `R` as above. -/
theorem isQHolonomic_tau_generator {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) (sg : Bool) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (tau (m := 2) [(0, sg)] ![x (Sum.inl 0), x (Sum.inl 1)]
          ![x (Sum.inr (Sum.inl 0)), x (Sum.inr (Sum.inl 1))]
          ![x (Sum.inr (Sum.inr 0)), x (Sum.inr (Sum.inr 1))]) := by
  have h := isQHolonomic_tau s hs (m := 2) [(0, sg)]
  have e : ∀ f : Fin 2 → ℕ, (![f 0, f 1] : Fin 2 → ℕ) = f := fun f => by
    funext j
    fin_cases j <;> rfl
  have key : (fun x : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (tau (m := 2) [(0, sg)] ![x (Sum.inl 0), x (Sum.inl 1)]
          ![x (Sum.inr (Sum.inl 0)), x (Sum.inr (Sum.inl 1))]
          ![x (Sum.inr (Sum.inr 0)), x (Sum.inr (Sum.inr 1))])) =
      fun x : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → ℕ =>
        LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
          (tau (m := 2) [(0, sg)] (fun j => x (Sum.inl j)) (fun j => x (Sum.inr (Sum.inl j)))
            fun j => x (Sum.inr (Sum.inr j))) := by
    funext x
    rw [e fun j => x (Sum.inl j), e fun j => x (Sum.inr (Sum.inl j)),
      e fun j => x (Sum.inr (Sum.inr j))]
  rw [key]
  exact h

/-- The entries of the braiding operator `B₊(n₁, n₂)`, with all natural numbers allowed as
labels, as for the operators on Verma modules, are a `q`-holonomic function of the six
variables `(n₁, n₂, a, b, c, d)`. -/
theorem isQHolonomic_crossingPlus_labels {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 6 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (crossingPlus (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
  isQHolonomic_crossingPlus s hs

/-- The entries of the inverse braiding operator `B₋(n₁, n₂)`, with all natural numbers allowed
as labels, are a `q`-holonomic function of the six variables `(n₁, n₂, a, b, c, d)`. -/
theorem isQHolonomic_crossingMinus_labels {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 6 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (crossingMinus (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
  isQHolonomic_crossingMinus s hs

/-- The coefficient `f₊(n₁, n₂; a, b, k)` is a `q`-holonomic function of its five variables. -/
theorem isQHolonomic_coeffPlus_variables {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 5 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (coeffPlus (x 0) (x 1) (x 2) (x 3) (x 4)) :=
  isQHolonomic_coeffPlus s hs

/-- The coefficient `f₋(n₁, n₂; a, b, k)` is a `q`-holonomic function of its five variables. -/
theorem isQHolonomic_coeffMinus_variables {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) :
    QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 5 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (coeffMinus (x 0) (x 1) (x 2) (x 3) (x 4)) :=
  isQHolonomic_coeffMinus s hs

/-! ### The action on Verma modules -/

/-- The empty word acts on Verma modules by the identity. -/
theorem vermaTau_nil_eq {m : ℕ} (n a b : Fin m → ℕ) :
    vermaTau ([] : List (Fin (m - 1) × Bool)) n a b = if a = b then 1 else 0 := by
  rw [vermaTau]

/-- **The sum in the action on Verma modules is finite**: between two letters only finitely
many label tuples give a nonzero term, so that no infinite sum is replaced by zero. -/
theorem finite_support_vermaTau_mul_letterEntry {m : ℕ} (g : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ) :
    (Function.support fun c => vermaTau w n a c * letterEntry g (colourAfter w n) c b).Finite := by
  refine (Fintype.piFinset fun _ : Fin m => Finset.range (∑ i, a i + 1)).finite_toSet.subset
    fun c hc => ?_
  rw [Function.mem_support] at hc
  refine Finset.mem_coe.2 (mem_piFinset_range_of_sum_eq ?_)
  by_contra hne
  exact hc (by rw [vermaTau_eq_zero_of_sum_ne w n a c (Ne.symm hne), zero_mul])

/-- The recursion for the action of a word on Verma modules, as a finite sum over the label
tuples whose labels are at most the sum of the labels of `a`: the first letter acts last. -/
theorem vermaTau_cons_eq {m : ℕ} (g : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) :
    vermaTau (g :: w) n a b =
      ∑ c ∈ Fintype.piFinset fun _ : Fin m => Finset.range (∑ i, a i + 1),
        vermaTau w n a c * letterEntry g (colourAfter w n) c b :=
  vermaTau_cons_eq_sum g w n a b _ fun _ hc => mem_piFinset_range_of_sum_eq hc

/-- **A letter acts on Verma modules by the braiding operator read for all labels**: the
entries of the action of a word of one letter are the entries of the letter, for arbitrary
label tuples `a` and `b`. -/
theorem vermaTau_singleton_eq {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ) :
    vermaTau [g] n a b = letterEntry g n a b := by
  rw [vermaTau, finsum_eq_single _ a]
  · rw [vermaTau, if_pos rfl, one_mul, colourAfter]
  · intro c hc
    rw [vermaTau, if_neg (Ne.symm hc), zero_mul]

/-- On two strands of colours `n₁` and `n₂` the generator acts on `M(n₁) ⊗ M(n₂)` by the
entries of `B₊(n₁, n₂)`, for all labels `a`, `b`, `c`, `d`. -/
theorem vermaTau_generator_pair (n₁ n₂ a b c d : ℕ) :
    vermaTau (m := 2) [(0, true)] ![n₁, n₂] ![a, b] ![c, d] = crossingPlus n₁ n₂ a b c d := by
  rw [vermaTau_singleton_eq, letterEntry_pair]
  rfl

/-- On two strands of colours `n₁` and `n₂` the inverse generator acts on `M(n₁) ⊗ M(n₂)` by
the entries of `B₋(n₁, n₂)`, for all labels `a`, `b`, `c`, `d`. -/
theorem vermaTau_inverse_generator_pair (n₁ n₂ a b c d : ℕ) :
    vermaTau (m := 2) [(0, false)] ![n₁, n₂] ![a, b] ![c, d] = crossingMinus n₁ n₂ a b c d := by
  rw [vermaTau_singleton_eq, letterEntry_pair]
  rfl

/-- **The action preserves the sum of the labels**: an entry between two label tuples with
different sums is zero. -/
theorem vermaTau_eq_zero_of_sum_labels_ne {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) (h : ∑ i, a i ≠ ∑ i, b i) : vermaTau w n a b = 0 :=
  vermaTau_eq_zero_of_sum_ne w n a b h

/-- **The operator `τ(w)` is the action induced on the finite-dimensional modules.**  Towards
a label tuple `b` below the colours at the end of the word, the entries of the action on Verma
modules are the entries of `τ(w)`, from every label tuple `a`. -/
theorem vermaTau_eq_tau {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter w n)) : vermaTau w n a b = tau w n a b :=
  vermaTau_eq_tau_of_mem w n a b hb

/-- **The finite-dimensional modules are quotients of the Verma modules.**  The action of a
braid word maps a basis vector `e_a` whose label tuple is not below the colours, one of those
that span the kernel of `M(n₁) ⊗ ⋯ ⊗ M(n_m) → V(n₁) ⊗ ⋯ ⊗ V(n_m)`, into the span of the basis
vectors of the same kind for the colours at the end of the word: its coefficient at every
`e_b` with `b` below those colours is zero. -/
theorem vermaTau_eq_zero_of_notMem {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (ha : a ∉ states n) (hb : b ∈ states (colourAfter w n)) : vermaTau w n a b = 0 := by
  rw [vermaTau_eq_tau w n a b hb]
  cases w with
  | nil =>
    rw [tau, if_neg]
    rintro rfl
    exact ha hb
  | cons g w => exact tau_cons_eq_zero_of_notMem g w n a b ha

/-- **The Verma modules are larger than the finite-dimensional modules.**  On strands of
colours `1` and `2` the inverse generator maps `e_1 ⊗ e_0`, which vanishes in `V(1) ⊗ V(2)`,
to a combination in which `e_0 ⊗ e_1` has the coefficient `v⁻¹`; the operator `τ` has the
entry `0` there. -/
theorem vermaTau_ne_tau :
    vermaTau (m := 2) [(0, false)] ![1, 2] ![1, 0] ![0, 1] = T (-2) ∧
      tau (m := 2) [(0, false)] ![1, 2] ![1, 0] ![0, 1] = 0 := by
  refine ⟨?_, tau_cons_eq_zero_of_notMem _ _ _ _ _ ?_⟩
  · rw [vermaTau_inverse_generator_pair, crossingMinus, if_pos ⟨le_refl _, rfl⟩,
      coeffMinus_eq_fMinus, fMinus_at_zero]
    norm_num
  · rw [mem_states_iff]
    intro h
    have := h 0
    simp at this

/-- An entry of the action on Verma modules that the quantum trace off the diagonal uses: on
strands of colours `1` and `2` the inverse generator maps `e_0 ⊗ e_1`, a basis vector of
`V(1) ⊗ V(2)`, to a combination in which `e_0 ⊗ e_1`, which vanishes in `V(2) ⊗ V(1)`, has the
coefficient `1 - v⁻²`. -/
theorem vermaTau_inverse_generator_one_two :
    vermaTau (m := 2) [(0, false)] ![1, 2] ![0, 1] ![0, 1] = 1 - T (-4) := by
  rw [vermaTau_inverse_generator_pair, crossingMinus, if_pos ⟨Nat.zero_le _, rfl⟩,
    coeffMinus_eq_fMinus]
  norm_num [-T_mul, fMinus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-- The action of a product of words as a finite sum, over the label tuples whose labels are
at most the sum of the labels of `a`. -/
theorem vermaTau_append_eq_sum {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ) :
    vermaTau (w₁ ++ w₂) n a b =
      ∑ c ∈ Fintype.piFinset fun _ : Fin m => Finset.range (∑ i, a i + 1),
        vermaTau w₂ n a c * vermaTau w₁ (colourAfter w₂ n) c b := by
  induction w₁ generalizing b with
  | nil =>
    rw [List.nil_append]
    by_cases hb : b ∈ Fintype.piFinset fun _ : Fin m => Finset.range (∑ i, a i + 1)
    · rw [Finset.sum_eq_single b]
      · rw [vermaTau_nil_eq, if_pos rfl, mul_one]
      · intro c _ hc
        rw [vermaTau_nil_eq, if_neg hc, mul_zero]
      · intro h
        exact absurd hb h
    · rw [vermaTau_eq_zero_of_sum_ne w₂ n a b
        fun h => hb (mem_piFinset_range_of_sum_eq h.symm)]
      symm
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [vermaTau_nil_eq, if_neg (fun h : c = b => hb (h ▸ hc)), mul_zero]
  | cons g w₁ ih =>
    rw [List.cons_append, vermaTau_cons_eq, colourAfter_append_eq,
      Finset.sum_congr rfl fun c _ => by rw [ih c, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : ∑ i, d i = ∑ i, a i
    · rw [vermaTau_cons_eq_sum g w₁ _ d b _
        (fun c hc => mem_piFinset_range_of_sum_eq (hc.trans hd)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc]
    · rw [vermaTau_eq_zero_of_sum_ne w₂ n a d (Ne.symm hd), zero_mul]
      exact Finset.sum_eq_zero fun c _ => by rw [zero_mul, zero_mul]

/-- **The action of a product of words is the composite of the actions**: the entries of the
action of `w₁ w₂` are the sums, over all label tuples `c`, of an entry of the action of `w₂`
from `a` to `c` times an entry of the action of `w₁` from `c` to `b`, where `w₁` acts on the
Verma modules of the colours that `w₂` leaves. -/
theorem vermaTau_append_eq {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ) :
    vermaTau (w₁ ++ w₂) n a b =
      ∑ᶠ c : Fin m → ℕ, vermaTau w₂ n a c * vermaTau w₁ (colourAfter w₂ n) c b := by
  rw [vermaTau_append_eq_sum]
  symm
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  rw [Function.mem_support] at hc
  refine Finset.mem_coe.2 (mem_piFinset_range_of_sum_eq ?_)
  by_contra hne
  exact hc (by rw [vermaTau_eq_zero_of_sum_ne w₂ n a c (Ne.symm hne), zero_mul])

/-- **Two letters, with the colours carried along.**  On strands of colours `2` and `3` the
word `σ₀²` maps `e_1 ⊗ e_0` to a combination in which `e_1 ⊗ e_0` has the coefficient
`v⁴ - 1 + v⁻²`: the second letter acts by `B₊(3, 2)`, on the exchanged colours. -/
theorem vermaTau_hopf_two_three :
    vermaTau (m := 2) [(0, true), (0, true)] ![2, 3] ![1, 0] ![1, 0] = T 8 - 1 + T (-4) := by
  have hs : ∀ c : Fin 2 → ℕ, ∑ i, c i = ∑ i, (![1, 0] : Fin 2 → ℕ) i →
      c ∈ states ![2, 2] := by
    intro c hc
    rw [mem_states_iff]
    intro i
    have hle : c i ≤ ∑ j, c j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hk' : ∑ i, (![1, 0] : Fin 2 → ℕ) i = 1 := by
      simp [Fin.sum_univ_two]
    have h2 : (![2, 2] : Fin 2 → ℕ) i = 2 := by
      fin_cases i <;> rfl
    rw [h2]
    omega
  rw [vermaTau_cons_eq_sum _ _ _ _ _ _ hs, sum_states_pair]
  simp only [vermaTau_singleton_eq, colourAfter_cons_pair, colourAfter_nil_eq, letterEntry_pair,
    Finset.sum_range_succ, Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_three_one_zero, fPlus_three_two_one,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- **The action of a braid on Verma modules is well defined**: two words that are equal in
the braid group have the same entries, for all colours of the strands and all label tuples. -/
theorem vermaTau_eq_of_braid_eq {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n a b : Fin m → ℕ) : vermaTau w n a b = vermaTau w' n a b :=
  vermaTau_congr h n a b

/-- **The braid relation on Verma modules.**  On three strands of arbitrary colours the words
`σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁` have the same action on `M(n₁) ⊗ M(n₂) ⊗ M(n₃)`: the braiding
operators read for all labels satisfy the Yang–Baxter equation. -/
theorem vermaTau_braid_relation (n₁ n₂ n₃ : ℕ) (a b : Fin 3 → ℕ) :
    vermaTau (m := 3) [(0, true), (1, true), (0, true)] ![n₁, n₂, n₃] a b =
      vermaTau (m := 3) [(1, true), (0, true), (1, true)] ![n₁, n₂, n₃] a b := by
  have h : Braid.BraidGroup.mk 3 (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) :=
    Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  exact vermaTau_eq_of_braid_eq h _ a b

/-- **Free reduction on Verma modules.**  A letter next to the opposite letter on the same two
strands can be removed anywhere in a word without changing the action: `B₋` read for all
labels is the inverse of `B₊` read for all labels. -/
theorem vermaTau_cons_inverse_cons {m : ℕ} (w₁ : List (Fin (m - 1) × Bool)) (i : Fin (m - 1))
    (s : Bool) (w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ) :
    vermaTau (w₁ ++ (i, s) :: (i, !s) :: w₂) n a b = vermaTau (w₁ ++ w₂) n a b :=
  vermaTau_eq_of_braid_eq
    (congrArg (Braid.BraidGroup.mk m) (Quot.sound FreeGroup.Red.Step.not)) n a b

/-- On two strands of colours `n₁` and `n₂` the word `σ₀⁻¹ σ₀` acts on `M(n₁) ⊗ M(n₂)` by the
identity, for all labels. -/
theorem vermaTau_inverse_generator_mul_generator (n₁ n₂ : ℕ) (a b : Fin 2 → ℕ) :
    vermaTau (m := 2) [(0, false), (0, true)] ![n₁, n₂] a b = if a = b then 1 else 0 := by
  rw [← vermaTau_nil_eq]
  exact vermaTau_cons_inverse_cons [] 0 false [] ![n₁, n₂] a b

/-! ### The quantum trace and the target of the operator -/

/-- **The target of `τ(w)`.**  A label tuple `a` labels a basis vector of the target of the
operator of a word exactly when `a i` is below the colour `n (β̄⁻¹ i)` of the strand that ends
in position `i`, for all `i`, where `β̄` is the permutation of the braid of the word. -/
theorem mem_states_colourAfter_iff {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n a : Fin m → ℕ) :
    a ∈ states (colourAfter w n) ↔ ∀ i,
      a i < n ((Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))⁻¹ i) := by
  rw [colourAfter_eq_comp_toPerm, mem_states_iff]
  rfl

/-- **On the diagonal the quantum trace is the trace of `τ(w) K⁻¹`.**  When the colours come
back to their places at the end of the word, every label tuple of the source labels a basis
vector of the target, the action on Verma modules is not used, and the quantum trace is the sum
of the diagonal entries of `τ(w) K⁻¹`. -/
theorem quantumTrace_diagonal {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ)
    (hn : colourAfter w n = n) :
    quantumTraceB w n =
      ∑ a ∈ states n, tau w n a a * T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) :=
  quantumTraceB_eq_sum_tau w n hn

/-! ### The quantum trace off the diagonal -/

/-- **The second case of the definition occurs off the diagonal.**  For one crossing of strands
of colours `1` and `2` the label tuple `(0, 1)` labels the basis vector `e_0 ⊗ e_1` of the
source `V(1) ⊗ V(2)`, and no basis vector of the target `V(2) ⊗ V(1)`. -/
theorem mem_states_and_notMem_states_colourAfter :
    (![0, 1] : Fin 2 → ℕ) ∈ states ![1, 2] ∧
      (![0, 1] : Fin 2 → ℕ) ∉ states (colourAfter (m := 2) [(0, false)] ![1, 2]) := by
  refine ⟨pair_mem_states (by norm_num) (by norm_num), ?_⟩
  rw [colourAfter_cons_pair, colourAfter_nil_eq, mem_states_iff]
  intro h
  have := h 1
  simp at this

/-- **One negative crossing of two strands of colours `1` and `2`.**  The diagonal entry at the
labels `(0, 0)` is `1`, which `K⁻¹` multiplies by `v⁻¹`.  The label tuple `(0, 1)` is not one
of the target; its entry `1 - v⁻²` comes from the action on Verma modules, and `K⁻¹` multiplies
it by `v`.  The quantum trace is `v⁻¹ + v (1 - v⁻²) = v = T²`, the value of the positive
crossing with `v` replaced by `v⁻¹`. -/
theorem quantumTrace_inverse_generator_one_two :
    quantumTraceB (m := 2) [(0, false)] ![1, 2] = T 2 := by
  rw [quantumTrace_singleton_eq, sum_states_pair]
  simp only [letterEntry_pair, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  norm_num [-T_mul, bMinus, fMinus_at_zero, fMinus, braceFactorial, brace,
    QuantumGroup.qBinomial, val_v, val_v_inv, mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-- The colours `(1, 1, 2)` of three strands after the letter `σ₁⁻¹`. -/
theorem colourAfter_one_one_two :
    colourAfter (m := 3) [(1, false)] ![1, 1, 2] = ![1, 2, 1] := by
  funext i
  fin_cases i <;> rfl

/-- **Three strands of colours `(1, 1, 2)`, the word `σ₀⁻¹ σ₁⁻¹`.**  The strands of colour `1`
carry the trivial module, and the quantum trace is `v = T²`, the value of one negative crossing
of strands of colours `1` and `2`.  The label tuple `(0, 0, 1)` is not one of the target, and
its entry `1 - v⁻²` is an entry of the action on Verma modules that passes through a basis
vector vanishing in the finite-dimensional modules. -/
theorem quantumTrace_one_one_two :
    quantumTraceB (m := 3) [(0, false), (1, false)] ![1, 1, 2] = T 2 := by
  rw [quantumTraceB_eq_sum_vermaTau, sum_states_triple]
  have h : ∀ k ∈ range 2,
      vermaTau (m := 3) [(0, false), (1, false)] ![1, 1, 2] ![0, 0, k] ![0, 0, k] =
        ∑ p ∈ range 2, ∑ q ∈ range 2, ∑ r ∈ range 2,
          letterEntry (m := 3) (1, false) ![1, 1, 2] ![0, 0, k] ![p, q, r] *
            letterEntry (m := 3) (0, false) ![1, 2, 1] ![p, q, r] ![0, 0, k] := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hs : ∀ c : Fin 3 → ℕ, ∑ i, c i = ∑ i, (![0, 0, k] : Fin 3 → ℕ) i →
        c ∈ states ![2, 2, 2] := by
      intro c hc
      rw [mem_states_iff]
      intro i
      have hle : c i ≤ ∑ j, c j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hk' : ∑ i, (![0, 0, k] : Fin 3 → ℕ) i = k := by
        simp [Fin.sum_univ_three]
      have h2 : (![2, 2, 2] : Fin 3 → ℕ) i = 2 := by
        fin_cases i <;> rfl
      rw [h2]
      omega
    rw [vermaTau_cons_eq_sum _ _ _ _ _ _ hs, sum_states_triple]
    simp only [vermaTau_singleton_eq, colourAfter_one_one_two]
  rw [Finset.sum_range_one, Finset.sum_range_one,
    Finset.sum_congr rfl fun k hk => by rw [h k hk]]
  simp only [letterEntry_triple_left, letterEntry_triple_right, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.sum_univ_three, zero_add]
  norm_num [-T_mul, bMinus, fMinus_at_zero, fMinus, braceFactorial, brace,
    QuantumGroup.qBinomial, val_v, val_v_inv, mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-- **The entries of `τ(w) K⁻¹` alone do not give the quantum trace off the diagonal.**  For
the word `σ₀⁻¹ σ₁⁻¹` on strands of colours `(1, 1, 2)` the sum of
the diagonal entries of `τ(w) K⁻¹`, taken with the formulas of the last letter where the label
tuple is not one of the target, is `v⁻¹`: it misses the entry at `(0, 0, 1)`, which passes
through a basis vector that vanishes in the finite-dimensional modules. -/
theorem sum_tau_one_one_two :
    ∑ a ∈ states ![1, 1, 2], tau (m := 3) [(0, false), (1, false)] ![1, 1, 2] a a *
      T (-(2 * ∑ i, (((![1, 1, 2] : Fin 3 → ℕ) i : ℤ) - 1 - 2 * (a i : ℤ)))) = T (-2) := by
  rw [sum_states_triple]
  have h : ∀ k ∈ range 2,
      tau (m := 3) [(0, false), (1, false)] ![1, 1, 2] ![0, 0, k] ![0, 0, k] =
        ∑ p ∈ range 1, ∑ q ∈ range 2, ∑ r ∈ range 1,
          letterEntry (m := 3) (1, false) ![1, 1, 2] ![0, 0, k] ![p, q, r] *
            letterEntry (m := 3) (0, false) ![1, 2, 1] ![p, q, r] ![0, 0, k] := by
    intro k hk
    rw [tau_pair_eq _ _ _ _ _ (triple_mem_states (by norm_num) (by norm_num)
      (Finset.mem_range.1 hk)), colourAfter_one_one_two, sum_states_triple]
  rw [Finset.sum_range_one, Finset.sum_range_one,
    Finset.sum_congr rfl fun k hk => by rw [h k hk]]
  simp only [letterEntry_triple_left, letterEntry_triple_right, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.sum_univ_three, zero_add]
  norm_num [-T_mul, bMinus, fMinus_at_zero, fMinus, braceFactorial, brace,
    QuantumGroup.qBinomial, val_v, val_v_inv, mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-- The monomials `T²` and `T⁻²` are different. -/
theorem T_two_ne_T_neg_two : (T 2 : LaurentPolynomial ℤ) ≠ T (-2) := by
  intro h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h
  simp only [eval₂_T] at h2
  norm_num at h2

/-- **Off the diagonal the quantum trace is not the sum of the entries of `τ(w) K⁻¹`**: on the
word `σ₀⁻¹ σ₁⁻¹` with colours `(1, 1, 2)` the two differ, since the action on Verma modules
passes through basis vectors that vanish in the finite-dimensional modules. -/
theorem quantumTrace_ne_sum_tau :
    quantumTraceB (m := 3) [(0, false), (1, false)] ![1, 1, 2] ≠
      ∑ a ∈ states ![1, 1, 2], tau (m := 3) [(0, false), (1, false)] ![1, 1, 2] a a *
        T (-(2 * ∑ i, (((![1, 1, 2] : Fin 3 → ℕ) i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
  rw [quantumTrace_one_one_two, sum_tau_one_one_two]
  exact T_two_ne_T_neg_two

/-- **The quantum trace as a sum over the Verma modules.**  The two cases of the definition
agree with one formula: the quantum trace is the sum, over the label tuples `a` below the
colours, of the diagonal entries of the action of the braid on Verma modules times the entries
of `K⁻¹`. -/
theorem quantumTrace_eq_sum_verma {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    quantumTraceB w n = ∑ a ∈ states n,
      vermaTau w n a a * T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) :=
  quantumTraceB_eq_sum_vermaTau w n

/-- **The quantum trace of a braid is well defined, for all colours of the strands**: two words
that are equal in the braid group have the same quantum trace, whether or not the colours come
back to their places. -/
theorem quantumTrace_eq_of_braid_eq_verma {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n : Fin m → ℕ) : quantumTraceB w n = quantumTraceB w' n :=
  quantumTraceB_congr h n

/-- On no strand there is one label tuple, the empty one, and the quantum trace is `1`. -/
theorem quantumTrace_no_strand (n : Fin 0 → ℕ) :
    quantumTraceB (m := 0) [] n = 1 := by
  rw [quantumTrace_nil_eq]
  rfl

end ColoredJones
