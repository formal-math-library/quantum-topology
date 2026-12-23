import Canon.ColoredJones.Braid
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.JonesSkein
import Canon.Lemmas.ColoredJones.MurakamiRMatrix
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.ColoredJones.WeightTrace
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Canon.Lemmas.MelvinMorton.Unnormalized
import Canon.Lemmas.MelvinMorton.IntegralExpansion
import Canon.ColoredJones.StateSum.Sanity
import Mathlib.Tactic

/-!
# Tests for the coloured Jones polynomial of a braid word

* The building blocks: values of `{n}`, `{n}_k`, `f₊`, `f₋`, and the sixteen entries of the
  braiding operator and of its inverse for `N = 2`; the two operators are inverse to each other
  for every `N`.
* The operator of a word: the empty word, concatenation, one letter on two strands with its
  sixteen entries for `N = 2`, the braid relation, the inverse of a generator, and the fact that
  it depends only on the braid of the word; the order in which the letters act, far
  commutativity, the square of the braiding, which is not the identity, the skein relation of
  the braiding for `N = 2`, the operator `ColoredJones.tau` for strands of arbitrary
  colours, of which it is the case of equal colours, and the matrix that the source prints for
  the inverse of the braiding, which is not inverse to it; all the entries of the braiding
  operator for `N = 3`, which is not a symmetric matrix; the operators `E`, `F`, `K` of quantum
  `sl₂` on the space with basis `e₀, …, e_{N-1}` and their action on the tensor square, with
  which the operators of braids commute for every `N`.
* The polynomial: the unknot, the trivial representation `N = 1`, kinks on two and on three
  strands, the Hopf link, the two trefoils and the figure-eight knot for `N = 2`, the
  right-handed trefoil for `N = 3` and as a single sum for every `N`, and the quantum trace of
  the whole closed braid, which is `[N]` times the polynomial of the braid with one strand cut
  open, for every colour and every word.
* Knots: the polynomials lie in `ℤ[q, q⁻¹]`, which fails for the Hopf link, and the coefficients
  of the expansion at `T = e^{-h/4}` of the unnormalised polynomials are polynomials in the
  colour.
* The framed polynomial: the unknot, the trefoil for `N = 2` with the value of the book, the
  kinks of either sign, which change it, conjugation, which does not, the braid of the word, on
  which alone it depends, so that a generator cancels against its inverse and the braid
  relation holds, and the quantum trace `ColoredJones.quantumTraceB` for strands of arbitrary
  colours, of which it is the case of equal colours; the three polynomials side by side on the
  unknot with and without a kink; the trace with `K` in place of `K⁻¹`, which is the same.
* Markov's moves for every colour: conjugation, stabilisation of either sign, and Markov
  equivalent braids; the values with no strand, where the unnormalised polynomial is `1`, the
  polynomial of the empty link; the unlinks with at most two components for `N = 2`; the skein
  relation of the Jones polynomial for `N = 2` and all words.
* The R-matrix of Murakami's introduction to the volume conjecture, formula (2.2): for every `N`
  it is the inverse braiding operator in another basis, and for `N = 2` the matrix displayed
  there.
-/

namespace ColoredJones

open LaurentPolynomial

open scoped Manifold

/-- A sum over the four labellings of two strands by two labels. -/
theorem sum_fin_two_arrow {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

/-- `{0} = 0`, `{1} = v - v⁻¹` and `{-1} = -{1}`. -/
theorem brace_values : brace 0 = 0 ∧ brace 1 = T 2 - T (-2) ∧ brace (-1) = T (-2) - T 2 := by
  simp [brace]

/-- `{n}_0 = 1`, `{2}_2 = {2} {1}` and `{1}_2 = 0`. -/
theorem braceFactorial_values :
    braceFactorial 5 0 = 1 ∧ braceFactorial 2 2 = (T 4 - T (-4)) * (T 2 - T (-2)) ∧
      braceFactorial 1 2 = 0 := by
  simp [braceFactorial, brace, Finset.prod_range_succ]

/-- For `k = 0` the building block `f₊` is the power `v^{-(n₁ - 1 - 2a)(n₂ - 1 - 2b)/2}`. -/
theorem fPlus_zero (n₁ n₂ a b : ℕ) :
    fPlus n₁ n₂ a b 0 = T (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b))) := by
  simp [fPlus, braceFactorial]

/-- For `k = 0` the building block `f₋` is the power `v^{(n₁ - 1 - 2a)(n₂ - 1 - 2b)/2}`. -/
theorem fMinus_zero (n₁ n₂ a b : ℕ) :
    fMinus n₁ n₂ a b 0 = T (((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b)) := by
  simp [fMinus, braceFactorial]

/-- Values of the building blocks with `k = 1` for the two-dimensional representation, and one
with `k = 2` for the three-dimensional one. -/
theorem fPlus_fMinus_values :
    fPlus 2 2 1 0 1 = T (-1) - T 3 ∧ fMinus 2 2 0 1 1 = T 1 - T (-3) ∧
      fPlus 3 3 2 0 2 = (T 4 - T (-4)) * (T 2 - T (-2)) * T 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
    simp only [sub_mul, ← T_add]
    norm_num
  · simp [fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
    simp only [sub_mul, ← T_add]
    norm_num
  · simp [fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self, Finset.prod_range_succ]

/-- The coefficients of the braiding operators vanish unless the two labels of the image add up
to the sum of the two labels of the source. -/
theorem bPlus_bMinus_eq_zero (n₁ n₂ a b c d : ℕ) (h : c + d ≠ a + b) :
    bPlus n₁ n₂ a b c d = 0 ∧ bMinus n₁ n₂ a b c d = 0 := by
  simp [bPlus, bMinus, h]

/-- The operator of the empty word is the identity. -/
theorem braidMatrix_nil (N m : ℕ) : braidMatrix N m [] = 1 := by
  simp [braidMatrix, YangBaxter.wordMatrix]

/-- The operator of a concatenation of words is the product of the operators. -/
theorem braidMatrix_append (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    braidMatrix N m (w ++ w') = braidMatrix N m w * braidMatrix N m w' := by
  simp [braidMatrix, YangBaxter.wordMatrix, List.prod_append]

/-- On two strands the operators of the generator and of its inverse are `B₊` and `B₋`. -/
theorem braidMatrix_singleton_two (N : ℕ) (a b : Fin 2 → Fin N) :
    braidMatrix N 2 [(0, true)] b a = rPlus N (b 0, b 1) (a 0, a 1) ∧
      braidMatrix N 2 [(0, false)] b a = rMinus N (b 0, b 1) (a 0, a 1) := by
  constructor <;>
    simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix]

/-- The unknot, as the closure of the braid with one strand, has the polynomial `1`. -/
theorem normalized_unknot (N : ℕ) (hN : 1 ≤ N) : normalized N 1 [] = 1 := by
  rw [normalized_eq_brokenTrace N one_ne_zero, brokenTrace, braidMatrix_nil,
    Finset.sum_eq_single (fun _ => (⟨0, hN⟩ : Fin N))]
  · simp [wordExponent]
  · intro a _ ha
    rw [if_neg]
    intro h
    apply ha
    funext j
    exact Fin.ext (h j (by omega))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For the trivial representation, `N = 1`, every braid word has the polynomial `1`. -/
theorem normalized_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) : normalized 1 m w = 1 :=
  normalized_colour_one m w

/-- A positive kink does not change the polynomial of the unknot: the closure of the generator
on two strands has the polynomial `1`, for every `N`. -/
theorem normalized_pos_kink (N : ℕ) (hN : 1 ≤ N) : normalized N 2 [(0, true)] = 1 := by
  rw [normalized_eq_brokenTrace N two_ne_zero, brokenTrace,
    Finset.sum_eq_single (fun _ => (⟨0, hN⟩ : Fin N))]
  · rw [if_pos (fun _ _ => rfl), (braidMatrix_singleton_two N _ _).1]
    simp only [rPlus, bPlus, wordExponent]
    simp only [le_refl, and_self, if_true, Nat.sub_self, fPlus_zero, ← T_add]
    rw [← T_zero]
    congr 1
    simp
    ring
  · intro a _ ha
    by_cases h : ∀ j : Fin 2, j.val = 0 → (a j).val = 0
    · rw [if_pos h, (braidMatrix_singleton_two N a a).1, rPlus, bPlus, if_neg, zero_mul]
      intro hc
      apply ha
      have h0 : (a 0).val = 0 := h 0 rfl
      have h1 : (a 1).val = 0 := by
        have := hc.1
        dsimp only at this
        omega
      funext j
      fin_cases j
      · exact Fin.ext h0
      · exact Fin.ext h1
    · rw [if_neg h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The closure of the empty word on two strands is the unlink of two components; with one
component cut open its polynomial for `N = 2` is `[2] = v + v⁻¹`. -/
theorem normalized_unlink_two : normalized 2 2 [] = T 2 + T (-2) := by
  rw [normalized_eq_brokenTrace 2 two_ne_zero, brokenTrace, braidMatrix_nil]
  simp [wordExponent, sum_fin_two_arrow, add_comm]

/-- The right-handed trefoil for the three-dimensional representation, `N = 3`: the polynomial
is `q² + q⁵ - q⁷ + q⁸ - q⁹ - q¹⁰ + q¹¹`, with `q = T⁴`. -/
theorem normalized_trefoil_three :
    normalized 3 2 [(0, true), (0, true), (0, true)] =
      T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44 :=
  normalized_three_trefoil

/-- The diagonal entries of the cube of the braiding operator at the pairs `(0, k)`: the only
intermediate states are `(k, 0)` and `(k, 0)`. -/
theorem rPlus_cube_apply_zero (N : ℕ) (x y : Fin N) (hx : x.val = 0) :
    (rPlus N * (rPlus N * rPlus N)) (x, y) (x, y) =
      fPlus N N y 0 0 * (fPlus N N y 0 y * fPlus N N 0 y 0) := by
  have h0 : ∀ p : Fin N × Fin N, p ≠ (y, x) → rPlus N (x, y) p = 0 := by
    rintro ⟨a, b⟩ hp
    simp only [rPlus, bPlus]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hp
    have hb : b.val = 0 := by omega
    ext <;> simp only <;> omega
  have h1 : ∀ p : Fin N × Fin N, p ≠ (y, x) → rPlus N p (x, y) = 0 := by
    rintro ⟨c, d⟩ hp
    simp only [rPlus, bPlus]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hp
    ext <;> simp only <;> omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, x) (fun p _ hp => by rw [h0 p hp, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h),
    Matrix.mul_apply, Finset.sum_eq_single (y, x) (fun p _ hp => by rw [h1 p hp, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [rPlus, bPlus, hx]

/-- The right-handed trefoil for every colour `N`, the closure of the word `σ₀³` as in the
example of Garoufalidis–Lê, Figure 1: with the label `0` on the open strand a state is given by
the label `k` of the closed strand, and the polynomial is the single sum
`∑_{k < N} (-1)^k v^{(N - 1)(2 + 3k) - k(k - 5)/2} {N - 1}{N - 2}⋯{N - k}`, where
`{n} = vⁿ - v⁻ⁿ` and `v = T²`. -/
theorem normalized_trefoil_eq_sum (N : ℕ) :
    normalized N 2 [(0, true), (0, true), (0, true)] =
      ∑ k ∈ Finset.range N, (-1) ^ k *
        T (2 * ((N : ℤ) - 1) * (2 + 3 * k) - k * ((k : ℤ) - 5)) *
          ∏ i ∈ Finset.range k,
            (T (2 * ((N : ℤ) - 1 - i)) - T (-(2 * ((N : ℤ) - 1 - i)))) := by
  have hB : ∀ a : Fin 2 → Fin N, braidMatrix N 2 [(0, true), (0, true), (0, true)] a a =
      (rPlus N * (rPlus N * rPlus N)) (a 0, a 1) (a 0, a 1) := by
    intro a
    rw [braidMatrix, YangBaxter.wordMatrix_two]
    simp [Matrix.submatrix_apply]
  have he : wordExponent ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 3 :=
    rfl
  rw [normalized_eq_brokenTrace N two_ne_zero, brokenTrace, he]
  simp only [hB]
  rw [← (piFinTwoEquiv fun _ => Fin N).symm.sum_comp]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, Fintype.sum_prod_type,
    Fin.forall_fin_two, Fin.val_zero, Fin.val_one, Fin.sum_univ_two]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  simp only [true_imp_iff, one_ne_zero, false_imp_iff, and_true]
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)
    (fun x _ hx => by
      rw [Finset.sum_eq_zero]
      intro y _
      rw [if_neg]
      intro h
      exact hx (Fin.ext h))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [if_true]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (-1) ^ k *
        T (2 * ((N : ℤ) - 1) * (2 + 3 * k) - k * ((k : ℤ) - 5)) *
          ∏ i ∈ Finset.range k,
            (T (2 * ((N : ℤ) - 1 - i)) - T (-(2 * ((N : ℤ) - 1 - i))))) N]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rPlus_cube_apply_zero N _ y rfl, fPlus_zero, fPlus_zero]
  simp only [fPlus, braceFactorial, brace, zero_add, QuantumGroup.qBinomial_self, mul_one]
  have hP : ∏ i ∈ Finset.range (y : ℕ), (T (2 * ((N : ℤ) - 1 + (y : ℕ) - (y : ℕ) - i)) -
        T (-(2 * ((N : ℤ) - 1 + (y : ℕ) - (y : ℕ) - i))) : LaurentPolynomial ℤ) =
      ∏ i ∈ Finset.range (y : ℕ), (T (2 * ((N : ℤ) - 1 - i)) - T (-(2 * ((N : ℤ) - 1 - i)))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (N : ℤ) - 1 + (y : ℕ) - (y : ℕ) - i = (N : ℤ) - 1 - i by ring]
  rw [hP]
  have hT : ∀ (a b c d e : ℤ) (s P : LaurentPolynomial ℤ),
      T a * (T b * (s * T c * P * T d) * T e) = s * T (a + b + c + d + e) * P := by
    intro a b c d e s P
    simp only [T_add]
    ring
  rw [hT]
  congr 3
  push_cast
  ring

/-- Integrality: for a braid word whose closure is a knot the polynomial of every colour
`N ≥ 1` lies in `ℤ[q, q⁻¹]`, `q = T⁴`, that is, it is the image of a Laurent polynomial under
`q ↦ T⁴`. -/
theorem normalized_integral_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (N : ℕ) (hN : 1 ≤ N) :
    ∃ J : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) J = normalized N m w := by
  obtain ⟨hm, -, hJ⟩ := normalized_eq_of_isClosure N hN w K h
  refine ⟨MelvinMorton.normalisedStateSum (Burau.tUnit ^ N) Burau.tUnit
    (w.reverse.map toCrossing) (⟨0, hm⟩ : Fin m) (N - 1), ?_⟩
  have h4 : Units.map ((AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ)) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) : LaurentPolynomial ℤ →* LaurentPolynomial ℤ)
      Burau.tUnit = v ^ 2 := by
    apply Units.ext
    rw [val_Q]
    exact MelvinMorton.mapDomain_four_mul_T 1
  rw [hJ, MelvinMorton.mapDomain_four_mul_eq_mapDomainRingHom,
    MelvinMorton.map_normalisedStateSum, map_pow, h4]

/-- The unnormalised polynomial of the unknot is the quantum integer `[N]`: `v + v⁻¹` for
`N = 2` and `v² + 1 + v⁻²` for `N = 3`. -/
theorem unnormalized_unknot :
    unnormalized 2 1 [] = T 2 + T (-2) ∧ unnormalized 3 1 [] = T 4 + 1 + T (-4) := by
  rw [unnormalized_of_ne_zero 2 one_ne_zero, unnormalized_of_ne_zero 3 one_ne_zero,
    normalized_unknot 2 (by norm_num), normalized_unknot 3 (by norm_num),
    QuantumGroup.qInt_natCast, QuantumGroup.qInt_natCast]
  simp [Finset.sum_range_succ, val_v_zpow]

/-- For a braid word whose closure is a knot, the coefficient of `hⁿ` in the expansion of the
unnormalised polynomials at the book's `q = e^h`, that is at `T = e^{-h/4}`, is a polynomial in
the colour `k` of degree at most `n + 1` and without constant term. -/
theorem coeff_expExpansion_unnormalized_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ b : ℕ → ℕ → ℚ, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      PowerSeries.coeff n (LaurentPolynomial.expExpansion (-1 / 4) (unnormalized k m w)) =
        k * ∑ j ∈ Finset.range (n + 1), b n j * (k : ℚ) ^ j := by
  have : NeZero m := ⟨(isCycleOn_of_isClosure w K h).1.ne'⟩
  obtain ⟨b, hb, -⟩ := MelvinMorton.exists_coeff_unnormalized_of_isClosure w K h
  refine ⟨b, fun k hk n => ?_⟩
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hb k hk n, mul_div_cancel₀ _ hk0]

/-- A sum over the eight labellings of three strands by two labels. -/
theorem sum_fin_three_arrow {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Fin 2) → α) :
    ∑ x, f x = f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      (f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1]) := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin 2).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sum_fin_two_arrow]
  rfl

/-- The operator of a braid word depends only on the braid of the word: two words that give the
same element of the braid group have the same operator. -/
theorem braidMatrix_eq_of_braid_eq (N m : ℕ) (w w' : List (Fin (m - 1) × Bool))
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    braidMatrix N m w = braidMatrix N m w' :=
  braidMatrix_congr N m h

/-- The braid relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` holds for the operators on three strands, for
every `N`. -/
theorem braidMatrix_braid_relation (N : ℕ) :
    braidMatrix N 3 [(0, true), (1, true), (0, true)] =
      braidMatrix N 3 [(1, true), (0, true), (1, true)] := by
  apply braidMatrix_congr
  have h := Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) (by simp)
  rw [← Braid.BraidGroup.mk_of, ← Braid.BraidGroup.mk_of, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul] at h
  exact h

/-- For every `N` the operator `B₋(N, N)` is the inverse of the braiding operator `B₊(N, N)`. -/
theorem rPlus_mul_rMinus (N : ℕ) : rPlus N * rMinus N = 1 ∧ rMinus N * rPlus N = 1 := by
  have h : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, false)]) =
      Braid.BraidGroup.mk 2 (FreeGroup.mk []) := by
    have e : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, false)] : FreeGroup (Fin (2 - 1))) =
        FreeGroup.of 0 * (FreeGroup.of 0)⁻¹ := rfl
    rw [e, mul_inv_cancel]
    rfl
  have h1 := braidMatrix_congr N 2 h
  rw [braidMatrix_nil, braidMatrix, YangBaxter.wordMatrix_two] at h1
  have h2 : rPlus N * rMinus N = 1 := by
    have h3 := congrArg (fun M => M.submatrix (piFinTwoEquiv fun _ => Fin N).symm
      (piFinTwoEquiv fun _ => Fin N).symm) h1
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
      Matrix.submatrix_one_equiv] at h3
    simpa using h3
  exact ⟨h2, mul_eq_one_comm.mp h2⟩

/-- The operator of the inverse of a generator is the inverse of the operator of the generator,
for every `N`, on every number of strands and at every position: `B₋` is the inverse of `B₊`. -/
theorem braidMatrix_cancel (N m : ℕ) (i : Fin (m - 1)) :
    braidMatrix N m [(i, true), (i, false)] = 1 ∧
      braidMatrix N m [(i, false), (i, true)] = 1 := by
  constructor
  · rw [← braidMatrix_nil N m]
    apply braidMatrix_congr
    have e : (FreeGroup.mk [(i, true), (i, false)] : FreeGroup (Fin (m - 1))) =
        FreeGroup.of i * (FreeGroup.of i)⁻¹ := rfl
    rw [e, mul_inv_cancel]
    rfl
  · rw [← braidMatrix_nil N m]
    apply braidMatrix_congr
    have e : (FreeGroup.mk [(i, false), (i, true)] : FreeGroup (Fin (m - 1))) =
        (FreeGroup.of i)⁻¹ * FreeGroup.of i := rfl
    rw [e, inv_mul_cancel]
    rfl

/-- On three strands a letter at the strands `0`, `1` acts on the first two labels and a letter
at the strands `1`, `2` on the last two. -/
theorem braidMatrix_singleton_three (N : ℕ) (s : Bool) (b a : Fin 3 → Fin N) :
    braidMatrix N 3 [(0, s)] b a =
        (if b 2 = a 2 then (bif s then rPlus N else rMinus N) (b 0, b 1) (a 0, a 1) else 0) ∧
      braidMatrix N 3 [(1, s)] b a =
        (if b 0 = a 0 then (bif s then rPlus N else rMinus N) (b 1, b 2) (a 1, a 2) else 0) := by
  constructor <;>
    simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, Fin.forall_fin_succ]

/-- The unnormalised polynomial of the unknot, the closure of the braid with one strand, is the
quantum integer `[N]` for every colour `N`: the quantum trace of the identity is the trace of
`K⁻¹`. -/
theorem unnormalized_unknot_eq_qInt (N : ℕ) : unnormalized N 1 [] = QuantumGroup.qInt v N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (unnormalized_zero 0 []).trans (by simp [QuantumGroup.qInt])
  · rw [unnormalized_of_ne_zero N one_ne_zero, normalized_unknot N hN, mul_one]

/-- **The polynomial of a closed braid is `[N]` times the polynomial of the braid with a strand
cut open**, for every colour and every word on at least one strand: the division that defines
the normalised polynomial is exact. -/
theorem unnormalized_eq_qInt_mul_normalized (N : ℕ) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    unnormalized N m w = QuantumGroup.qInt v N * normalized N m w :=
  unnormalized_of_ne_zero N hm w

/-- For a colour `N ≥ 1` and a word on at least one strand there is exactly one Laurent
polynomial whose product with `[N]` is the unnormalised polynomial: the normalised polynomial
is this quotient, and no choice is made. -/
theorem existsUnique_qInt_mul_eq_unnormalized_of_pos (N : ℕ) (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m)
    (w : List (Fin (m - 1) × Bool)) :
    ∃! P : LaurentPolynomial ℤ, QuantumGroup.qInt v N * P = unnormalized N m w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  exact existsUnique_qInt_mul_eq_unnormalized n m w

/-- **The broken quantum trace.**  On at least one strand the normalised polynomial is the
state sum of the braid with its first strand cut open: the first strand carries the basis
vector `e₀` at both ends, the other strands are closed up, and one sums the diagonal entries
`τ(w)^a_a` over the labellings `a` with `a₀ = 0`, each with the entry
`v^{-((N - 1)(m - 1) - 2 (a₁ + ⋯ + a_{m-1}))}` of `K⁻¹` on the closed strands only, and
multiplies by the factor of the framing. -/
theorem normalized_eq_sum_open (N : ℕ) {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    normalized N m w =
      T (((N : ℤ) ^ 2 - 1) * wordExponent w) *
        ∑ a : Fin m → Fin N,
          if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
            braidMatrix N m w a a *
              T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
          else 0 :=
  normalized_eq_brokenTrace N hm w

/-- A negative kink does not change the polynomial of the unknot, for every colour. -/
theorem normalized_neg_kink (N : ℕ) (hN : 1 ≤ N) : normalized N 2 [(0, false)] = 1 :=
  (normalized_stabWord N 0 [] false).trans (normalized_unknot N hN)

/-- Conjugation: the words `w w'` and `w' w` have the same polynomials, for every colour. -/
theorem normalized_append_comm_test (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    normalized N m (w ++ w') = normalized N m (w' ++ w) ∧
      unnormalized N m (w ++ w') = unnormalized N m (w' ++ w) :=
  ⟨normalized_append_comm N m w w', unnormalized_append_comm N m w w'⟩

/-- Stabilisation: a new strand with one crossing of either sign does not change the
polynomial, for every colour; here on the words `σ₀ σ₁^{±1}` and `σ₀`. -/
theorem normalized_stab_test (N : ℕ) (s : Bool) :
    normalized N 3 [(0, true), (1, s)] = normalized N 2 [(0, true)] :=
  normalized_stabWord N 1 [(0, true)] s

/-- The polynomials are Markov functions: braid words whose braids are Markov equivalent, on
any numbers of strands, have the same polynomials, for every colour. -/
theorem normalized_eq_of_markovEquiv_test (N : ℕ) {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    normalized N m w = normalized N m' w' ∧ unnormalized N m w = unnormalized N m' w' :=
  ⟨normalized_eq_of_markovEquiv N w w' h, unnormalized_eq_of_markovEquiv N w w' h⟩

/-- With no strand there is no strand to cut open.  The unnormalised polynomial of the empty
braid, whose closure is the empty link, is `1`; it is a multiple of `[N]` for `N = 1` only, so
the normalised polynomial is `1` for the colour `1` and takes the value `0`, stated with the
definition, for every other colour. -/
theorem normalized_zero_strands (N : ℕ) :
    normalized N 0 [] = (if N = 1 then 1 else 0) ∧ unnormalized N 0 [] = 1 :=
  ⟨normalized_no_strand N [], unnormalized_zero_strands N []⟩

/-- On no strand and for `N = 2` there is nothing to choose from: no Laurent polynomial times
`[2] = v + v⁻¹` is the polynomial `1` of the empty link. -/
theorem not_exists_qInt_two_mul_eq_unnormalized :
    ¬ ∃ P : LaurentPolynomial ℤ, QuantumGroup.qInt v ((2 : ℕ) : ℤ) * P = unnormalized 2 0 [] := by
  rw [unnormalized_zero_strands]
  exact not_exists_qInt_mul_eq_one (by norm_num)

/-- The colour `0` belongs to no representation.  With at least one strand there is then no
labelling of the strands, the quantum trace is an empty sum, every Laurent polynomial is a
quotient of `0` by `[0] = 0`, and both polynomials are `0`. -/
theorem normalized_zero_colour (m : ℕ) (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    normalized 0 m w = 0 ∧ unnormalized 0 m w = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact ⟨normalized_zero_succ m w, unnormalized_zero m w⟩

/-- The unlink with `m` components, the closure of the empty word on `m` strands, has the
unnormalised polynomial `[2]^m = (v + v⁻¹)^m` for `N = 2`, here for `m ≤ 2`: the polynomial of a
split union is the product of the polynomials of its parts, and for the empty link this holds
with the value `1` only. -/
theorem unnormalized_unlink (m : ℕ) (hm : m ≤ 2) :
    unnormalized 2 m [] = (T 2 + T (-2)) ^ m := by
  interval_cases m
  · rw [unnormalized_zero_strands, pow_zero]
  · rw [unnormalized_of_ne_zero 2 one_ne_zero, pow_one, normalized_unknot 2 (by norm_num),
      mul_one, Nat.cast_ofNat, QuantumGroup.qInt_two]
    rfl
  · rw [unnormalized_of_ne_zero 2 two_ne_zero, normalized_unlink_two, Nat.cast_ofNat,
      QuantumGroup.qInt_two, sq]
    rfl

/-- The framed polynomial of the unknot without crossing, the closure of the braid with one
strand, is the quantum integer `[N]` for every colour `N`: the quantum trace of the identity is
the trace of `K⁻¹`. -/
theorem framed_unknot (N : ℕ) : framed N 1 [] = QuantumGroup.qInt v N := by
  rw [framed_eq_T_mul_unnormalized, unnormalized_unknot_eq_qInt]
  simp [wordExponent]

/-- The framed polynomial depends on the framing: a positive kink multiplies the polynomial
`[N]` of the unknot by `v^{-(N² - 1)/2}` and a negative kink by `v^{(N² - 1)/2}`, for every
colour `N ≥ 1`. -/
theorem framed_kink (N : ℕ) (hN : 1 ≤ N) :
    framed N 2 [(0, true)] = T (-((N : ℤ) ^ 2 - 1)) * QuantumGroup.qInt v N ∧
      framed N 2 [(0, false)] = T ((N : ℤ) ^ 2 - 1) * QuantumGroup.qInt v N := by
  constructor
  · rw [framed_eq_T_mul_unnormalized, unnormalized_of_ne_zero N two_ne_zero,
      normalized_pos_kink N hN, mul_one]
    simp [wordExponent]
  · rw [framed_eq_T_mul_unnormalized, unnormalized_of_ne_zero N two_ne_zero,
      normalized_neg_kink N hN, mul_one]
    simp [wordExponent]

/-- The framed polynomial is not an invariant of the link: for `N = 2` the unknot with a
positive kink has `T⁻³ (T² + T⁻²)` and the unknot without crossing has `T² + T⁻²`. -/
theorem framed_kink_ne : framed 2 2 [(0, true)] ≠ framed 2 1 [] := by
  rw [(framed_kink 2 (by norm_num)).1, framed_unknot, Nat.cast_ofNat, QuantumGroup.qInt_two]
  intro h
  have hv : ((v : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 2 := rfl
  have hv' : ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-2) := rfl
  rw [hv, hv'] at h
  have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h
  simp only [map_add, map_mul, eval₂_T] at h3
  norm_num [zpow_neg] at h3

/-- Conjugation does not change the framed polynomial: the words `w w'` and `w' w`, whose
closures are the same framed link, have the same one, for every colour. -/
theorem framed_append_comm (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    framed N m (w ++ w') = framed N m (w' ++ w) := by
  have he : wordExponent (w ++ w') = wordExponent (w' ++ w) := by
    simp [wordExponent, add_comm]
  rw [framed_eq_T_mul_unnormalized, framed_eq_T_mul_unnormalized,
    unnormalized_append_comm N m w w', he]

/-- Two words of the same braid have the same framed polynomial, for every colour: the operator
of a braid is well defined (`ColoredJones.braidMatrix_eq_of_braid_eq`). -/
theorem framed_eq_of_braid_eq (N m : ℕ) (w w' : List (Fin (m - 1) × Bool))
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    framed N m w = framed N m w' := by
  unfold framed
  rw [braidMatrix_congr N m h]

/-- A generator next to its inverse, in either order and anywhere in a word, does not change
the framed polynomial, for every colour: the operator `B₋` of a negative crossing is the inverse
of the operator `B₊` of a positive crossing (`ColoredJones.rPlus_mul_rMinus`). -/
theorem framed_cancel (N m : ℕ) (u w : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) (s : Bool) :
    framed N m (u ++ (i, s) :: (i, !s) :: w) = framed N m (u ++ w) := by
  refine framed_eq_of_braid_eq N m _ _ ?_
  congr 1
  exact Quot.sound FreeGroup.Red.Step.not

/-- The two sides of the braid relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` on three strands, anywhere in a
word, have the same framed polynomial, for every colour: the operator `B₊` satisfies the
Yang–Baxter equation (`ColoredJones.braidMatrix_braid_relation`). -/
theorem framed_braid_relation (N : ℕ) (u w : List (Fin (3 - 1) × Bool)) :
    framed N 3 (u ++ (0, true) :: (1, true) :: (0, true) :: w) =
      framed N 3 (u ++ (1, true) :: (0, true) :: (1, true) :: w) := by
  refine framed_eq_of_braid_eq N 3 _ _ ?_
  have h1 : ∀ a b c : Fin (3 - 1),
      (FreeGroup.mk (u ++ (a, true) :: (b, true) :: (c, true) :: w) : FreeGroup (Fin (3 - 1))) =
        FreeGroup.mk u * (FreeGroup.of a * FreeGroup.of b * FreeGroup.of c) * FreeGroup.mk w := by
    intro a b c
    simp [FreeGroup.of]
  simp only [h1, map_mul, Braid.BraidGroup.mk_of]
  rw [Braid.BraidGroup.σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl]

/-- The values stated with the definition: the empty braid on no strand has the framed
polynomial `1`, for every colour, and for the colour `0` a word on at least one strand has the
framed polynomial `0`, an empty sum. -/
theorem framed_zero_strands_zero_colour (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    framed N 0 [] = 1 ∧ framed 0 (m + 1) w = 0 := by
  constructor
  · rw [framed_eq_T_mul_unnormalized, unnormalized_zero_strands]
    simp [wordExponent]
  · rw [framed_eq_T_mul_unnormalized, unnormalized_zero, mul_zero]

/-- The framed coloured Jones polynomial of a braid word is the quantum trace
`ColoredJones.quantumTraceB` of the word with the colour `N` on every strand. -/
theorem framed_eq_quantumTrace (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    framed N m w = quantumTraceB w (fun _ : Fin m => N) := by
  rw [quantumTrace_const_eq_sum, framed]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 3
  simp [Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- **The three polynomials on the unknot, without crossing and with one kink.**  For every
colour `N ≥ 1` the framed polynomial `ColoredJones.framed` is `[N]` on the closure of the braid
with one strand and `v^{-(N² - 1)/2} [N]` on the closure of `σ₀`, the unknot with the framing
`1`; the unframed polynomial `ColoredJones.unnormalized` is `[N]` on both; and the normalised
polynomial `ColoredJones.normalized` is `1` on both. -/
theorem framed_unnormalized_normalized_unknot (N : ℕ) (hN : 1 ≤ N) :
    (framed N 1 [] = QuantumGroup.qInt v N ∧
        framed N 2 [(0, true)] = T (-((N : ℤ) ^ 2 - 1)) * QuantumGroup.qInt v N) ∧
      (unnormalized N 1 [] = QuantumGroup.qInt v N ∧
        unnormalized N 2 [(0, true)] = QuantumGroup.qInt v N) ∧
      (normalized N 1 [] = 1 ∧ normalized N 2 [(0, true)] = 1) := by
  refine ⟨⟨framed_unknot N, (framed_kink N hN).1⟩, ⟨unnormalized_unknot_eq_qInt N, ?_⟩,
    normalized_unknot N hN, normalized_pos_kink N hN⟩
  rw [unnormalized_of_ne_zero N two_ne_zero, normalized_pos_kink N hN, mul_one]

/-- **The colour `2` is the Jones polynomial.**  For `N = 2` and all words on any number of
strands, the polynomials of three words that differ in one letter, a generator, its inverse or
no letter, satisfy the skein relation of the Jones polynomial in the variable `t = T⁴`,
`t⁻¹ J(L₊) - t J(L₋) = (t^{-1/2} - t^{1/2}) J(L₀)`, with the sign of the quantum invariant of
`sl₂`: it is the relation of `(-1)^c V`, where `c` is the number of components and `V` is the
Jones polynomial. -/
theorem two_skein_test (m : ℕ) (u w : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) :
    T (-4) * unnormalized 2 m (u ++ (i, true) :: w) -
          T 4 * unnormalized 2 m (u ++ (i, false) :: w) =
        (T (-2) - T 2) * unnormalized 2 m (u ++ w) ∧
      T (-4) * normalized 2 m (u ++ (i, true) :: w) -
          T 4 * normalized 2 m (u ++ (i, false) :: w) =
        (T (-2) - T 2) * normalized 2 m (u ++ w) :=
  ⟨unnormalized_two_skein m u w i, normalized_two_skein m u w i⟩

/-- The polynomials of a braid word depend only on the braid of the word. -/
theorem normalized_eq_of_braid_eq (N m : ℕ) (w w' : List (Fin (m - 1) × Bool))
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    normalized N m w = normalized N m w' ∧ unnormalized N m w = unnormalized N m w' :=
  ⟨normalized_congr N m h, unnormalized_congr N m h⟩

/-- **Equal colours.**  The operator of a word all of whose strands carry the colour `N` has the
entries of the operator `ColoredJones.tau` of a word whose strands carry arbitrary colours, taken
at the constant colouring: the entry in row `b` and column `a` is the coefficient
`tau w (fun _ => N) a b` of `e_b` in the image of `e_a`. -/
theorem braidMatrix_eq_tau (N m : ℕ) (w : List (Fin (m - 1) × Bool)) (a b : Fin m → Fin N) :
    braidMatrix N m w b a = tau w (fun _ => N) (fun i => (a i : ℕ)) (fun i => (b i : ℕ)) :=
  (tau_eq_braidMatrix N m w a b).symm

/-- **Far commutativity.**  On four strands the operators of `σ₀` and `σ₂`, which act on
disjoint pairs of tensor factors, commute, for every `N`, for the generators and for their
inverses. -/
theorem braidMatrix_far_commute (N : ℕ) (s s' : Bool) :
    braidMatrix N 4 [(0, s), (2, s')] = braidMatrix N 4 [(2, s'), (0, s)] := by
  apply braidMatrix_congr
  have hc : Commute (Braid.BraidGroup.mk 4 (FreeGroup.of 0))
      (Braid.BraidGroup.mk 4 (FreeGroup.of 2)) := by
    rw [Braid.BraidGroup.mk_of, Braid.BraidGroup.mk_of]
    exact Braid.BraidGroup.σ_comm (n := 4) (i := 0) (j := 2) (by simp)
  have e : ∀ (i j : Fin (4 - 1)) (t t' : Bool),
      Braid.BraidGroup.mk 4 (FreeGroup.mk [(i, t), (j, t')]) =
        (bif t then Braid.BraidGroup.mk 4 (FreeGroup.of i)
          else (Braid.BraidGroup.mk 4 (FreeGroup.of i))⁻¹) *
          (bif t' then Braid.BraidGroup.mk 4 (FreeGroup.of j)
            else (Braid.BraidGroup.mk 4 (FreeGroup.of j))⁻¹) := by
    intro i j t t'
    have e1 : (FreeGroup.mk [(i, t), (j, t')] : FreeGroup (Fin (4 - 1))) =
        (bif t then FreeGroup.of i else (FreeGroup.of i)⁻¹) *
          (bif t' then FreeGroup.of j else (FreeGroup.of j)⁻¹) := by
      cases t <;> cases t' <;> rfl
    rw [e1, map_mul]
    cases t <;> cases t' <;> simp
  rw [e, e]
  cases s <;> cases s' <;> simp only [cond_true, cond_false]
  · exact (hc.inv_left.inv_right).eq
  · exact hc.inv_left.eq
  · exact hc.inv_right.eq
  · exact hc.eq

/-- **The printed form in the source, as we read it.**  The source prints the entry of `B₋(n₁, n₂)` in row `(c, d)`
and column `(a, b)` as `f₊(n₁, n₂; a, b, b - c)` for `c - b = a - d`, with `f₊` where
`ColoredJones.bMinus` has `f₋`, and says that `B₋` is the inverse of `B₊`.  The matrix so
printed is not inverse to the operator of the generator for any colour `N ≥ 2`: both multiply
`e₀ ⊗ e₀` by `v^{-(N - 1)²/2}`, so that their product has the entry `v^{-(N - 1)²}` there.  The
operator of the inverse of the generator, built from `f₋`, is inverse to it
(`braidMatrix_cancel`). -/
theorem braidMatrix_mul_printed_ne_one (N : ℕ) (hN : 2 ≤ N) :
    braidMatrix N 2 [(0, true)] *
        Matrix.of (fun c a : Fin 2 → Fin N =>
          if (c 0 : ℕ) ≤ a 1 ∧ (c 0 : ℕ) + c 1 = a 0 + a 1 then
            fPlus N N (a 0) (a 1) (a 1 - c 0) else 0) ≠ 1 := by
  intro h
  set o : Fin 2 → Fin N := fun _ => ⟨0, by omega⟩ with ho
  have h1 := congrFun (congrFun h o) o
  rw [Matrix.mul_apply, Finset.sum_eq_single o] at h1
  · rw [(braidMatrix_singleton_two N o o).1] at h1
    simp only [rPlus, bPlus, Matrix.of_apply, ho, le_refl, and_self, if_true, Nat.sub_self,
      fPlus_zero, Matrix.one_apply_eq, ← T_add] at h1
    have h2 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h1
    simp only [eval₂_T, map_one, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h2
    rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h2
    have h3 : (2 : ℤ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    nlinarith
  · intro x _ hx
    rw [Matrix.of_apply, if_neg, mul_zero]
    rintro ⟨h2, h3⟩
    apply hx
    funext i
    apply Fin.ext
    simp only [ho] at h2 h3 ⊢
    fin_cases i <;> simp <;> omega
  · simp

/-- **The R-matrix of Murakami.**  For every `N` the operator of the inverse of the generator
on two strands, the inverse braiding operator `B₋(N, N)`, is the R-matrix of formula (2.2) of
Murakami's introduction to the volume conjecture,
`R^{ij}_{kl} = ∑_m δ_{l,i+m} δ_{k,j-m} {l}! {N-1-k}! / ({i}! {m}! {N-1-j}!) ·
  q^{(i-(N-1)/2)(j-(N-1)/2) - m(i-j)/2 - m(m+1)/4}`
with `q^{1/4} = T`, written in the basis `g_x e_x`, where `g_x = {x}! {N-1-x}! T^{-x²}` is not
zero.  For `l = i + m` and `j = k + m` the coefficient of `e_i ⊗ e_j` in the image of
`e_k ⊗ e_l`, multiplied by `g_k g_l`, is `g_i g_j` times the term of (2.2), here with its
denominator `{i}! {m}! {N-1-j}!` on the other side; the other coefficients are zero, as in
(2.2).  Murakami lets a generator of the braid group act by `R`, which is the operator of the
inverse of the generator here; the two polynomials of a braid are compared in
`YangBaxter.coloredJonesOperator_invariant_mul`. -/
theorem braidMatrix_inverse_eq_murakami (N : ℕ) (g : ℕ → LaurentPolynomial ℤ)
    (hg : ∀ x : ℕ, g x = braceFactorial (x : ℤ) x *
      braceFactorial ((N - 1 - x : ℕ) : ℤ) (N - 1 - x) * T (-((x : ℤ) ^ 2)))
    (i j k l : Fin N) :
    (∀ m : ℕ, (l : ℕ) = i + m → (j : ℕ) = k + m →
      braceFactorial ((i : ℕ) : ℤ) i * braceFactorial (m : ℤ) m *
          braceFactorial ((N - 1 - j : ℕ) : ℤ) (N - 1 - j) *
          (g k * g l * braidMatrix N 2 [(0, false)] ![i, j] ![k, l]) =
        g i * g j *
          (braceFactorial ((l : ℕ) : ℤ) l * braceFactorial ((N - 1 - k : ℕ) : ℤ) (N - 1 - k) *
            T ((2 * ((i : ℕ) : ℤ) - ((N : ℤ) - 1)) * (2 * ((j : ℕ) : ℤ) - ((N : ℤ) - 1)) -
              2 * (m : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1)))) ∧
      ((∀ m : ℕ, ¬((l : ℕ) = i + m ∧ (j : ℕ) = k + m)) →
        braidMatrix N 2 [(0, false)] ![i, j] ![k, l] = 0) ∧
      g i ≠ 0 := by
  obtain rfl : g = murakamiGauge N := funext hg
  rw [(braidMatrix_singleton_two N ![k, l] ![i, j]).2]
  exact ⟨fun m hl hj => murakamiGauge_mul_rMinus N i j k l m hl hj,
    rMinus_eq_zero_of_forall_not N i j k l, murakamiGauge_ne_zero N i⟩

/-- **The braiding operator for `N = 3`, on `e₀ ⊗ e_b`.**  The entry with indices `b c d` of the
table is the coefficient of `e_c ⊗ e_d` in the image of `e₀ ⊗ e_b` under the operator of the
generator: `e₀ ⊗ e₀ ↦ T⁻⁴ e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ e₁ ⊗ e₀` and `e₀ ⊗ e₂ ↦ T⁴ e₂ ⊗ e₀`. -/
theorem braidMatrix_three_generator_zero (c d b : Fin 3) :
    braidMatrix 3 2 [(0, true)] ![c, d] ![0, b] =
      ![![![T (-4), 0, 0], ![0, 0, 0], ![0, 0, 0]],
        ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![T 4, 0, 0]]] b c d := by
  rw [(braidMatrix_singleton_two 3 ![0, b] ![c, d]).1]
  fin_cases c <;> fin_cases d <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]

/-- **The braiding operator for `N = 3`, on `e₁ ⊗ e_b`.**  The entry with indices `b c d` of the
table is the coefficient of `e_c ⊗ e_d` in the image of `e₁ ⊗ e_b` under the operator of the
generator: `e₁ ⊗ e₀ ↦ e₀ ⊗ e₁ + (T⁻⁴ - T⁴) e₁ ⊗ e₀`,
`e₁ ⊗ e₁ ↦ e₁ ⊗ e₁ - (T² + T⁻²)(T⁴ - T⁻⁴) e₂ ⊗ e₀` and `e₁ ⊗ e₂ ↦ e₂ ⊗ e₁`. -/
theorem braidMatrix_three_generator_one (c d b : Fin 3) :
    braidMatrix 3 2 [(0, true)] ![c, d] ![1, b] =
      ![![![0, 1, 0], ![T (-4) - T 4, 0, 0], ![0, 0, 0]],
        ![![0, 0, 0], ![0, 1, 0], ![T (-6) + T (-2) - T 2 - T 6, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]] b c d := by
  rw [(braidMatrix_singleton_two 3 ![1, b] ![c, d]).1]
  fin_cases c <;> fin_cases d <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self,
      QuantumGroup.qBinomial_one_right, QuantumGroup.qInt_two]
  simp only [val_v, val_v_inv, mul_sub, add_mul, neg_mul, ← T_add]
  norm_num
  abel

/-- **The braiding operator for `N = 3`, on `e₂ ⊗ e_b`.**  The entry with indices `b c d` of the
table is the coefficient of `e_c ⊗ e_d` in the image of `e₂ ⊗ e_b` under the operator of the
generator: `e₂ ⊗ e₀ ↦ T⁴ e₀ ⊗ e₂ + (T² - T⁶) e₁ ⊗ e₁ + T² (T⁴ - T⁻⁴)(T² - T⁻²) e₂ ⊗ e₀`,
`e₂ ⊗ e₁ ↦ e₁ ⊗ e₂ + (T⁻⁴ - T⁴) e₂ ⊗ e₁` and `e₂ ⊗ e₂ ↦ T⁻⁴ e₂ ⊗ e₂`. -/
theorem braidMatrix_three_generator_two (c d b : Fin 3) :
    braidMatrix 3 2 [(0, true)] ![c, d] ![2, b] =
      ![![![0, 0, T 4], ![0, T 2 - T 6, 0], ![T 8 - T 4 - 1 + T (-4), 0, 0]],
        ![![0, 0, 0], ![0, 0, 1], ![0, T (-4) - T 4, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, T (-4)]]] b c d := by
  rw [(braidMatrix_singleton_two 3 ![2, b] ![c, d]).1]
  fin_cases c <;> fin_cases d <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self,
      QuantumGroup.qBinomial_one_right, QuantumGroup.qInt_two, Finset.prod_range_succ]
  all_goals
    simp only [val_v, val_v_inv, sub_mul, mul_sub, add_mul, neg_mul, ← T_add]
    norm_num
    try abel

/-- **The braiding operator is not symmetric.**  For `N = 3` the coefficient of `e₂ ⊗ e₀` in the
image of `e₁ ⊗ e₁` is `-(T² + T⁻²)(T⁴ - T⁻⁴)`, while the coefficient of `e₁ ⊗ e₁` in the image of
`e₂ ⊗ e₀` is `T² - T⁶`: the matrix of the generator is not its transpose, so rows and columns
cannot be exchanged. -/
theorem braidMatrix_three_transpose_ne :
    (braidMatrix 3 2 [(0, true)]).transpose ≠ braidMatrix 3 2 [(0, true)] := by
  intro h
  have h1 := congrFun (congrFun h ![1, 1]) ![2, 0]
  rw [Matrix.transpose_apply, braidMatrix_three_generator_one,
    braidMatrix_three_generator_two] at h1
  have h2 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h1
  simp [eval₂_T] at h2
  norm_num at h2

/-- The operator `E` of quantum `sl₂` on the space with basis `e₀, …, e_{N-1}`, the simple module
of dimension `N` with highest weight vector `e₀`: `E e_j = [N - j] e_{j-1}` and `E e₀ = 0`. -/
noncomputable def slTwoE (N : ℕ) : Matrix (Fin N) (Fin N) (LaurentPolynomial ℤ) :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j then QuantumGroup.qInt v ((N - j : ℕ) : ℤ) else 0

/-- The operator `F` of quantum `sl₂` on the space with basis `e₀, …, e_{N-1}`:
`F e_j = [j + 1] e_{j+1}` and `F e_{N-1} = 0`. -/
noncomputable def slTwoF (N : ℕ) : Matrix (Fin N) (Fin N) (LaurentPolynomial ℤ) :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then QuantumGroup.qInt v ((i : ℕ) : ℤ) else 0

/-- The operator `K^s` of quantum `sl₂` on the space with basis `e₀, …, e_{N-1}`, for an integer
`s`: `K^s e_j = v^{s (N - 1 - 2j)} e_j`. -/
noncomputable def slTwoK (N : ℕ) (s : ℤ) : Matrix (Fin N) (Fin N) (LaurentPolynomial ℤ) :=
  Matrix.diagonal fun j => T (2 * (s * ((N : ℤ) - 1 - 2 * ((j : ℕ) : ℤ))))

/-- The operator `A ⊗ B` on the tensor square of the space with basis `e₀, …, e_{N-1}`, as a
matrix indexed by the labellings of two strands: the entry in row `c` and column `a` is the
coefficient of `e_{c₀} ⊗ e_{c₁}` in the image of `e_{a₀} ⊗ e_{a₁}`. -/
noncomputable def tensorTwo {N : ℕ} (A B : Matrix (Fin N) (Fin N) (LaurentPolynomial ℤ)) :
    Matrix (Fin 2 → Fin N) (Fin 2 → Fin N) (LaurentPolynomial ℤ) :=
  Matrix.of fun c a => A (c 0) (a 0) * B (c 1) (a 1)

open QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix in
/-- For `N = n + 1` the operators `E`, `F`, `K`, `K⁻¹` above are the generators of quantum `sl₂`
on the Weyl module of highest weight `n`. -/
theorem slTwo_eq_weyl (n : ℕ) :
    slTwoE (n + 1) = Sl2Weyl.E v n ∧ slTwoF (n + 1) = Sl2Weyl.F v n ∧
      slTwoK (n + 1) 1 = Sl2Weyl.K v n ∧ slTwoK (n + 1) (-1) = Sl2Weyl.Kinv v n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Sl2Weyl.E_apply, slTwoE, Matrix.of_apply]
    split_ifs with h
    · have hj := j.isLt
      have e : n + 1 - (j : ℕ) = n - (i : ℕ) := by omega
      rw [e]
    · rfl
  · ext i j
    rw [Sl2Weyl.F_apply, slTwoF, Matrix.of_apply]
  · unfold slTwoK Sl2Weyl.K
    congr 1
    funext i
    rw [val_v_zpow]
    congr 1
    push_cast
    ring
  · unfold slTwoK Sl2Weyl.Kinv
    congr 1
    funext i
    rw [val_v_zpow]
    congr 1
    push_cast
    ring

open QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix in
/-- The operator `A ⊗ B` is `A` at the first strand times `B` at the second. -/
theorem tensorTwo_eq_single_mul_single {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentPolynomial ℤ)) :
    tensorTwo A B = single (0 : Fin 2) A * single (1 : Fin 2) B := by
  ext c a
  rw [single_mul_single_apply (by decide : (0 : Fin 2) ≠ 1), if_pos]
  · rfl
  · intro l h0 h1
    fin_cases l <;> simp at h0 h1

open QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix in
/-- On the tensor square the coproducts `E ⊗ 1 + K ⊗ E`, `F ⊗ K⁻¹ + 1 ⊗ F` and `K ⊗ K` are the
actions of `E`, `F` and `K` on two sites. -/
theorem tensorTwo_eq_coproduct (n : ℕ) :
    tensorTwo (slTwoE (n + 1)) 1 + tensorTwo (slTwoK (n + 1) 1) (slTwoE (n + 1)) = eAll v n 2 ∧
      tensorTwo (slTwoF (n + 1)) (slTwoK (n + 1) (-1)) + tensorTwo 1 (slTwoF (n + 1)) =
        fAll v n 2 ∧
      tensorTwo (slTwoK (n + 1) 1) (slTwoK (n + 1) 1) = kSet v n Finset.univ := by
  obtain ⟨hE, hF, hK, hKi⟩ := slTwo_eq_weyl n
  have h0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 2) = insert 0 ∅ := by decide
  have h2 : Finset.Ioi (0 : Fin 2) = insert 1 ∅ := by decide
  have h3 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have h4 : (Finset.univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorTwo_eq_single_mul_single, tensorTwo_eq_single_mul_single, hE, hK, single_one,
      mul_one]
    unfold eAll
    rw [Fin.sum_univ_two, h0, h1, kSet_insert v n (by simp), kSet_empty, mul_one, one_mul]
  · rw [tensorTwo_eq_single_mul_single, tensorTwo_eq_single_mul_single, hF, hKi, single_one,
      one_mul]
    unfold fAll
    rw [Fin.sum_univ_two, h2, h3, kSet_insert v⁻¹ n (by simp), kSet_empty, mul_one, mul_one,
      K_inv]
  · rw [tensorTwo_eq_single_mul_single, hK, h4, kSet_insert v n (by simp),
      kSet_insert v n (by simp), kSet_empty, mul_one]

/-- **The operators of braids are maps of modules over quantum `sl₂`.**  On the space with basis
`e₀, …, e_{N-1}` let `K e_j = v^{N-1-2j} e_j`, `E e_j = [N - j] e_{j-1}` and
`F e_j = [j + 1] e_{j+1}`.  These satisfy the relations `K E = v² E K`, `K F = v⁻² F K` and
`(v - v⁻¹)(E F - F E) = K - K⁻¹` of quantum `sl₂`, with `v = T²`: the space is the simple module
of dimension `N`, and `e_j` is the divided power `F^j e₀ / [j]!` of its highest weight vector.
The operator of every braid word on two strands commutes with the action of `E`, `F` and `K` on
the tensor square through the coproduct `Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`,
`Δ K = K ⊗ K`, for every `N`. -/
theorem braidMatrix_commute_slTwo (N : ℕ) (w : List (Fin (2 - 1) × Bool)) :
    (slTwoK N 1 * slTwoE N = (T 4 : LaurentPolynomial ℤ) • (slTwoE N * slTwoK N 1) ∧
      slTwoK N 1 * slTwoF N = (T (-4) : LaurentPolynomial ℤ) • (slTwoF N * slTwoK N 1) ∧
      (T 2 - T (-2) : LaurentPolynomial ℤ) • (slTwoE N * slTwoF N - slTwoF N * slTwoE N) =
        slTwoK N 1 - slTwoK N (-1)) ∧
      Commute (braidMatrix N 2 w)
        (tensorTwo (slTwoE N) 1 + tensorTwo (slTwoK N 1) (slTwoE N)) ∧
      Commute (braidMatrix N 2 w)
        (tensorTwo (slTwoF N) (slTwoK N (-1)) + tensorTwo 1 (slTwoF N)) ∧
      Commute (braidMatrix N 2 w) (tensorTwo (slTwoK N 1) (slTwoK N 1)) := by
  cases N with
  | zero =>
    exact ⟨⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n =>
    obtain ⟨hE, hF, hK, hKi⟩ := slTwo_eq_weyl n
    obtain ⟨tE, tF, tK⟩ := tensorTwo_eq_coproduct n
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hE, hK, QuantumGroup.Sl2Weyl.K_mul_E, val_v_zpow]
      norm_num
    · rw [hF, hK, QuantumGroup.Sl2Weyl.K_mul_F, val_v_zpow]
      norm_num
    · rw [hE, hF, hK, hKi, ← QuantumGroup.Sl2Weyl.commutator]
      rfl
    · rw [tE]
      exact braidMatrix_commute_eAll n 2 w
    · rw [tF]
      exact braidMatrix_commute_fAll n 2 w
    · rw [tK]
      exact braidMatrix_commute_kSet_univ n 2 v w

open QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix in
/-- **The sign in the exponent of `K`.**  The quantum trace of a word is the trace of `τ(w) K⁻¹`.
The trace of `τ(w) K` is the same polynomial, for every colour and every word: the operator of a
word commutes with the actions of `E` and `F`, and `(v - v⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem framed_eq_sum_mul_K (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    framed N m w = ∑ a : Fin m → Fin N,
      braidMatrix N m w a a *
        T (2 * (((N : ℤ) - 1) * (m : ℤ) - 2 * ∑ j, ((a j : ℕ) : ℤ))) := by
  cases N with
  | zero =>
    refine Finset.sum_congr rfl fun a _ => ?_
    cases m with
    | zero => simp
    | succ m => exact (a 0).elim0
  | succ n =>
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    have hφ : Function.Injective φ := IsFractionRing.injective _ _
    have hd := inv_mul_cancel₀ (map_v_sub_inv_ne_zero φ hφ)
    have hR := (rel_eAll_fAll _ n m hd).comm
    obtain ⟨-, hF, -⟩ := map_braidMatrix_commute φ n m w
    have hK (u : (LaurentPolynomial ℤ)ˣ) :
        Matrix.trace ((braidMatrix (n + 1) m w).map φ *
          kSet (Units.map (φ : LaurentPolynomial ℤ →* _) u) n Finset.univ) =
        φ (∑ a, braidMatrix (n + 1) m w a a *
          ((u ^ weight n m a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) := by
      rw [← map_kSet, ← Matrix.map_mul, map_sum]
      exact Finset.sum_congr rfl fun a _ => congrArg φ (Matrix.mul_diagonal _ _ _ _)
    have h0 := congrArg (fun M => Matrix.trace ((braidMatrix (n + 1) m w).map φ * M)) hR
    beta_reduce at h0
    rw [mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc, hF.eq, Matrix.trace_mul_cycle,
      sub_self, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, eq_comm, mul_eq_zero,
      or_iff_right (left_ne_zero_of_mul_eq_one hd), mul_sub, Matrix.trace_sub, sub_eq_zero,
      ← map_inv, hK, hK] at h0
    have h1 (a : Fin m → Fin (n + 1)) :
        weight n m a = (((n + 1 : ℕ) : ℤ) - 1) * (m : ℤ) - 2 * ∑ j, ((a j : ℕ) : ℤ) := by
      rw [weight, Finset.sum_sub_distrib, Finset.mul_sum]
      simp [mul_comm]
    simp only [h1, val_v_zpow, val_v_inv_zpow] at h0
    exact hφ h0.symm

end ColoredJones

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
