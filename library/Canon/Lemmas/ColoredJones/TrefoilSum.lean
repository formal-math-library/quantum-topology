import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.Lemmas.ColoredJones.StateSum
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.Lemmas.YangBaxter.OneTangle

/-!
# The coloured Jones function of the right-handed trefoil

The right-handed trefoil is the closure of the braid word `σ₀³` on two strands.  With the label
`0` on the open strand, a state of the state sum of `ColoredJones.normalized N 2 σ₀³` is given by
the label `k < N` of the closed strand, so that the polynomial is a single sum over `k`.  Taking
the powers of `T` out of the factors `{N - 1 - i} = T ^ (2 (N - 1 - i)) - T ^ (-2 (N - 1 - i))`
turns this sum into the sum `QHolonomic.trefoilSum` at `T⁴`, and the function of the word, read
in the variable `t = T⁻¹`, into the sequence `QHolonomic.trefoilSeq`.

## Main results

* `ColoredJones.normalized_rightTrefoil_eq_sum`: the single sum, for every colour `N`.
* `ColoredJones.unnormalized_rightTrefoil`: the unframed polynomial of the colour `N` is
  `T ^ (2 N - 2) * QHolonomic.trefoilCore (T ^ 4) N`.
* `ColoredJones.wordFunction_rightTrefoil`: the function of the word `σ₀³` over a commutative
  ring `R` is `QHolonomic.trefoilSeq t`, where `t` is the variable of `R[t, t⁻¹]`.
-/

open LaurentPolynomial Finset

namespace ColoredJones

/-- The diagonal entry of the cube of the braiding operator at a pair `(0, k)`: the only
intermediate states are `(k, 0)` and `(k, 0)`. -/
theorem rPlus_cube_diag_zero (N : ℕ) (x y : Fin N) (hx : x.val = 0) :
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

/-- The right-handed trefoil for every colour `N`, the closure of the word `σ₀³`: the polynomial
is the single sum `∑_{k < N} (-1)^k v^{(N - 1)(2 + 3k) - k(k - 5)/2} {N - 1}{N - 2}⋯{N - k}`,
where `{n} = vⁿ - v⁻ⁿ` and `v = T²`. -/
theorem normalized_rightTrefoil_eq_sum (N : ℕ) :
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
  rw [rPlus_cube_diag_zero N _ y rfl, fPlus_at_zero, fPlus_at_zero]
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

/-- The summand of index `k` of the single sum of the right-handed trefoil is `T ^ (4 (N - 1))`
times the summand of the trefoil sum at `T⁴`. -/
theorem rightTrefoil_term_eq (N k : ℕ) (hk : k < N) :
    (-1) ^ k * T (2 * ((N : ℤ) - 1) * (2 + 3 * k) - k * ((k : ℤ) - 5)) *
        ∏ i ∈ Finset.range k, (T (2 * ((N : ℤ) - 1 - i)) - T (-(2 * ((N : ℤ) - 1 - i)))) =
      T (4 * ((N : ℤ) - 1)) * QHolonomic.trefoilTerm (T 4 : ℤ[T;T⁻¹]) N k := by
  have hb := braceFactorial_eq_neg ((N : ℤ) - 1) k
  simp only [braceFactorial, brace] at hb
  have hP : ∏ i ∈ range k, (1 - (T 4 : ℤ[T;T⁻¹]) ^ (N - 1 - i)) =
      ∏ i ∈ range k, (1 - T (4 * ((N : ℤ) - 1 - i))) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < k := Finset.mem_range.mp hi
    rw [T_pow]
    congr 2
    have h1 : ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i := by omega
    rw [h1]
    ring
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [hb, QHolonomic.trefoilTerm, T_pow, hP]
  have hc : ∀ (s a b P : ℤ[T;T⁻¹]), s * a * (s * b * P) = s * s * (a * b) * P := by
    intro s a b P
    ring
  rw [hc, hs, one_mul, ← T_add, ← mul_assoc, ← T_add]
  congr 2
  push_cast
  ring

/-- The unframed coloured Jones polynomial of the word `σ₀³` for the colour `N` is
`T ^ (2 N - 2) * (1 + T⁴ + ⋯ + T ^ (4 (N - 1))) *
  ∑_{k < N} T ^ (4 N k) * ∏_{i < k} (1 - T ^ (4 (N - 1 - i)))`. -/
theorem unnormalized_rightTrefoil (N : ℕ) :
    unnormalized N 2 [(0, true), (0, true), (0, true)] =
      T (2 * (N : ℤ) - 2) * QHolonomic.trefoilCore (T 4 : ℤ[T;T⁻¹]) N := by
  have h1 : ∑ a ∈ range N, (T (-(2 * ((N : ℤ) - 1 - 2 * (a : ℤ)))) : ℤ[T;T⁻¹]) =
      T (-(2 * ((N : ℤ) - 1))) * ∑ j ∈ range N, (T 4 : ℤ[T;T⁻¹]) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [T_pow, ← T_add]
    congr 1
    ring
  have h2 : (T (2 * (N : ℤ) - 2) : ℤ[T;T⁻¹]) =
      T (-(2 * ((N : ℤ) - 1))) * T (4 * ((N : ℤ) - 1)) := by
    rw [← T_add]
    congr 1
    ring
  rw [unnormalized_of_ne_zero N two_ne_zero, normalized_rightTrefoil_eq_sum, ← sum_T_eq_qInt, h1,
    Finset.sum_congr rfl fun k hk => rightTrefoil_term_eq N k (Finset.mem_range.mp hk),
    ← Finset.mul_sum, h2, QHolonomic.trefoilCore, QHolonomic.trefoilSum]
  ring

/-- The change of variable `t = T⁻¹` with coefficients in `R` sends `T ^ k` to `T ^ (-k)`. -/
theorem eval₂_unit_T_neg_one_T (R : Type*) [CommRing R] (k : ℤ) :
    eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (T k) = T (-k) := by
  rw [eval₂_T]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_neg_one]
  · rw [zpow_neg, zpow_natCast, neg_neg]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_neg_one, ← T_add, neg_add_cancel,
      T_zero]

/-- The coloured Jones function of the braid word `σ₀³`, whose closed braid is the right-handed
trefoil, is the sequence `QHolonomic.trefoilSeq t`, where `t` is the variable of `R[t, t⁻¹]`:
the colour `n ≥ 1` has the value
`t ^ (2 - 2 n) * (1 + t⁻⁴ + ⋯ + t ^ (-4 (n - 1))) *
  ∑_{k < n} t ^ (-4 n k) * ∏_{i = 1}^{k} (1 - t ^ (4 i - 4 n))`. -/
theorem wordFunction_rightTrefoil {R : Type*} [CommRing R] (t : R[T;T⁻¹]ˣ)
    (ht : (t : R[T;T⁻¹]) = T 1) :
    wordFunction R 2 [(0, true), (0, true), (0, true)] = QHolonomic.trefoilSeq t := by
  funext n
  have hinv : ((t⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (-1) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ht, ← T_add, add_neg_cancel, T_zero]
  have h2 : ((t ^ 2 : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T 2 := by
    rw [Units.val_pow_eq_pow_val, ht, T_pow]
    norm_num
  rw [wordFunction, QHolonomic.trefoilSeq, unnormalized_rightTrefoil, zsmul_eq_mul, map_mul,
    eval₂_unit_T_neg_one_T, QHolonomic.map_trefoilCore, eval₂_unit_T_neg_one_T, hinv, h2, T_pow,
    T_pow, ← T_add]
  congr 3
  push_cast
  ring

end ColoredJones
