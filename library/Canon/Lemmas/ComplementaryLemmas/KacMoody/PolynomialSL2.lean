import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials on `SL₂`

An integral polynomial in the entries of a matrix that vanishes on `SL₂(ℚ)` vanishes on `SL₂(R)` for
every commutative ring `R`.  The same holds for upper triangular matrices, and for unipotent ones.
-/

open MvPolynomial

namespace ComplementaryLemmas.PolynomialSL2

variable {R : Type*} [CommRing R]

/-- The value of an integral polynomial at the entries of a matrix. -/
noncomputable def evalAt (a b c d : R) : MvPolynomial (Fin 4) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) ![a, b, c, d]

/-- A polynomial in the first three entries. -/
noncomputable def three : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 4) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0, X 1, X 2]

theorem evalAt_three (a b c d : R) (Q : MvPolynomial (Fin 3) ℤ) :
    evalAt a b c d (three Q) = eval₂Hom (Int.castRingHom R) ![a, b, c] Q := by
  refine DFunLike.congr_fun (f := (evalAt a b c d).comp three) ?_ Q
  refine MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ ?_
  fin_cases i <;> simp [evalAt, three]

/-- Up to a power of `a` and to multiples of `a d - b c - 1`, a polynomial in the entries is a
polynomial in `a`, `b`, `c`. -/
theorem exists_eq (P : MvPolynomial (Fin 4) ℤ) : ∃ (N : ℕ) (Q : MvPolynomial (Fin 3) ℤ)
    (S : MvPolynomial (Fin 4) ℤ), X 0 ^ N * P = three Q + (X 0 * X 3 - X 1 * X 2 - 1) * S := by
  have hX (i : Fin 3) : three (X i) = ![X 0, X 1, X 2] i := by simp [three]
  induction P using MvPolynomial.induction_on with
  | C n => exact ⟨0, C n, 0, by simp [three]⟩
  | add P P' hP hP' =>
    obtain ⟨N, Q, S, h⟩ := hP
    obtain ⟨N', Q', S', h'⟩ := hP'
    refine ⟨N + N', X 0 ^ N' * Q + X 0 ^ N * Q', X 0 ^ N' * S + X 0 ^ N * S', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hX]
    simp only [Matrix.cons_val_zero]
    linear_combination X 0 ^ N' * h + X 0 ^ N * h'
  | mul_X P i hP =>
    obtain ⟨N, Q, S, h⟩ := hP
    match i with
    | 0 => exact ⟨N, Q * X 0, S * X 0, by
        rw [map_mul, hX]; simp only [Matrix.cons_val_zero]; linear_combination X 0 * h⟩
    | 1 => exact ⟨N, Q * X 1, S * X 1, by
        rw [map_mul, hX]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination X 1 * h⟩
    | 2 => exact ⟨N, Q * X 2, S * X 2, by
        rw [map_mul, hX]; simp only [Matrix.cons_val]; linear_combination X 2 * h⟩
    | 3 => exact ⟨N + 1, Q * (1 + X 1 * X 2), S * (X 0 * X 3) + three Q, by
        rw [map_mul, map_add, map_mul, map_one, hX, hX]; simp only [Matrix.cons_val]
        linear_combination X 0 * X 3 * h⟩

/-- A polynomial that vanishes at all rational points with non-zero first coordinate is zero. -/
theorem eq_zero_of_forall {Q : MvPolynomial (Fin 3) ℤ}
    (h : ∀ a b c : ℚ, a ≠ 0 → eval₂Hom (Int.castRingHom ℚ) ![a, b, c] Q = 0) : Q = 0 := by
  have h1 : MvPolynomial.map (Int.castRingHom ℚ) (X 0 * Q) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hx : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [map_zero, eval_map, eval₂_mul, eval₂_X]
    by_cases h0 : x 0 = 0
    · rw [h0, zero_mul]
    · have := h (x 0) (x 1) (x 2) h0
      rw [coe_eval₂Hom, hx] at this
      rw [this, mul_zero]
  have h2 : X 0 * Q = 0 := map_injective _ Int.cast_injective (h1.trans (map_zero _).symm)
  exact (mul_eq_zero.1 h2).resolve_left (X_ne_zero 0)

theorem pow_mul_evalAt {N : ℕ} {P S : MvPolynomial (Fin 4) ℤ} {Q : MvPolynomial (Fin 3) ℤ}
    (h : X 0 ^ N * P = three Q + (X 0 * X 3 - X 1 * X 2 - 1) * S) {a b c d : R}
    (hd : a * d - b * c = 1) :
    a ^ N * evalAt a b c d P = eval₂Hom (Int.castRingHom R) ![a, b, c] Q := by
  have := congrArg (evalAt a b c d) h
  rw [map_add, evalAt_three] at this
  simpa [evalAt, sub_eq_zero.2 hd] using this

/-- If a polynomial vanishes on `SL₂(ℚ)`, then a power of `a` times its value on a matrix of
determinant one is zero. -/
theorem exists_pow_mul_eq_zero {P : MvPolynomial (Fin 4) ℤ}
    (h : ∀ a b c d : ℚ, a * d - b * c = 1 → evalAt a b c d P = 0)
    {a b c d : R} (hd : a * d - b * c = 1) : ∃ N : ℕ, a ^ N * evalAt a b c d P = 0 := by
  obtain ⟨N, Q, S, hQ⟩ := exists_eq P
  have h0 : Q = 0 := eq_zero_of_forall fun a b c ha ↦ by
    have hd : a * ((1 + b * c) / a) - b * c = 1 := by field_simp; ring
    rw [← pow_mul_evalAt hQ hd, h _ _ _ _ hd, mul_zero]
  exact ⟨N, by rw [pow_mul_evalAt hQ hd, h0, map_zero]⟩

/-- Substitution of polynomials for the variables, and evaluation. -/
theorem eval_substitute {σ τ : Type*} (x : τ → R) (t : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : eval₂Hom (Int.castRingHom R) x (eval₂Hom (Int.castRingHom _) t P) =
      eval₂Hom (Int.castRingHom R) (fun i ↦ eval₂Hom (Int.castRingHom R) x (t i)) P := by
  refine DFunLike.congr_fun
    (f := (eval₂Hom (Int.castRingHom R) x).comp (eval₂Hom (Int.castRingHom _) t)) ?_ P
  exact MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ by simp

theorem evalAt_rotate (a b c d : R) (P : MvPolynomial (Fin 4) ℤ) :
    evalAt a b c d (eval₂Hom (Int.castRingHom _) ![-X 2, -X 3, X 0, X 1] P) =
      evalAt (-c) (-d) a b P := by
  rw [evalAt, eval_substitute, evalAt]
  congr 2
  ext i
  fin_cases i <;> simp

/-- An integral polynomial that vanishes on `SL₂(ℚ)` vanishes on `SL₂(R)`. -/
theorem evalAt_eq_zero {P : MvPolynomial (Fin 4) ℤ}
    (h : ∀ a b c d : ℚ, a * d - b * c = 1 → evalAt a b c d P = 0) {a b c d : R}
    (hd : a * d - b * c = 1) : evalAt a b c d P = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero h hd
  obtain ⟨N', hN'⟩ := exists_pow_mul_eq_zero
    (P := eval₂Hom (Int.castRingHom _) ![-X 2, -X 3, X 0, X 1] P) (a := c) (b := d) (c := -a)
    (d := -b) (fun a b c d hd ↦ by
      rw [evalAt_rotate]
      exact h _ _ _ _ (by linear_combination hd)) (by linear_combination hd)
  rw [evalAt_rotate, neg_neg, neg_neg] at hN'
  have hc : IsCoprime a c := ⟨d, -b, by linear_combination hd⟩
  obtain ⟨u, v, huv⟩ := hc.pow (m := N) (n := N')
  linear_combination u * hN + v * hN' - evalAt a b c d P * huv

theorem eval_upper (a b c : R) (Q : MvPolynomial (Fin 3) ℤ) :
    eval₂Hom (Int.castRingHom R) ![a, b, c]
      (eval₂Hom (Int.castRingHom _) ![X 0, X 1, (0 : MvPolynomial (Fin 3) ℤ)] Q) =
        eval₂Hom (Int.castRingHom R) ![a, b, 0] Q := by
  rw [eval_substitute]
  congr 2
  ext i
  fin_cases i <;> simp

theorem eval_unipotent (a b c : R) (P : MvPolynomial (Fin 4) ℤ) :
    eval₂Hom (Int.castRingHom R) ![a, b, c]
      (eval₂Hom (Int.castRingHom _) ![1, X 1, 0, (1 : MvPolynomial (Fin 3) ℤ)] P) =
        evalAt 1 b 0 1 P := by
  rw [eval_substitute, evalAt]
  congr 2
  ext i
  fin_cases i <;> simp

/-- An integral polynomial that vanishes on the upper triangular matrices of `SL₂(ℚ)` vanishes on
those of `SL₂(R)`. -/
theorem evalAt_upper_eq_zero {P : MvPolynomial (Fin 4) ℤ}
    (h : ∀ a b d : ℚ, a * d = 1 → evalAt a b 0 d P = 0) {a b d : R} (hd : a * d = 1) :
    evalAt a b 0 d P = 0 := by
  obtain ⟨N, Q, S, hQ⟩ := exists_eq P
  have h0 : eval₂Hom (Int.castRingHom _) ![X 0, X 1, (0 : MvPolynomial (Fin 3) ℤ)] Q = 0 :=
    eq_zero_of_forall fun a b c ha ↦ by
      rw [eval_upper, ← pow_mul_evalAt (d := a⁻¹) hQ (by rw [mul_inv_cancel₀ ha]; simp),
        h _ _ _ (mul_inv_cancel₀ ha), mul_zero]
  have h1 := pow_mul_evalAt (b := b) hQ (show a * d - b * 0 = 1 by rw [hd]; simp)
  rw [← eval_upper a b 0, h0, map_zero] at h1
  exact ((IsUnit.of_mul_eq_one _ hd).pow N).mul_right_eq_zero.1 h1

/-- An integral polynomial that vanishes on the unipotent upper triangular matrices of `SL₂(ℚ)`
vanishes on those of `SL₂(R)`. -/
theorem evalAt_unipotent_eq_zero {P : MvPolynomial (Fin 4) ℤ}
    (h : ∀ b : ℚ, evalAt 1 b 0 1 P = 0) (b : R) : evalAt 1 b 0 1 P = 0 := by
  have h0 : eval₂Hom (Int.castRingHom _) ![1, X 1, 0, (1 : MvPolynomial (Fin 3) ℤ)] P = 0 :=
    eq_zero_of_forall fun a b c _ ↦ by rw [eval_unipotent, h]
  rw [← eval_unipotent 1 b 1, h0, map_zero]

end ComplementaryLemmas.PolynomialSL2
