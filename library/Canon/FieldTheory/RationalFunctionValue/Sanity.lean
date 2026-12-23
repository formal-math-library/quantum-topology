import Canon.FieldTheory.RationalFunctionValue
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for values of rational functions

A value is unique, polynomials take their usual values, `x / y` has the value `2 / 3` at `(2, 3)`
and no other, `1 / x` is not regular at `x = 0`, and `(x² - y²) / (x - y)` has the value `2` at
`(1, 1)`, where the denominator of this fraction vanishes.
-/

namespace MvPolynomial.RationalValueSanity

variable {σ k L : Type*} [Field k] [Field L] [Algebra k L] {p : σ → L}

/-- A rational function has at most one value at a point. -/
theorem value_unique {x : FractionRing (MvPolynomial σ k)} {z z' : L}
    (h : IsRationalValue p x z) (h' : IsRationalValue p x z') : z = z' := by
  obtain ⟨A, B, hB, hx, hz⟩ := h
  obtain ⟨A', B', hB', hx', hz'⟩ := h'
  have key : A * B' = A' * B := by
    refine IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) ?_
    rw [map_mul, map_mul, ← hx, ← hx', mul_assoc, mul_assoc,
      mul_comm (algebraMap _ (FractionRing (MvPolynomial σ k)) B)]
  have key' := congrArg (aeval p) key
  rw [map_mul, map_mul, ← hz, ← hz', mul_assoc, mul_assoc, mul_comm (aeval p B')] at key'
  exact mul_right_cancel₀ (mul_ne_zero hB hB') key'

/-- A polynomial is regular everywhere with its usual value. -/
theorem value_polynomial (A : MvPolynomial σ k) :
    IsRationalValue p (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) A)
      (aeval p A) :=
  ⟨A, 1, by simp, by simp, by simp⟩

/-- The values of `1`, of a constant and of a variable. -/
theorem value_basic (c : k) (i : σ) :
    IsRationalValue p (1 : FractionRing (MvPolynomial σ k)) 1 ∧
      IsRationalValue p (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (C c)) (algebraMap k L c) ∧
      IsRationalValue p (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) (p i) :=
  ⟨by simpa using value_polynomial (p := p) (1 : MvPolynomial σ k),
    by simpa using value_polynomial (p := p) (C c : MvPolynomial σ k),
    by simpa using value_polynomial (p := p) (X i : MvPolynomial σ k)⟩

/-- Values add and multiply. -/
theorem value_add_mul {x y : FractionRing (MvPolynomial σ k)} {z w : L}
    (h : IsRationalValue p x z) (h' : IsRationalValue p y w) :
    IsRationalValue p (x + y) (z + w) ∧ IsRationalValue p (x * y) (z * w) := by
  obtain ⟨A, B, hB, hx, hz⟩ := h
  obtain ⟨A', B', hB', hy, hw⟩ := h'
  refine ⟨⟨A * B' + A' * B, B * B', ?_, ?_, ?_⟩, ⟨A * A', B * B', ?_, ?_, ?_⟩⟩
  · simpa using mul_ne_zero hB hB'
  · simp only [map_add, map_mul, ← hx, ← hy]
    ring
  · simp only [map_add, map_mul, ← hz, ← hw]
    ring
  · simpa using mul_ne_zero hB hB'
  · simp only [map_mul, ← hx, ← hy]
    ring
  · simp only [map_mul, ← hz, ← hw]
    ring

/-- `x / y` at `(2, 3)`. -/
theorem value_quotient :
    IsRationalValue (k := ℚ) ![(2 : ℚ), 3]
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0) /
          algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 1)) (2 / 3) ∧
      ¬ IsRationalValue (k := ℚ) ![(2 : ℚ), 3]
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0) /
          algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 1)) (3 / 2) := by
  have hne : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 1) ≠
      0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 1)
  have h : IsRationalValue (k := ℚ) ![(2 : ℚ), 3]
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0) /
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 1)) (2 / 3) :=
    ⟨X 0, X 1, by simp, div_mul_cancel₀ _ hne, by simp⟩
  exact ⟨h, fun h' => by have := value_unique h h'; norm_num at this⟩

/-- The value does not depend on a common factor that vanishes at the point. -/
theorem value_cancel :
    IsRationalValue (k := ℚ) ![(1 : ℚ), 1]
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0 ^ 2 - X 1 ^ 2) /
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0 - X 1)) 2 := by
  have hne : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
      (X 0 - X 1) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => ?_
    have := congrArg (aeval ![(1 : ℚ), 0]) h
    simp at this
  refine ⟨X 0 + X 1, 1, by simp, ?_, by simp; norm_num⟩
  rw [map_one, mul_one, div_eq_iff hne, ← map_mul]
  congr 1
  ring

/-- Zero is a value: `x + y` has the value `0` at `(1, -1)`. -/
theorem value_zero :
    IsRationalValue (k := ℚ) ![(1 : ℚ), -1]
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0 + X 1)) 0 :=
  ⟨X 0 + X 1, 1, by simp, by simp, by simp⟩

/-- `1 / x` is not regular at `x = 0`. -/
theorem no_value_pole (z : ℚ) :
    ¬ IsRationalValue (k := ℚ) ![(0 : ℚ), 1]
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0))⁻¹ z := by
  rintro ⟨A, B, hB, hx, -⟩
  have hne : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X 0) ≠
      0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  rw [inv_mul_eq_iff_eq_mul₀ hne, ← map_mul] at hx
  have := congrArg (aeval ![(0 : ℚ), 1]) (IsFractionRing.injective _ _ hx)
  simp at this
  exact hB this

end MvPolynomial.RationalValueSanity
