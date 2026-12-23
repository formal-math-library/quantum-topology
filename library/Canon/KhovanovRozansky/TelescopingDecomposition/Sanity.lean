import Canon.KhovanovRozansky.TelescopingDecomposition
import Canon.KhovanovRozansky.Upsilon.Sanity
import Canon.Lemmas.KhovanovRozansky.TelescopingQuotient
import Canon.Lemmas.KhovanovRozansky.TelescopingIndependent

/-!
# Tests for the telescoping decomposition

The data are first compared with the helpers of the Koszul factorization `Υ`, where `h` is given by
Newton's recursion. The six polynomials `sᵢ` are compared with Mathlib's elementary symmetric
polynomials and are algebraically independent. The polynomial `h` is characterised by its value
at `s₁, s₂, s₃` and computed for
`n ≤ 3`. The `αᵢ` are written out, the `vᵢ` are characterised by their defining equations and
computed for `n ≤ 3`, and the sum of the `vᵢ αᵢ` is the potential, although other coefficients
have the same sum. The last section compares the data with the earlier definitions
`MvPolynomial.powerSumInElementary`, `KhovanovRozansky.esymmDifference` and
`KhovanovRozansky.powerSumQuotient`.
-/

namespace KhovanovRozansky

open MvPolynomial MatrixFactorization

/-! ### The polynomials `sᵢ` and `αᵢ` -/

/-- Value. The polynomials `s₁ = x₁ + x₂ + x₃`, `s₂ = x₁ x₂ + x₁ x₃ + x₂ x₃`, `s₃ = x₁ x₂ x₃`,
`s₄ = x₄ + x₅ + x₆`, `s₅ = x₄ x₅ + x₄ x₆ + x₅ x₆` and `s₆ = x₄ x₅ x₆`. -/
theorem telescopingDecomposition.s_eq (n : ℕ) :
    telescopingDecomposition.s n
      = ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
        X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5] :=
  rfl

/-- Property. `αᵢ = sᵢ - sᵢ₊₃`. -/
theorem telescopingDecomposition.alpha_eq_sub (n : ℕ) (i : Fin 3) :
    telescopingDecomposition.alpha n i
      = telescopingDecomposition.s n (Fin.castAdd 3 i)
        - telescopingDecomposition.s n (Fin.natAdd 3 i) := by
  fin_cases i <;> rfl

/-! ### Newton's recursion and the factorization `Υ` -/

/-- Link. The polynomial `h` is given by Newton's recursion for the power sum of exponent `n + 1`
in the elementary symmetric polynomials, the helper `KhovanovRozansky.upsilon.powerSum` of the
Koszul factorization `Υ`, which starts from `3`, `y₁` and `y₁² - 2 y₂`. -/
theorem telescopingDecomposition.h_eq_powerSum (n : ℕ) :
    telescopingDecomposition.h n = upsilon.powerSum (n + 1) (X 0) (X 1) (X 2) :=
  upsilon.esymmAlgEquiv_symm_psum (n + 1)

/-- Link. The polynomials `αᵢ` are those of the Koszul factorization `Υ`. -/
theorem telescopingDecomposition.alpha_eq_upsilon (n : ℕ) :
    telescopingDecomposition.alpha n = upsilon.alpha := by
  funext i
  rw [telescopingDecomposition.alpha_eq_sub, telescopingDecomposition.s_eq]
  fin_cases i <;> simp [upsilon.alpha, upsilon.esymm]

/-- Link. The polynomials `vᵢ` are those of the Koszul factorization `Υ`. -/
theorem telescopingDecomposition.v_eq_upsilon (n : ℕ) :
    telescopingDecomposition.v n = upsilon.v n :=
  (upsilon.v_eq_evalSubFactor n (telescopingDecomposition.s n)
    (telescopingDecomposition.s_eq n)).symm

/-! ### Mathlib's elementary symmetric polynomials -/

/-- Property. The polynomials `s₁, s₂, s₃` are Mathlib's elementary symmetric polynomials
`MvPolynomial.esymm` of three variables of the degrees `1`, `2`, `3`, taken in `x₁, x₂, x₃`, and
`s₄, s₅, s₆` are the same three polynomials taken in `x₄, x₅, x₆`. -/
theorem telescopingDecomposition.s_eq_rename_esymm (n : ℕ) (i : Fin 3) :
    telescopingDecomposition.s n (Fin.castAdd 3 i)
        = rename (Fin.castAdd 3) (MvPolynomial.esymm (Fin 3) ℚ ((i : ℕ) + 1))
      ∧ telescopingDecomposition.s n (Fin.natAdd 3 i)
        = rename (Fin.natAdd 3) (MvPolynomial.esymm (Fin 3) ℚ ((i : ℕ) + 1)) := by
  rw [← upsilon.esymm_eq i, telescopingDecomposition.s_eq]
  fin_cases i <;> simp [upsilon.esymm]

/-- Property. The polynomials `s₁, …, s₆` are algebraically independent over `ℚ`: the subalgebra
`R_s` of `ℚ[x₁, …, x₆]` that they generate is a polynomial ring in them. -/
theorem telescopingDecomposition.algebraicIndependent_s (n : ℕ) :
    AlgebraicIndependent ℚ (telescopingDecomposition.s n) :=
  algebraicIndependent_esymm_three_three

/-! ### The polynomial `h` -/

/-- Property. The value of `h` at three polynomials `c₁, c₂, c₃` in `x₁, …, x₆` is given by
Newton's recursion for the power sum of exponent `n + 1`, started from `3`, `c₁` and
`c₁² - 2 c₂`. -/
theorem telescopingDecomposition.aeval_h_eq (n : ℕ) (c : Fin 3 → MvPolynomial (Fin 6) ℚ) :
    aeval c (telescopingDecomposition.h n) = upsilon.powerSum (n + 1) (c 0) (c 1) (c 2) := by
  rw [telescopingDecomposition.h_eq_powerSum, upsilon.aeval_powerSum]

/-- Property. The defining property of `h`: `h(s₁, s₂, s₃) = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹`, and likewise
`h(s₄, s₅, s₆) = x₄ⁿ⁺¹ + x₅ⁿ⁺¹ + x₆ⁿ⁺¹`. -/
theorem telescopingDecomposition.aeval_h (n : ℕ) :
    aeval ![telescopingDecomposition.s n 0, telescopingDecomposition.s n 1,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
        = X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1)
      ∧ aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
          telescopingDecomposition.s n 5] (telescopingDecomposition.h n)
        = X 3 ^ (n + 1) + X 4 ^ (n + 1) + X 5 ^ (n + 1) := by
  rw [telescopingDecomposition.aeval_h_eq, telescopingDecomposition.aeval_h_eq,
    telescopingDecomposition.s_eq]
  exact ⟨upsilon.powerSum_esymm (n + 1) (X 0) (X 1) (X 2),
    upsilon.powerSum_esymm (n + 1) (X 3) (X 4) (X 5)⟩

/-- Property. The potential is `h(s₁, s₂, s₃) - h(s₄, s₅, s₆)`. -/
theorem telescopingDecomposition.aeval_h_sub_aeval_h (n : ℕ) :
    aeval ![telescopingDecomposition.s n 0, telescopingDecomposition.s n 1,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
        - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
          telescopingDecomposition.s n 5] (telescopingDecomposition.h n)
      = X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1)
        - X 5 ^ (n + 1) := by
  rw [(telescopingDecomposition.aeval_h n).1, (telescopingDecomposition.aeval_h n).2]
  ring

/-- Property. The polynomial `h` is the only polynomial in three variables whose value at
`s₁, s₂, s₃` is `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹`. -/
theorem telescopingDecomposition.h_unique (n : ℕ) (p : MvPolynomial (Fin 3) ℚ)
    (hp : aeval ![telescopingDecomposition.s n 0, telescopingDecomposition.s n 1,
        telescopingDecomposition.s n 2] p = X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1)) :
    p = telescopingDecomposition.h n := by
  rw [telescopingDecomposition.h_eq_powerSum]
  refine upsilon.powerSum_unique (n + 1) p ?_
  have e := congrArg (aeval (![X 0, X 1, X 2, 0, 0, 0] : Fin 6 → MvPolynomial (Fin 3) ℚ)) hp
  rw [comp_aeval_apply, telescopingDecomposition.s_eq] at e
  simp only [map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e
  rw [← e]
  congr 2
  funext i
  fin_cases i <;> simp [upsilon.esymm]

/-- Value. For `n = 0, 1, 2, 3` the polynomial `h` is `y₁`, `y₁² - 2 y₂`,
`y₁³ - 3 y₁ y₂ + 3 y₃` and `y₁⁴ - 4 y₁² y₂ + 2 y₂² + 4 y₁ y₃`. -/
theorem telescopingDecomposition.h_small :
    telescopingDecomposition.h 0 = X 0 ∧ telescopingDecomposition.h 1 = X 0 ^ 2 - 2 * X 1
      ∧ telescopingDecomposition.h 2 = X 0 ^ 3 - 3 * X 0 * X 1 + 3 * X 2
      ∧ telescopingDecomposition.h 3 = X 0 ^ 4 - 4 * X 0 ^ 2 * X 1 + 2 * X 1 ^ 2 + 4 * X 0 * X 2 := by
  simp only [telescopingDecomposition.h_eq_powerSum]
  exact upsilon.powerSum_small (X 0) (X 1) (X 2)

/-! ### The polynomials `αᵢ` -/

/-- Value. The polynomials `α₁ = x₁ + x₂ + x₃ - x₄ - x₅ - x₆`,
`α₂ = x₁ x₂ + x₁ x₃ + x₂ x₃ - x₄ x₅ - x₄ x₆ - x₅ x₆` and `α₃ = x₁ x₂ x₃ - x₄ x₅ x₆`. -/
theorem telescopingDecomposition.alpha_eq (n : ℕ) :
    telescopingDecomposition.alpha n
      = ![X 0 + X 1 + X 2 - X 3 - X 4 - X 5,
        X 0 * X 1 + X 0 * X 2 + X 1 * X 2 - X 3 * X 4 - X 3 * X 5 - X 4 * X 5,
        X 0 * X 1 * X 2 - X 3 * X 4 * X 5] := by
  rw [telescopingDecomposition.alpha_eq_upsilon]
  funext i
  fin_cases i
  · exact upsilon.alpha_eq.1
  · exact upsilon.alpha_eq.2.1
  · exact upsilon.alpha_eq.2.2

/-- Property. None of the polynomials `αᵢ` is zero, so that the quotients `vᵢ` are determined. -/
theorem telescopingDecomposition.alpha_ne_zero (n : ℕ) (i : Fin 3) :
    telescopingDecomposition.alpha n i ≠ 0 := by
  rw [telescopingDecomposition.alpha_eq_upsilon]
  exact upsilon.alpha_ne_zero i

/-- Property. With the degree `2` of each variable, `αᵢ` is homogeneous of degree `2 i` and `vᵢ`
of degree `2 (n + 1 - i)`; the index `i` of the source is `i + 1` here. -/
theorem telescopingDecomposition.hasDegree (n : ℕ) (i : Fin 3) :
    HasDegree (telescopingDecomposition.alpha n i) (2 * ((i : ℤ) + 1))
      ∧ HasDegree (telescopingDecomposition.v n i) (2 * ((n : ℤ) + 1 - ((i : ℤ) + 1))) := by
  rw [telescopingDecomposition.alpha_eq_upsilon, telescopingDecomposition.v_eq_upsilon]
  exact ⟨(upsilon.hasDegree_alpha n i).congr (by ring), (upsilon.hasDegree_v n i).congr (by ring)⟩

/-! ### The polynomials `vᵢ` -/

/-- Property. The defining equations of the quotients: `v₁ (s₁ - s₄) = h(s₁, s₂, s₃) -
h(s₄, s₂, s₃)`, `v₂ (s₂ - s₅) = h(s₄, s₂, s₃) - h(s₄, s₅, s₃)` and
`v₃ (s₃ - s₆) = h(s₄, s₅, s₃) - h(s₄, s₅, s₆)`. -/
theorem telescopingDecomposition.v_mul_sub (n : ℕ) :
    telescopingDecomposition.v n 0 * (telescopingDecomposition.s n 0 - telescopingDecomposition.s n 3)
        = aeval ![telescopingDecomposition.s n 0, telescopingDecomposition.s n 1,
            telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
          - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 1,
            telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
      ∧ telescopingDecomposition.v n 1
          * (telescopingDecomposition.s n 1 - telescopingDecomposition.s n 4)
        = aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 1,
            telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
          - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
            telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
      ∧ telescopingDecomposition.v n 2
          * (telescopingDecomposition.s n 2 - telescopingDecomposition.s n 5)
        = aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
            telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
          - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
            telescopingDecomposition.s n 5] (telescopingDecomposition.h n) := by
  simp only [telescopingDecomposition.aeval_h_eq, telescopingDecomposition.v_eq_upsilon]
  exact upsilon.v_mul_sub n (telescopingDecomposition.s n) (telescopingDecomposition.s_eq n)

/-- Property. The quotients are determined by their defining equations: polynomials
`u₁, u₂, u₃` that satisfy the three equations of `v₁, v₂, v₃` are `v₁, v₂, v₃`. -/
theorem telescopingDecomposition.v_unique (n : ℕ) (u : Fin 3 → MvPolynomial (Fin 6) ℚ)
    (h0 : u 0 * (telescopingDecomposition.s n 0 - telescopingDecomposition.s n 3)
      = aeval ![telescopingDecomposition.s n 0, telescopingDecomposition.s n 1,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
        - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 1,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n))
    (h1 : u 1 * (telescopingDecomposition.s n 1 - telescopingDecomposition.s n 4)
      = aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 1,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
        - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n))
    (h2 : u 2 * (telescopingDecomposition.s n 2 - telescopingDecomposition.s n 5)
      = aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
          telescopingDecomposition.s n 2] (telescopingDecomposition.h n)
        - aeval ![telescopingDecomposition.s n 3, telescopingDecomposition.s n 4,
          telescopingDecomposition.s n 5] (telescopingDecomposition.h n)) :
    u = telescopingDecomposition.v n := by
  obtain ⟨e0, e1, e2⟩ := telescopingDecomposition.v_mul_sub n
  have a0 := telescopingDecomposition.alpha_eq_sub n 0
  have a1 := telescopingDecomposition.alpha_eq_sub n 1
  have a2 := telescopingDecomposition.alpha_eq_sub n 2
  funext i
  fin_cases i
  · exact mul_right_cancel₀ (telescopingDecomposition.alpha_ne_zero n 0)
      (by rw [a0]; exact h0.trans e0.symm)
  · exact mul_right_cancel₀ (telescopingDecomposition.alpha_ne_zero n 1)
      (by rw [a1]; exact h1.trans e1.symm)
  · exact mul_right_cancel₀ (telescopingDecomposition.alpha_ne_zero n 2)
      (by rw [a2]; exact h2.trans e2.symm)

/-- Property. The telescoping decomposition: `v₁ α₁ + v₂ α₂ + v₃ α₃` is the potential
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹`. -/
theorem telescopingDecomposition.sum_v_mul_alpha (n : ℕ) :
    ∑ i, telescopingDecomposition.v n i * telescopingDecomposition.alpha n i
      = X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1)
        - X 5 ^ (n + 1) := by
  rw [telescopingDecomposition.alpha_eq_upsilon, telescopingDecomposition.v_eq_upsilon]
  exact upsilon.sum_v_mul_alpha n

/-- Value. For `n = 0`, where `h = y₁`: `v₁ = 1`, `v₂ = 0` and `v₃ = 0`. -/
theorem telescopingDecomposition.v_zero : telescopingDecomposition.v 0 = ![1, 0, 0] := by
  refine (telescopingDecomposition.v_unique 0 _ ?_ ?_ ?_).symm <;>
    simp [-aeval_eq_bind₁, telescopingDecomposition.aeval_h_eq, upsilon.powerSum]

/-- Value. For `n = 1`, where `h = y₁² - 2 y₂`: `v₁ = s₁ + s₄`, `v₂ = -2` and `v₃ = 0`. -/
theorem telescopingDecomposition.v_one :
    telescopingDecomposition.v 1
      = ![telescopingDecomposition.s 1 0 + telescopingDecomposition.s 1 3, -2, 0] := by
  refine (telescopingDecomposition.v_unique 1 _ ?_ ?_ ?_).symm <;>
    simp [-aeval_eq_bind₁, telescopingDecomposition.aeval_h_eq, upsilon.powerSum] <;> ring

/-- Value. For `n = 2`, where `h = y₁³ - 3 y₁ y₂ + 3 y₃`: `v₁ = s₁² + s₁ s₄ + s₄² - 3 s₂`,
`v₂ = -3 s₄` and `v₃ = 3`. -/
theorem telescopingDecomposition.v_two :
    telescopingDecomposition.v 2
      = ![telescopingDecomposition.s 2 0 ^ 2
            + telescopingDecomposition.s 2 0 * telescopingDecomposition.s 2 3
            + telescopingDecomposition.s 2 3 ^ 2 - 3 * telescopingDecomposition.s 2 1,
          -3 * telescopingDecomposition.s 2 3, 3] := by
  refine (telescopingDecomposition.v_unique 2 _ ?_ ?_ ?_).symm <;>
    simp [-aeval_eq_bind₁, telescopingDecomposition.aeval_h_eq, upsilon.powerSum] <;> ring

/-- Value. For `n = 3`, where `h = y₁⁴ - 4 y₁² y₂ + 2 y₂² + 4 y₁ y₃`:
`v₁ = s₁³ + s₁² s₄ + s₁ s₄² + s₄³ - 4 (s₁ + s₄) s₂ + 4 s₃`, `v₂ = -4 s₄² + 2 (s₂ + s₅)` and
`v₃ = 4 s₄`. -/
theorem telescopingDecomposition.v_three :
    telescopingDecomposition.v 3
      = ![telescopingDecomposition.s 3 0 ^ 3
            + telescopingDecomposition.s 3 0 ^ 2 * telescopingDecomposition.s 3 3
            + telescopingDecomposition.s 3 0 * telescopingDecomposition.s 3 3 ^ 2
            + telescopingDecomposition.s 3 3 ^ 3
            - 4 * (telescopingDecomposition.s 3 0 + telescopingDecomposition.s 3 3)
              * telescopingDecomposition.s 3 1
            + 4 * telescopingDecomposition.s 3 2,
          -4 * telescopingDecomposition.s 3 3 ^ 2
            + 2 * (telescopingDecomposition.s 3 1 + telescopingDecomposition.s 3 4),
          4 * telescopingDecomposition.s 3 3] := by
  refine (telescopingDecomposition.v_unique 3 _ ?_ ?_ ?_).symm <;>
    simp [-aeval_eq_bind₁, telescopingDecomposition.aeval_h_eq, upsilon.powerSum] <;> ring

/-- Non-example. The order of the telescoping matters: for `n = 2` the polynomial `v₂` is not
`-3 s₁`, the quotient of `h(s₁, s₂, s₆) - h(s₁, s₅, s₆)` by `s₂ - s₅` that a telescoping sum in
the opposite order would use. -/
theorem telescopingDecomposition.v_two_one_ne :
    telescopingDecomposition.v 2 1 ≠ -3 * telescopingDecomposition.s 2 0 := by
  rw [telescopingDecomposition.v_two, telescopingDecomposition.s_eq]
  intro e
  have e' := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) e
  simp at e'

/-- Non-example. Coefficients `u₁, u₂, u₃` with `u₁ α₁ + u₂ α₂ + u₃ α₃` equal to the potential
need not be `v₁, v₂, v₃`: the polynomials `v₁ + α₂`, `v₂ - α₁`, `v₃` are other such
coefficients. -/
theorem telescopingDecomposition.exists_ne_v (n : ℕ) :
    ∃ u : Fin 3 → MvPolynomial (Fin 6) ℚ, u ≠ telescopingDecomposition.v n
      ∧ ∑ i, u i * telescopingDecomposition.alpha n i
        = X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1)
          - X 5 ^ (n + 1) := by
  refine ⟨![telescopingDecomposition.v n 0 + telescopingDecomposition.alpha n 1,
    telescopingDecomposition.v n 1 - telescopingDecomposition.alpha n 0,
    telescopingDecomposition.v n 2], ?_, ?_⟩
  · intro e
    have e0 := congrFun e 0
    simp only [Matrix.cons_val_zero, add_eq_left] at e0
    exact telescopingDecomposition.alpha_ne_zero n 1 e0
  · rw [← telescopingDecomposition.sum_v_mul_alpha n, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Property. The polynomials `sᵢ`, `αᵢ` and `vᵢ` do not change when `x₁` is exchanged with `x₃`
and `x₄` with `x₆`. -/
theorem telescopingDecomposition.rename_swap (n : ℕ) :
    (∀ j, rename ![2, 1, 0, 5, 4, 3] (telescopingDecomposition.s n j)
        = telescopingDecomposition.s n j)
      ∧ (∀ i, rename ![2, 1, 0, 5, 4, 3] (telescopingDecomposition.alpha n i)
        = telescopingDecomposition.alpha n i)
      ∧ ∀ i, rename ![2, 1, 0, 5, 4, 3] (telescopingDecomposition.v n i)
        = telescopingDecomposition.v n i := by
  rw [telescopingDecomposition.alpha_eq_upsilon, telescopingDecomposition.v_eq_upsilon]
  refine ⟨fun j => ?_, fun i => (upsilon.rename_swap n i).1, fun i => (upsilon.rename_swap n i).2⟩
  rw [telescopingDecomposition.s_eq]
  fin_cases j <;> simp <;> ring

/-! ### The earlier definitions -/

/-- Link. The polynomial `h` is the polynomial `MvPolynomial.powerSumInElementary` of the earlier
part of the library. -/
theorem telescopingDecomposition.h_eq_powerSumInElementary (n : ℕ) :
    telescopingDecomposition.h n = powerSumInElementary ℚ 3 n :=
  (telescopingDecomposition.h_eq_powerSum n).trans (upsilon.powerSumInElementary_eq n).symm

/-- Link. The polynomials `αᵢ` are the polynomials `KhovanovRozansky.esymmDifference` of the
earlier part of the library. -/
theorem telescopingDecomposition.alpha_eq_esymmDifference (n : ℕ) (i : Fin 3) :
    telescopingDecomposition.alpha n i = esymmDifference ℚ i := by
  rw [telescopingDecomposition.alpha_eq_upsilon]
  exact upsilon.alpha_eq_esymmDifference i

/-- Link. The polynomials `vᵢ` are the polynomials `KhovanovRozansky.powerSumQuotient` of the
earlier part of the library. -/
theorem telescopingDecomposition.v_eq_powerSumQuotient (n : ℕ) (i : Fin 3) :
    telescopingDecomposition.v n i = powerSumQuotient ℚ n i := by
  rw [telescopingDecomposition.v_eq_upsilon]
  exact upsilon.v_eq_powerSumQuotient n i

end KhovanovRozansky
