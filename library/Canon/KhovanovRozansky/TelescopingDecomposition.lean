import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Identities

/-!
# The telescoping decomposition of the potential in six variables

For the third Reidemeister move Khovanov and Rozansky work over the polynomial ring
`R' = ℚ[x₁, …, x₆]` with the potential `w = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹`. Both
halves of `w` are symmetric, so `w = h(s₁, s₂, s₃) - h(s₄, s₅, s₆)` for the elementary symmetric
polynomials `s₁, s₂, s₃` of `x₁, x₂, x₃` and `s₄, s₅, s₆` of `x₄, x₅, x₆` and one polynomial `h`
in three variables. Replacing the arguments of `h` one at a time writes this difference as
`v₁ α₁ + v₂ α₂ + v₃ α₃` with `αᵢ = sᵢ - sᵢ₊₃`. This file collects the data of that decomposition;
the Koszul factorization built from the same polynomials is `KhovanovRozansky.upsilon`.

## Main definitions

* `KhovanovRozansky.telescopingDecomposition`: the data `s₁, …, s₆`, `h`, `α₁, α₂, α₃` and
  `v₁, v₂, v₃`.
* `KhovanovRozansky.telescopingDecomposition.s`, `KhovanovRozansky.telescopingDecomposition.h`,
  `KhovanovRozansky.telescopingDecomposition.alpha`, `KhovanovRozansky.telescopingDecomposition.v`:
  its four parts.
-/

namespace KhovanovRozansky

open MvPolynomial

/-- The data of the telescoping decomposition `w = v₁ α₁ + v₂ α₂ + v₃ α₃` of the potential
`w = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹` in the polynomial ring `ℚ[x₁, …, x₆]`, as a
quadruple `(s, h, α, v)`:

* `s` is the family `s₁, …, s₆`, where `s₁, s₂, s₃` are the elementary symmetric polynomials
  `x₁ + x₂ + x₃`, `x₁ x₂ + x₁ x₃ + x₂ x₃`, `x₁ x₂ x₃` and `s₄, s₅, s₆` are those of `x₄, x₅, x₆`;
* `h` is the polynomial in three variables with `h(s₁, s₂, s₃) = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹`, so that
  `w = h(s₁, s₂, s₃) - h(s₄, s₅, s₆)`;
* `α` is the family `α₁ = s₁ - s₄`, `α₂ = s₂ - s₅`, `α₃ = s₃ - s₆`;
* `v` is the family of the quotients `v₁` of `h(s₁, s₂, s₃) - h(s₄, s₂, s₃)` by `s₁ - s₄`, `v₂` of
  `h(s₄, s₂, s₃) - h(s₄, s₅, s₃)` by `s₂ - s₅` and `v₃` of `h(s₄, s₅, s₃) - h(s₄, s₅, s₆)` by
  `s₃ - s₆`, each of them a polynomial in `x₁, …, x₆`.

See more: khovanov-rozansky-matrix-factorizations-i p.65
See more: khovanov-rozansky-matrix-factorizations-i p.64
See more: khovanov-rozansky-matrix-factorizations-i p.65
Convention: `n = 0` is allowed, where the source has `n ≥ 1`, with the same formulas; `xᵢ` is `X (i - 1)`, indices `0, 1, …` stand for `1, 2, …`; `h` comes from Mathlib's fundamental theorem of symmetric polynomials, `vᵢ` is Mathlib's `Polynomial.evalSubFactor` in the argument of `h` that changes. -/
noncomputable def telescopingDecomposition (n : ℕ) :
    (Fin 6 → MvPolynomial (Fin 6) ℚ) × MvPolynomial (Fin 3) ℚ ×
      (Fin 3 → MvPolynomial (Fin 6) ℚ) × (Fin 3 → MvPolynomial (Fin 6) ℚ) :=
  let s : Fin 6 → MvPolynomial (Fin 6) ℚ :=
    ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
      X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5]
  let h : MvPolynomial (Fin 3) ℚ :=
    (esymmAlgEquiv (Fin 3) ℚ (Fintype.card_fin 3)).symm
      ⟨psum (Fin 3) ℚ (n + 1), psum_isSymmetric (Fin 3) ℚ (n + 1)⟩
  (s, h, ![s 0 - s 3, s 1 - s 4, s 2 - s 5],
    ![(Polynomial.evalSubFactor
        (aeval ![Polynomial.X, Polynomial.C (s 1), Polynomial.C (s 2)] h) (s 0) (s 3)).val,
      (Polynomial.evalSubFactor
        (aeval ![Polynomial.C (s 3), Polynomial.X, Polynomial.C (s 2)] h) (s 1) (s 4)).val,
      (Polynomial.evalSubFactor
        (aeval ![Polynomial.C (s 3), Polynomial.C (s 4), Polynomial.X] h) (s 2) (s 5)).val])

/-- The polynomials `s₁, …, s₆` of the telescoping decomposition: the elementary symmetric
polynomials of `x₁, x₂, x₃` and then those of `x₄, x₅, x₆`. -/
noncomputable def telescopingDecomposition.s (n : ℕ) : Fin 6 → MvPolynomial (Fin 6) ℚ :=
  (telescopingDecomposition n).1

/-- The polynomial `h` of the telescoping decomposition, in the three variables `y₁ = X 0`,
`y₂ = X 1`, `y₃ = X 2`. -/
noncomputable def telescopingDecomposition.h (n : ℕ) : MvPolynomial (Fin 3) ℚ :=
  (telescopingDecomposition n).2.1

/-- The polynomials `α₁, α₂, α₃` of the telescoping decomposition. -/
noncomputable def telescopingDecomposition.alpha (n : ℕ) : Fin 3 → MvPolynomial (Fin 6) ℚ :=
  (telescopingDecomposition n).2.2.1

/-- The polynomials `v₁, v₂, v₃` of the telescoping decomposition. -/
noncomputable def telescopingDecomposition.v (n : ℕ) : Fin 3 → MvPolynomial (Fin 6) ℚ :=
  (telescopingDecomposition n).2.2.2

end KhovanovRozansky
