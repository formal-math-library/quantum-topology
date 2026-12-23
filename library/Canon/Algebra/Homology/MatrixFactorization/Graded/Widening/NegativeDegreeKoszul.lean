import Canon.Algebra.Homology.MatrixFactorization.Graded

namespace KoszulPairWidth

open MvPolynomial GradedMatrixFactorization

/-- The grading of `ℚ[x₀]` with `deg x₀ = -1`: the degree-`n` piece is the span of the monomial
`x₀^{-n}` for `n ≤ 0` and is `0` for `n > 0` (Mathlib's weighted homogeneous submodules for the
weight `-1`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
abbrev negativeGrading : ℤ → Submodule ℚ (MvPolynomial (Fin 1) ℚ) :=
  weightedHomogeneousSubmodule ℚ fun _ => (-1 : ℤ)

/-- The generator `x₀` is homogeneous of degree `-1` for `negativeGrading`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
theorem X_mem_negativeGrading : (X 0 : MvPolynomial (Fin 1) ℚ) ∈ negativeGrading (-1) :=
  isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (-1 : ℤ)) 0

/-- The graded Koszul factorization `{x₀, x₀}` of `x₀²` over `ℚ[x₀]` with `deg x₀ = -1` and
`δ = -1` (`p = q = -1`, `p + q = 2δ`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
noncomputable def negativeKoszulXX :
    GradedMatrixFactorization.{0} negativeGrading (-1) (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) :=
  koszulPair (X 0) (X 0) X_mem_negativeGrading X_mem_negativeGrading (by norm_num)

/-- `{x₀, x₀}` with `δ = -1`: `d⁰` sends `1` to `x₀`, and the basis vector of `M¹` sits in degree
`δ - p = -1 - (-1) = 0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
theorem negativeKoszulXX_d₀_one_and_deg₁ :
    negativeKoszulXX.d₀ (1 : MvPolynomial (Fin 1) ℚ) = (X 0 : MvPolynomial (Fin 1) ℚ) ∧
      negativeKoszulXX.deg₁ PUnit.unit = 0 :=
  ⟨show (X 0 : MvPolynomial (Fin 1) ℚ) * 1 = X 0 from mul_one _,
    show (-1 : ℤ) - -1 = 0 by norm_num⟩

/-- The degree `δ = -1` of the differential is not the source's `δ = n + 1` for any natural `n`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
theorem delta_ne_succ : ¬ ∃ n : ℕ, (-1 : ℤ) = n + 1 := by
  rintro ⟨n, h⟩
  omega

/-- The grading with `deg x₀ = -1` is none of the source's positive gradings `positiveGrading ℚ wt`
(`wt : Fin 1 → ℕ+`): there `x₀` has positive degree `wt 0`, here degree `-1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
theorem negativeGrading_ne_positiveGrading (wt : Fin 1 → ℕ+) :
    negativeGrading ≠ positiveGrading ℚ wt := fun h => by
  have h1 : (X 0 : MvPolynomial (Fin 1) ℚ) ∈ positiveGrading ℚ wt (-1) := by
    rw [← h]
    exact X_mem_negativeGrading
  have e := IsWeightedHomogeneous.inj_right (X_ne_zero 0)
    (isWeightedHomogeneous_X ℚ (fun i => ((wt i : ℕ) : ℤ)) 0) h1
  have := (wt 0).pos
  omega

end KoszulPairWidth
