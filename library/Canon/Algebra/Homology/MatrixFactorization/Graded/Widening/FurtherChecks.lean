import Canon.Algebra.Homology.MatrixFactorization.Graded
import Canon.Algebra.Homology.MatrixFactorization.Graded.Sanity

universe v u

namespace GradedMatrixFactorization

open MvPolynomial

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w : R}

/-- The differentials of the cohomological shift `M⟨1⟩` are those of `M`, swapped and negated:
`d⁰_{M⟨1⟩} = -d¹_M` and `d¹_{M⟨1⟩} = -d⁰_M` (`d_{M⟨1⟩} = -d_M`, p. 19).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose);
§5 (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_obj_d_due (M : GradedMatrixFactorization.{v} 𝒜 δ w) :
    (parityShift.obj M).d₀ = (-M.d₁ : M.X₁ →ₗ[R] M.X₀) ∧
      (parityShift.obj M).d₁ = (-M.d₀ : M.X₀ →ₗ[R] M.X₁) :=
  ⟨rfl, rfl⟩

/-- At the `sl(2)` factorization `{x, x}` over `ℚ[x]` the shifted differential `d¹` of `{x, x}⟨1⟩`
sends `1` to `-x`: the sign of `M⟨1⟩` is seen at a concrete object.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose);
§5 (pp. 45-46, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem sl2KoszulXX_parityShift_d₁_one :
    (parityShift.obj sl2KoszulXX).d₁ (1 : MvPolynomial (Fin 1) ℚ) = -X 0 := by
  show -((X 0 : MvPolynomial (Fin 1) ℚ) * 1) = -X 0
  rw [mul_one]

end GradedMatrixFactorization
