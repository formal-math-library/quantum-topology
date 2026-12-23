import Canon.Algebra.Homology.MatrixFactorization.Graded
import Mathlib.RingTheory.TensorProduct.Finite

namespace AugmentationWidth

open MvPolynomial GradedMatrixFactorization
open scoped TensorProduct

/-- Evaluation of `ℚ[x₀, x₁]` at the point `(1, 0)`: a ring map to `ℚ` which kills `x₁` but not
`x₀`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
noncomputable def evalOneZero : MvPolynomial (Fin 2) ℚ →+* ℚ :=
  eval ![1, 0]

/-- The potential `w = x₀x₁` lies in the kernel of evaluation at `(1, 0)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem evalOneZero_w : evalOneZero (X 0 * X 1) = 0 := by
  simp [evalOneZero]

/-- The graded Koszul factorization `{x₀, x₁}` of `x₀x₁` over `ℚ[x₀, x₁]` with both variables of
degree `1` and `δ = 1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
noncomputable def koszulX₀X₁ :
    GradedMatrixFactorization.{0} (positiveGrading ℚ fun _ : Fin 2 => (1 : ℕ+)) 1
      (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) :=
  haveI := WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (σ := Fin 2)
    (w := fun _ : Fin 2 => (((1 : ℕ+) : ℕ) : ℤ))
  koszulPair (X 0) (X 1) (isWeightedHomogeneous_X ℚ _ 0) (isWeightedHomogeneous_X ℚ _ 1)
    (by norm_num)

/-- `{x₀, x₁}` has finite-dimensional cohomology along evaluation at `(1, 0)`: the property cutting
out `FiniteCohomologyCategory` for this `ε`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem koszulX₀X₁_hasFiniteDimensionalCohomology :
    HasFiniteDimensionalCohomology evalOneZero evalOneZero_w koszulX₀X₁ := by
  have key : ∀ C : TwoPeriodicComplex.{0} ℚ, Module.Finite ℚ C.X₀ → Module.Finite ℚ C.X₁ →
      Module.Finite ℚ (TwoPeriodicComplex.cohomology C) := fun _ _ _ => inferInstance
  let := evalOneZero.toAlgebra
  have f₀ : Module.Finite (MvPolynomial (Fin 2) ℚ) koszulX₀X₁.X₀ := Module.Finite.self _
  have f₁ : Module.Finite (MvPolynomial (Fin 2) ℚ) koszulX₀X₁.X₁ := Module.Finite.self _
  exact key _ (show Module.Finite ℚ (ℚ ⊗[MvPolynomial (Fin 2) ℚ] koszulX₀X₁.X₀) from inferInstance)
    (show Module.Finite ℚ (ℚ ⊗[MvPolynomial (Fin 2) ℚ] koszulX₀X₁.X₁) from inferInstance)

/-- Evaluation at `(1, 0)` is not the source's residue map: its kernel is not the kernel `(xᵢ)` of
`constantCoeff`, since `x₀` lies in the second and not in the first.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
theorem ker_evalOneZero_ne :
    RingHom.ker evalOneZero ≠ RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) :=
  fun h => by
    have h0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ RingHom.ker evalOneZero := by
      rw [h, RingHom.mem_ker, constantCoeff_X]
    rw [RingHom.mem_ker] at h0
    simp [evalOneZero] at h0

end AugmentationWidth
