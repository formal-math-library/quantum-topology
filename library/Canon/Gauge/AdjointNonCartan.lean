/-
The non-Cartan part of the adjoint representation of a flat `SU(2)`-connection with diagonal
holonomy.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Complex.Basic

/-!
# The non-Cartan part of the adjoint representation of `SU(2)`

The group `SU(2)` acts on its complexified Lie algebra `sl(2, ℂ)`, the complex `2 × 2` matrices
of trace zero, by the adjoint action `X ↦ s X s⁻¹`.  Under the diagonal torus, the matrices
`diag(u, u⁻¹)` with `|u| = 1`, the Lie algebra splits into the diagonal matrices, the Cartan
part, which the torus fixes, and the span of the matrix units `E = e₀₁` and `F = e₁₀`, the
non-Cartan part, which `diag(u, u⁻¹)` maps to itself.  A flat `SU(2)`-connection whose
holonomies are diagonal therefore acts on the non-Cartan part through its holonomy.

## Main definitions

* `Gauge.adjointNonCartan σ hσ`: for the holonomy `σ` of a flat `SU(2)`-connection with diagonal
  values, the representation of the fundamental group on the non-Cartan part, by matrices in the
  basis `E`, `F`.
-/

namespace Gauge

/-- The matrix units `E = e₀₁` and `F = e₁₀`, in this order: the basis of the non-Cartan part of
`sl(2, ℂ)`, the matrices whose diagonal is zero. -/
def nonCartanBasis : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.single 0 1 1, Matrix.single 1 0 1]

/-- The coefficients of `E = e₀₁` and of `F = e₁₀` in a `2 × 2` matrix: its entries at `(0, 1)`
and at `(1, 0)`. -/
def nonCartanCoord (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  ![X 0 1, X 1 0]

/-- The **non-Cartan part of the adjoint representation** of a flat `SU(2)`-connection, given by
its holonomy `σ`, a homomorphism from the fundamental group to `SU(2)`, all of whose values are
diagonal matrices.  An element `s` of `SU(2)` acts on the complex `2 × 2` matrices by the adjoint
action `X ↦ s X s⁻¹`, and a diagonal `s` maps the span of `E = e₀₁` and `F = e₁₀` to itself.  The
representation sends the class `γ` of a loop to the matrix of `X ↦ σ(γ) X σ(γ)⁻¹` on this span
in the basis `E`, `F`: its entry `(i, j)` is the coefficient of the `i`-th basis vector in the
image of the `j`-th.

See more: standard textbooks
Convention: the non-Cartan part of `sl(2, ℂ)` has the basis `E = e₀₁`, `F = e₁₀`, in this order; the Cartan part is the diagonal. -/
noncomputable def adjointNonCartan {X : Type*} [TopologicalSpace X] {x₀ : X}
    (σ : FundamentalGroup X x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hσ : ∀ γ, (σ γ : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) :
    FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  MonoidHom.toHomUnits
    { toFun := fun γ => Matrix.of fun i j =>
        nonCartanCoord ((σ γ : Matrix (Fin 2) (Fin 2) ℂ) * nonCartanBasis j *
          ((σ γ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ)) i
      map_one' := by
        rw [map_one]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [nonCartanCoord, nonCartanBasis]
      map_mul' := fun γ γ' => by
        have h1 := hσ γ
        have h2 := hσ γ'
        have h3 : (((σ γ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ).IsDiag := h1.conjTranspose
        have h4 : (((σ γ')⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ).IsDiag := h2.conjTranspose
        rw [map_mul, mul_inv_rev]
        simp only [Submonoid.coe_mul]
        rw [← h1.diagonal_diag, ← h2.diagonal_diag, ← h3.diagonal_diag, ← h4.diagonal_diag]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [nonCartanCoord, nonCartanBasis, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.diagonal_apply] <;> ring }

end Gauge
