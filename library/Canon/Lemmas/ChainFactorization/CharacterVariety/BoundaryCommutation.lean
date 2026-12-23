/-
The boundary matrix between the R-matrices.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation

/-!
# The boundary matrix between the R-matrices

The moment map equation says that the boundary matrix between the R-matrices, `R₂₁ M_V R` on
`V ⊗ W`, commutes with the matrices of the loops on `W`.

## Main results

* `ChainFactorization.commute_rightFactor_loopMatrix`: this commutation, over every algebra map of
  the moduli algebra.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {B : Type*} [Ring B] [Algebra ℂ B]

/-- The matrices of a loop commute with the boundary matrices between the R-matrices. -/
theorem commute_rightFactor_loopMatrix (π : moduliAlgebra D g →ₐ[ℂ] B)
    (V W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g) :
    Commute (rightFactor V.obj.V (Algebra.TensorProduct.map (AlgHom.id ℂ _) π
      (loopMatrix D g l W))) (rMatrixOp D V W ⊗ₜ 1 * leftFactor W.obj.V
        (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V)) *
          rMatrix D V W ⊗ₜ 1) := by
  have h1 := (SemiconjBy.units_inv_symm_left (Units.mk_semiconjBy (rOpUnit D V W)⁻¹
    (rightFactor V.obj.V (loopMatrix D g l W)))).mul_left (momentMatrix_mul_loopMatrix D V W l)
  have h2 := (h1.mul_left (Units.mk_semiconjBy (rUnit D V W) _)).map
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) π)
  have h3 : Algebra.TensorProduct.map (AlgHom.id ℂ _) π (rOpUnit D V W)⁻¹⁻¹.val =
      rMatrixOp D V W ⊗ₜ 1 := congrArg (rMatrixOp D V W ⊗ₜ[ℂ] ·) (map_one π)
  have h4 : Algebra.TensorProduct.map (AlgHom.id ℂ _) π (rUnit D V W).val =
      rMatrix D V W ⊗ₜ 1 := congrArg (rMatrix D V W ⊗ₜ[ℂ] ·) (map_one π)
  rw [map_mul, map_mul, h3, h4, map_leftFactor, map_rightFactor] at h2
  exact Commute.symm h2

end ChainFactorization

end
