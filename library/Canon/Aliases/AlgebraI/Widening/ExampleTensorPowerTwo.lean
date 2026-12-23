import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

namespace Aliases.AlgebraI.TensorPowerTwo

open scoped TensorProduct

/-- The second tensor power `⨂[R]^2 A` (the tensor product of `A` with itself over the
index set `Fin 2`) is `R`-linearly equivalent to `A ⊗[R] A`. The equivalence carries the pure
tensor `tprod R ![a, b]` to `a ⊗ₜ b`. It is built from Mathlib's `TensorPower.mulEquiv` for
`1 + 1 = 2` factors and the identification of a one-factor tensor power with its factor.
Catalogue: qt-not-tensor-power-notation-a-n. -/
theorem tensorPower_two_equiv_tensorProduct {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] :
    ∃ e : (⨂[R]^2 A) ≃ₗ[R] A ⊗[R] A,
      ∀ a b : A, e (PiTensorProduct.tprod R ![a, b]) = a ⊗ₜ[R] b := by
  refine ⟨(TensorPower.mulEquiv (R := R) (M := A) (n := 1) (m := 1)).symm.trans
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv 0)
      (PiTensorProduct.subsingletonEquiv 0)), fun a b => ?_⟩
  have happ : Fin.append ![a] ![b] = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  have h : TensorPower.mulEquiv (R := R) (M := A) (n := 1) (m := 1)
      (PiTensorProduct.tprod R ![a] ⊗ₜ[R] PiTensorProduct.tprod R ![b]) =
        PiTensorProduct.tprod R ![a, b] := by
    rw [← happ]
    exact (TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod R ![a] ![b])
  rw [LinearEquiv.trans_apply, ← h, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- Over `ℚ`, the second tensor power of the plane `Fin 2 → ℚ` has dimension `4 = 2 * 2`.
Catalogue: qt-not-tensor-power-notation-a-n. -/
theorem finrank_tensorPower_two_plane : Module.finrank ℚ (⨂[ℚ]^2 (Fin 2 → ℚ)) = 4 := by
  obtain ⟨e, -⟩ := tensorPower_two_equiv_tensorProduct (R := ℚ) (A := Fin 2 → ℚ)
  rw [e.finrank_eq, Module.finrank_tensorProduct, Module.finrank_fin_fun]

end Aliases.AlgebraI.TensorPowerTwo
