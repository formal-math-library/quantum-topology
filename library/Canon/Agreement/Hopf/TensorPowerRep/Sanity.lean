/-
Tests for the standard identification of a second tensor power with a binary tensor product.
-/
import Canon.Agreement.Hopf.TensorPowerRep
import Canon.RepresentationTheory.QuantumGroup.RMatrix
import Canon.Topology.Knot.QuantumInvariant.BeadedRowEvaluation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests: the second tensor power
-/

namespace RefAgreement

open scoped TensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The factor at `0` becomes the left factor and the factor at `1` the right one. -/
theorem tensorSquareEquiv_tprod (v : Fin 2 → M) :
    tensorSquareEquiv R M (PiTensorProduct.tprod R v) = v 0 ⊗ₜ[R] v 1 := by
  have e : TensorPower.mulEquiv (PiTensorProduct.tprod R (fun _ : Fin 1 => v 0) ⊗ₜ[R]
      PiTensorProduct.tprod R (fun _ : Fin 1 => v 1)) = PiTensorProduct.tprod R v := by
    refine ((TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod R _ _)).trans ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [tensorSquareEquiv, LinearEquiv.trans_apply, ← e, LinearEquiv.symm_apply_apply,
    TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_apply_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- The inverse sends `x ⊗ y` to the pure tensor with factors `x`, `y` in this order. -/
theorem tensorSquareEquiv_symm_tmul (x y : M) :
    (tensorSquareEquiv R M).symm (x ⊗ₜ[R] y) = PiTensorProduct.tprod R ![x, y] := by
  rw [LinearEquiv.symm_apply_eq, tensorSquareEquiv_tprod]
  simp

/-- Exchanging the two indices corresponds to exchanging the two factors. -/
theorem tensorSquareEquiv_swap (v : Fin 2 → M) :
    tensorSquareEquiv R M
        (PiTensorProduct.reindex R (fun _ : Fin 2 => M) (Equiv.swap 0 1)
          (PiTensorProduct.tprod R v)) =
      TensorProduct.comm R M M (tensorSquareEquiv R M (PiTensorProduct.tprod R v)) := by
  rw [PiTensorProduct.reindex_tprod, tensorSquareEquiv_tprod, tensorSquareEquiv_tprod]
  simp

/-- Applying maps factor by factor corresponds to the tensor product of the maps. -/
theorem tensorSquareEquiv_map (f g : M →ₗ[R] M) (v : Fin 2 → M) :
    tensorSquareEquiv R M (PiTensorProduct.map ![f, g] (PiTensorProduct.tprod R v)) =
      TensorProduct.map f g (tensorSquareEquiv R M (PiTensorProduct.tprod R v)) := by
  rw [PiTensorProduct.map_tprod, tensorSquareEquiv_tprod, tensorSquareEquiv_tprod,
    TensorProduct.map_tmul]
  simp

/-- In the square of the plane the two orders of the basis vectors are told apart: the
coefficient of `e₀ ⊗ e₁` in the image of the pure tensor `e₀, e₁` is `1`, that of `e₁ ⊗ e₀`
is `0`. -/
theorem tensorSquareEquiv_plane :
    (((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2))).repr
        (tensorSquareEquiv ℚ (Fin 2 → ℚ)
          (PiTensorProduct.tprod ℚ ![Pi.single 0 1, Pi.single 1 1]))) (0, 1) = 1 ∧
      (((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2))).repr
        (tensorSquareEquiv ℚ (Fin 2 → ℚ)
          (PiTensorProduct.tprod ℚ ![Pi.single 0 1, Pi.single 1 1]))) (1, 0) = 0 := by
  rw [tensorSquareEquiv_tprod]
  simp [Module.Basis.tensorProduct_repr_tmul_apply]

/-- Over a commutative ring the map is the one used to evaluate beaded diagrams. -/
theorem tensorSquareEquiv_eq_powerTwoEquiv {k W : Type*} [CommRing k] [AddCommGroup W]
    [Module k W] : tensorSquareEquiv k W = BeadedDiagram.powerTwoEquiv k W := rfl

/-- Over a field it is inverse to the identification used for braid group representations. -/
theorem tensorSquareEquiv_symm_eq_tensorPower {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] : (tensorSquareEquiv F W).symm = TensorPower.tensorSquareEquiv := rfl

end RefAgreement
