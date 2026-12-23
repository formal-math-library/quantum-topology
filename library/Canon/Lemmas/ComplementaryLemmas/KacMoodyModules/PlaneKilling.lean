/-
The Killing form of the Lie algebra of `GL₂`.
-/
import Canon.Lemmas.ComplementaryLemmas.ComoduleDerivative
import Mathlib.Algebra.Lie.Killing

/-!
# The Killing form of the Lie algebra of `GL₂`

The Lie algebra of `GL₂` acts faithfully on the plane, and its Killing form is not zero.

## Main results

* `ComplementaryLemmas.ComoduleDerivative.eq_zero_of_lieAction_plane`
* `ComplementaryLemmas.ComoduleDerivative.killingForm_matrixTangent_ne_zero`
-/

noncomputable section

open HopfAlgebra HopfPoint HopfPoint.GLTwo LieAlgebra TensorProduct

namespace ComplementaryLemmas.ComoduleDerivative

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k]

/-- The Lie algebra of `GL₂` acts faithfully on the plane. -/
theorem eq_zero_of_lieAction_plane {ξ : PointDerivation k (GLTwo k)}
    (h : (planeComodule k).lieAction ξ = 0) : ξ = 0 := by
  have hx (i j : Fin 2) : PointDerivation.toForm k _ ξ (x i j) = 0 := by
    have h1 := congrFun (LinearMap.congr_fun h (Pi.basisFun k (Fin 2) j)) i
    rw [RightComodule.lieAction_apply, RightComodule.convAction_apply] at h1
    change TensorProduct.rid k (Fin 2 → k) ((PointDerivation.toForm k _ ξ).lTensor (Fin 2 → k)
      ((Pi.basisFun k (Fin 2)).constr k _ (Pi.basisFun k (Fin 2) j))) i = 0 at h1
    simp only [Module.Basis.constr_basis, map_sum, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul] at h1
    fin_cases i <;> simpa using h1
  have hp (p : MvPolynomial (Fin 2 × Fin 2) k) :
      PointDerivation.toForm k (GLTwo k) ξ (algebraMap _ _ p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, PointDerivation.toForm_mul, hp, zero_mul, add_zero]
      exact mul_eq_zero_of_right _ (hx i.1 i.2)
  refine PointDerivation.ext fun z ↦ ?_
  obtain ⟨⟨p, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (det k)) z
  have h1 := hp p
  rw [← hz, PointDerivation.toForm_mul, hp, mul_zero, zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_right
    ((IsLocalization.map_units (GLTwo k) s).map (Bialgebra.counitAlgHom k (GLTwo k))).ne_zero

/-- For an idempotent `e` the square of `ad e` is idempotent. -/
theorem lie_lie_of_isIdempotentElem {A : Type*} [Ring A] {e : A} (he : e * e = e) (a : A) :
    ⁅e, ⁅e, ⁅e, ⁅e, a⁆⁆⁆⁆ = ⁅e, ⁅e, a⁆⁆ := by
  have h (b : A) : e * (e * b) = e * b := by rw [← mul_assoc, he]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, h, he]
  abel

/-- `GL₂` is of finite type. -/
theorem finiteType_GLTwo : Algebra.FiniteType k (GLTwo k) :=
  have : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) :=
    IsLocalization.Away.finitePresentation (GLTwo.det k)
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 2 × Fin 2) k))
    inferInstance

attribute [local instance] finiteType_GLTwo

/-- The Killing form of the Lie algebra of `GL₂` is not zero at `diag(1, 0)`. -/
theorem killingForm_matrixTangent_ne_zero [CharZero k] :
    killingForm k (PointDerivation k (GLTwo k)) (matrixTangent k !![1, 0; 0, 0])
      (matrixTangent k !![1, 0; 0, 0]) ≠ 0 := fun h ↦ by
  let L := (planeComodule k).lieAction
  let D : Module.End k (PointDerivation k (GLTwo k)) := ad k _ (matrixTangent k !![1, 0; 0, 0])
  have hL (a : Matrix (Fin 2) (Fin 2) k) : L (matrixTangent k a) = Matrix.mulVecLin a :=
    LinearMap.ext fun v ↦ lieAction_plane k a v
  have hD (η : PointDerivation k (GLTwo k)) :
      L (D η) = ⁅Matrix.mulVecLin !![(1 : k), 0; 0, 0], L η⁆ := by
    rw [← hL, ← L.map_lie]
    rfl
  have he : Matrix.mulVecLin !![(1 : k), 0; 0, 0] * Matrix.mulVecLin !![(1 : k), 0; 0, 0] =
      Matrix.mulVecLin !![(1 : k), 0; 0, 0] := by
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]
    refine congrArg Matrix.mulVecLin (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp
  have hi (η) : (D * D * (D * D)) η = (D * D) η :=
    sub_eq_zero.1 <| eq_zero_of_lieAction_plane <| by
      rw [map_sub, sub_eq_zero]
      simp only [Module.End.mul_apply]
      change L _ = L _
      simp only [hD, lie_lie_of_isIdempotentElem he]
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (LinearMap.ext hi) h
  have h1 := congrArg L (LinearMap.congr_fun h0 (matrixTangent k !![0, 1; 0, 0]))
  rw [Module.End.mul_apply, hD, hD, hL] at h1
  simpa [Ring.lie_def, Matrix.vecHead, Matrix.vecTail] using
    congrFun (LinearMap.congr_fun h1 ![0, 1]) 0

end ComplementaryLemmas.ComoduleDerivative
