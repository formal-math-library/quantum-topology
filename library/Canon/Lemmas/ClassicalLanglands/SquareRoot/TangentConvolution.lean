import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent

/-!
# The adjoint action in the convolution algebra

Points and tangent vectors with values in an algebra are linear maps, and the adjoint action of a
point is the conjugation by it for the convolution product.

## Main results

* `HopfAlgebra.toConv_tangentAdjoint_mul`
-/

open WithConv
open scoped TensorProduct

namespace HopfAlgebra

/-- The adjoint action on tangent vectors is conjugation in the convolution algebra. -/
theorem toConv_tangentAdjoint_mul {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [CommRing R] [Algebra k R] (g : Points k H R) (D : tangentSpace k H R) :
    toConv (tangentAdjoint g D : H →ₗ[k] R) * g.toConvForm =
      g.toConvForm * toConv (D : H →ₗ[k] R) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  have h := congrArg (fun p => (p.toConvForm.ofConv a).snd)
    (mul_inv_eq_iff_eq_mul.1 (tangentPoint_tangentAdjoint g D).symm)
  simp only [Points.toConvForm_mul, LinearMap.convMul_apply] at h
  have h1 : ∀ (E : tangentSpace k H R) (w : H ⊗[k] H),
      (LinearMap.mul' k (DualNumber R) (TensorProduct.map
        (pointsMap k H (inlAlgHom k R) g).toConvForm.ofConv (tangentPoint E).toConvForm.ofConv
          w)).snd = LinearMap.mul' k R (TensorProduct.map g.toConvForm.ofConv E w) := fun E w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
    | tmul a b =>
      simp [Points.toConvForm, Points.toAlgHom_pointsMap, toAlgHom_tangentPoint]
  have h2 : ∀ (E : tangentSpace k H R) (w : H ⊗[k] H),
      (LinearMap.mul' k (DualNumber R) (TensorProduct.map (tangentPoint E).toConvForm.ofConv
        (pointsMap k H (inlAlgHom k R) g).toConvForm.ofConv w)).snd =
          LinearMap.mul' k R (TensorProduct.map E g.toConvForm.ofConv w) := fun E w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
    | tmul a b =>
      simp [Points.toConvForm, Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, mul_comm]
  rw [h1, h2] at h
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  exact h.symm

end HopfAlgebra
