/-
The product form on a tensor product of integrable highest weight modules.
-/
import Canon.Lemmas.Crystal.Loop.Polarization
import Canon.Lemmas.Crystal.Loop.TensorModule
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The product form on `V(λ) ⊗ V(μ)`

The product `B₁.tmul B₂` of two bilinear forms on a tensor product `M₁ ⊗ M₂`, for the action
`Δ E = E ⊗ T⁻¹ + 1 ⊗ E`, `Δ F = F ⊗ 1 + T ⊗ F`, `Δ T = T ⊗ T` of quantum `sl₂`
(`Crystal.tensorRaise`, `Crystal.tensorLower`, `Crystal.tensorTorus`).

* `Crystal.tmul_form_tensorLower_tensorRaise`: if `q⁻¹ T E` is the adjoint of `F` and `T` is
  self-adjoint on each factor, then `q⁻¹ Δ T Δ E` is the adjoint of `Δ F` for the product form.
* `QuantumGroup.IntegrableModule.RootForm.productForm C n m`: the product of the polarizations of `V(λ)`
  and `V(μ)`, with its contravariance `productForm_tensorF`.
* `QuantumGroup.IntegrableModule.RootForm.productForm_tensorMap`: the map `Φ : V(λ + μ) → V(λ) ⊗ V(μ)` is
  an isometry.
-/

namespace Crystal

open scoped TensorProduct

section Form

variable {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
  [Module K M₂]

/-- The product of two bilinear forms on pure tensors: `(x ⊗ y, x' ⊗ y') = (x, x') (y, y')`. -/
theorem tmul_form_tmul (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    (x x' : M₁) (y y' : M₂) :
    B₁.tmul B₂ (x ⊗ₜ[K] y) (x' ⊗ₜ[K] y') = B₁ x x' * B₂ y y' := by
  rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The product of two symmetric bilinear forms is symmetric. -/
theorem tmul_form_symm (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    (h₁ : ∀ a b, B₁ a b = B₁ b a) (h₂ : ∀ a b, B₂ a b = B₂ b a) (z z' : M₁ ⊗[K] M₂) :
    B₁.tmul B₂ z z' = B₁.tmul B₂ z' z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, LinearMap.add_apply, hz₁, hz₂]
  | tmul x y =>
    induction z' using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, LinearMap.add_apply, hz₁, hz₂]
    | tmul x' y' => rw [tmul_form_tmul, tmul_form_tmul, h₁, h₂]

/-- Adjoint operators on the factors give adjoint operators on the tensor product, for the product
of two bilinear forms. -/
theorem tmul_form_map (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    {f₁ g₁ : Module.End K M₁} {f₂ g₂ : Module.End K M₂}
    (h₁ : ∀ a b, B₁ (f₁ a) b = B₁ a (g₁ b)) (h₂ : ∀ a b, B₂ (f₂ a) b = B₂ a (g₂ b))
    (z z' : M₁ ⊗[K] M₂) :
    B₁.tmul B₂ (TensorProduct.map f₁ f₂ z) z' = B₁.tmul B₂ z (TensorProduct.map g₁ g₂ z') := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz₁, hz₂]
  | tmul x y =>
    induction z' using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂]
    | tmul x' y' =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, tmul_form_tmul, tmul_form_tmul, h₁, h₂]

/-- The torus `T ⊗ T` of a tensor product is self-adjoint for the product of two forms for which
`T` is self-adjoint. -/
theorem tmul_form_tensorTorus (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    {T₁ : Module.End K M₁} {T₂ : Module.End K M₂}
    (h₁ : ∀ a b, B₁ (T₁ a) b = B₁ a (T₁ b)) (h₂ : ∀ a b, B₂ (T₂ a) b = B₂ a (T₂ b))
    (z z' : M₁ ⊗[K] M₂) :
    B₁.tmul B₂ (tensorTorus T₁ T₂ z) z' = B₁.tmul B₂ z (tensorTorus T₁ T₂ z') :=
  tmul_form_map B₁ B₂ h₁ h₂ z z'

/-- The adjoint of `F ⊗ 1 + T ⊗ F` for the product of two forms is `G ⊗ 1 + T ⊗ G`, where `G` is
the adjoint of `F` on each factor and `T` is self-adjoint on the first. -/
theorem tmul_form_tensorLower (B₁ : LinearMap.BilinForm K M₁) (B₂ : LinearMap.BilinForm K M₂)
    {F₁ G₁ T₁ : Module.End K M₁} {F₂ G₂ : Module.End K M₂}
    (h₁ : ∀ a b, B₁ (F₁ a) b = B₁ a (G₁ b)) (hT : ∀ a b, B₁ (T₁ a) b = B₁ a (T₁ b))
    (h₂ : ∀ a b, B₂ (F₂ a) b = B₂ a (G₂ b)) (z z' : M₁ ⊗[K] M₂) :
    B₁.tmul B₂ (tensorLower F₁ T₁ F₂ z) z' = B₁.tmul B₂ z (tensorLower G₁ T₁ G₂ z') := by
  rw [tensorLower, tensorLower, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    LinearMap.add_apply, tmul_form_map B₁ B₂ h₁ (f₂ := LinearMap.id) (g₂ := LinearMap.id)
      (fun _ _ => rfl), tmul_form_map B₁ B₂ hT h₂]

/-- On a tensor product, `q⁻¹ T E = (q⁻¹ T E) ⊗ 1 + T ⊗ (q⁻¹ T E)` for the operators
`E ⊗ T⁻¹ + 1 ⊗ E` and `T ⊗ T`. -/
theorem smul_tensorTorus_tensorRaise (c : K) {E₁ T₁ : Module.End K M₁}
    {E₂ T₂ T₂' : Module.End K M₂} (hr : ∀ y, T₂ (T₂' y) = y) (z : M₁ ⊗[K] M₂) :
    c • tensorTorus T₁ T₂ (tensorRaise E₁ T₂' E₂ z) =
      tensorLower (c • (T₁ * E₁)) T₁ (c • (T₂ * E₂)) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, smul_zero]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, smul_add, hz₁, hz₂]
  | tmul x y =>
    rw [tensorRaise_tmul, map_add, tensorTorus_tmul, tensorTorus_tmul, tensorLower_tmul, hr,
      smul_add, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- The adjoint of `F ⊗ 1 + T ⊗ F` for the product of two forms is `q⁻¹ T E` of the tensor
product, when `q⁻¹ T E` is the adjoint of `F` and `T` is self-adjoint on each factor: the
contravariance of the product form. -/
theorem tmul_form_tensorLower_tensorRaise (B₁ : LinearMap.BilinForm K M₁)
    (B₂ : LinearMap.BilinForm K M₂) (c : K) {E₁ F₁ T₁ : Module.End K M₁}
    {E₂ F₂ T₂ T₂' : Module.End K M₂}
    (h₁ : ∀ a b, B₁ (F₁ a) b = B₁ a (c • T₁ (E₁ b))) (hT : ∀ a b, B₁ (T₁ a) b = B₁ a (T₁ b))
    (h₂ : ∀ a b, B₂ (F₂ a) b = B₂ a (c • T₂ (E₂ b))) (hr : ∀ y, T₂ (T₂' y) = y)
    (z z' : M₁ ⊗[K] M₂) :
    B₁.tmul B₂ (tensorLower F₁ T₁ F₂ z) z' =
      B₁.tmul B₂ z (c • tensorTorus T₁ T₂ (tensorRaise E₁ T₂' E₂ z')) := by
  rw [smul_tensorTorus_tensorRaise c hr]
  exact tmul_form_tensorLower B₁ B₂ h₁ hT h₂ z z'

end Form

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The product form on `V(λ) ⊗ V(μ)`: `(x ⊗ y, x' ⊗ y') = (x, x') (y, y')` for the
polarizations of the factors. -/
noncomputable def productForm :
    LinearMap.BilinForm (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  (polarization C n).tmul (polarization C m)

/-- The product form on pure tensors. -/
theorem productForm_tmul (x x' : IntegrableModule.RootForm C n) (y y' : IntegrableModule.RootForm C m) :
    productForm C n m (x ⊗ₜ[RatFunc ℚ] y) (x' ⊗ₜ[RatFunc ℚ] y') =
      polarization C n x x' * polarization C m y y' :=
  Crystal.tmul_form_tmul _ _ x x' y y'

/-- The product form is symmetric. -/
theorem productForm_symm (z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    productForm C n m z z' = productForm C n m z' z :=
  Crystal.tmul_form_symm _ _ (polarization_symm C n) (polarization_symm C m) z z'

/-- The product form of `v_λ ⊗ v_μ` with itself is `1`. -/
theorem productForm_vector :
    productForm C n m (vector C n ⊗ₜ[RatFunc ℚ] vector C m)
      (vector C n ⊗ₜ[RatFunc ℚ] vector C m) = 1 := by
  rw [productForm_tmul, polarization_vector, polarization_vector, one_mul]

/-- `K_i ⊗ K_i` is self-adjoint for the product form. -/
theorem productForm_tensorK (i : I)
    (z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    productForm C n m (tensorK C n m i z) z' = productForm C n m z (tensorK C n m i z') :=
  Crystal.tmul_form_tensorTorus _ _ (polarization_opK C n i) (polarization_opK C m i) z z'

/-- The contravariance of the product form: the adjoint of `F_i ⊗ 1 + K_i ⊗ F_i` is
`q_i⁻¹ (K_i ⊗ K_i) (E_i ⊗ K_i⁻¹ + 1 ⊗ E_i)`. -/
theorem productForm_tensorF (i : I)
    (z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    productForm C n m (tensorF C n m i z) z' =
      productForm C n m z (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        tensorK C n m i (tensorE C n m i z')) :=
  Crystal.tmul_form_tensorLower_tensorRaise _ _ _ (polarization_opF C n i) (polarization_opK C n i)
    (polarization_opF C m i) (opK_opKInv C m i) z z'

/-- A linear map `Φ : V(ν) → V(λ) ⊗ V(μ)` that sends `v_ν` to `v_λ ⊗ v_μ` and commutes with the
operators `F_i`, `E_i`, `K_i` is an isometry from the polarization to the product form. -/
theorem productForm_map_of_comm {k : I → ℕ}
    (Φ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ]
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)
    (hv : Φ (vector C k) = vector C n ⊗ₜ[RatFunc ℚ] vector C m)
    (hF : ∀ i x, Φ (opF C k i x) = tensorF C n m i (Φ x))
    (hE : ∀ i x, Φ (opE C k i x) = tensorE C n m i (Φ x))
    (hK : ∀ i x, Φ (opK C k i x) = tensorK C n m i (Φ x))
    (x y : IntegrableModule.RootForm C k) :
    productForm C n m (Φ x) (Φ y) = polarization C k x y := by
  have h := eq_polarization C k ((productForm C n m).compl₁₂ Φ Φ)
    (fun a b => by
      rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, productForm_symm])
    (by rw [LinearMap.compl₁₂_apply, hv, productForm_vector])
    (fun i a b => by
      rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, hF, productForm_tensorF,
        opG_apply, Φ.map_smul, hK, hE])
  rw [← h, LinearMap.compl₁₂_apply]

/-- The map `Φ : V(λ + μ) → V(λ) ⊗ V(μ)` is an isometry from the polarization to the product
form. -/
theorem productForm_tensorMap (x y : IntegrableModule.RootForm C (n + m)) :
    productForm C n m (tensorMap C n m x) (tensorMap C n m y) = polarization C (n + m) x y :=
  productForm_map_of_comm C n m (tensorMap C n m) (tensorMap_vector C n m)
    (tensorMap_opF C n m) (tensorMap_opE C n m) (tensorMap_opK C n m) x y

end IntegrableModule.RootForm

end QuantumGroup
