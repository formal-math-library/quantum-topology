/-
The adjoint of a morphism `V(ν) → V(λ) ⊗ V(μ)` on the weight spaces where the polarization is
nondegenerate.
-/
import Canon.Lemmas.Crystal.Loop.Singular
import Canon.Lemmas.Crystal.Loop.ProductForm

/-!
# The adjoint `Ψ` of `Φ : V(λ + μ) → V(λ) ⊗ V(μ)`

When `V(ν)` has no singular vectors up to `ξ` (`QuantumGroup.IntegrableModule.RootForm.NoSingular`), the
polarization is nondegenerate on the weight spaces `V(ν)_η`, `η ≤ ξ`, which are
finite-dimensional.  A linear map `Φ : V(ν) → V(λ) ⊗ V(μ)` then has an adjoint on each of these
weight spaces: `Ψ_η w` is the vector of weight `ν - η` with `(Ψ_η w, z) = (w, Φ z)` for all `z` of
weight `ν - η`, for the polarization of `V(ν)` and the product form of `V(λ) ⊗ V(μ)`.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.IsTensorMorphism C n m Φ`: `Φ` sends `v_ν` to `v_λ ⊗ v_μ` and
  commutes with the operators `F_i`, `E_i`, `K_i`.
* `QuantumGroup.IntegrableModule.RootForm.tensorAdjoint C n m Φ η`: the adjoint `Ψ_η`.

## Main results

* `productForm_tensorE`: the adjoint of `E_i` for the product form.
* `polarization_tensorAdjoint`, `eq_tensorAdjoint`: the defining property of `Ψ_η` and its
  uniqueness.
* `tensorAdjoint_apply_of_mem`: `Ψ_η Φ x = x` for `x` of weight `ν - η`.
* `tensorAdjoint_tensorF`, `tensorAdjoint_tensorE`, `tensorAdjoint_tensorK`: `Ψ` commutes with
  `F_i`, `E_i`, `K_i` inside the range of weights `η ≤ ξ`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-! ### The adjoints of the generators for the product form -/

/-- `K_i⁻¹ ⊗ K_i⁻¹` is self-adjoint for the product form. -/
theorem productForm_tensorKInv (i : I)
    (z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    productForm C n m (tensorKInv C n m i z) z' = productForm C n m z (tensorKInv C n m i z') := by
  have h := productForm_tensorK C n m i (tensorKInv C n m i z) (tensorKInv C n m i z')
  rwa [tensorK_tensorKInv, tensorK_tensorKInv, eq_comm] at h

/-- The adjoint of `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i` for the product form is
`q_i⁻¹ (K_i⁻¹ ⊗ K_i⁻¹) (F_i ⊗ 1 + K_i ⊗ F_i)`. -/
theorem productForm_tensorE (i : I)
    (z z' : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    productForm C n m (tensorE C n m i z) z' =
      productForm C n m z (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        tensorKInv C n m i (tensorF C n m i z')) := by
  have h : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      tensorK C n m i (tensorE C n m i (tensorKInv C n m i z)) =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) • tensorE C n m i z := by
    rw [tensorK_tensorE, tensorK_tensorKInv, smul_smul]
    congr 1
    have hp : C.pairing i i = 2 * (C.d i : ℤ) := by
      rw [CartanDatum.pairing, C.cartan_diag]
      ring
    rw [hp, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    ring
  rw [map_smul, ← productForm_tensorKInv, productForm_symm C n m _ (tensorF C n m i z'),
    productForm_tensorF, h, map_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),
    one_smul, productForm_symm]

/-! ### Morphisms into a tensor product -/

/-- A linear map `Φ : V(ν) → V(λ) ⊗ V(μ)` is a morphism when it sends the highest weight vector to
`v_λ ⊗ v_μ` and commutes with the operators `F_i`, `E_i`, `K_i`. -/
structure IsTensorMorphism {k : I → ℕ}
    (Φ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ]
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) : Prop where
  /-- `Φ` sends the highest weight vector to `v_λ ⊗ v_μ`. -/
  map_vector : Φ (vector C k) = vector C n ⊗ₜ[RatFunc ℚ] vector C m
  /-- `Φ` commutes with `F_i`. -/
  map_opF : ∀ i x, Φ (opF C k i x) = tensorF C n m i (Φ x)
  /-- `Φ` commutes with `E_i`. -/
  map_opE : ∀ i x, Φ (opE C k i x) = tensorE C n m i (Φ x)
  /-- `Φ` commutes with `K_i`. -/
  map_opK : ∀ i x, Φ (opK C k i x) = tensorK C n m i (Φ x)

/-- The map `Φ : V(λ + μ) → V(λ) ⊗ V(μ)` is a morphism. -/
theorem isTensorMorphism_tensorMap : IsTensorMorphism C n m (tensorMap C n m) where
  map_vector := tensorMap_vector C n m
  map_opF := tensorMap_opF C n m
  map_opE := tensorMap_opE C n m
  map_opK := tensorMap_opK C n m

variable {C n m}
variable {k : I → ℕ}
  {Φ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}

/-- A morphism commutes with `K_i⁻¹`. -/
theorem IsTensorMorphism.map_opKInv (hΦ : IsTensorMorphism C n m Φ) (i : I)
    (x : IntegrableModule.RootForm C k) : Φ (opKInv C k i x) = tensorKInv C n m i (Φ x) := by
  have h := hΦ.map_opK i (opKInv C k i x)
  rw [opK_opKInv] at h
  rw [h, tensorKInv_tensorK]

/-- A morphism is an isometry from the polarization to the product form. -/
theorem IsTensorMorphism.productForm_apply (hΦ : IsTensorMorphism C n m Φ)
    (x y : IntegrableModule.RootForm C k) : productForm C n m (Φ x) (Φ y) = polarization C k x y :=
  productForm_map_of_comm C n m Φ hΦ.map_vector hΦ.map_opF hΦ.map_opE hΦ.map_opK x y

variable (C n m)

/-! ### The adjoint of a morphism on a weight space -/

open Classical in
/-- The adjoint `Ψ_η : V(λ) ⊗ V(μ) → V(ν)` of a linear map `Φ : V(ν) → V(λ) ⊗ V(μ)` at the weight
`ν - η`: the vector `Ψ_η w` of weight `ν - η` with `(Ψ_η w, z) = (w, Φ z)` for all `z` of weight
`ν - η`, for the polarization of `V(ν)` and the product form.  It is defined when the polarization
is nondegenerate on the vectors of weight `ν - η`, and is `0` otherwise. -/
noncomputable def tensorAdjoint {k : I → ℕ}
    (Φ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ]
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) (η : I →₀ ℕ) :
    IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m →ₗ[RatFunc ℚ] IntegrableModule.RootForm C k :=
  if h : ((polarization C k).restrict (weightSpace C k η)).Nondegenerate then
    haveI := finiteDimensional_weightSpace C k η
    (weightSpace C k η).subtype ∘ₗ
      (((polarization C k).restrict (weightSpace C k η)).toDual h).symm.toLinearMap ∘ₗ
        (productForm C n m).compl₂ (Φ ∘ₗ (weightSpace C k η).subtype)
  else 0

variable {C n m}

/-- `Ψ_η w` has weight `ν - η`. -/
theorem tensorAdjoint_mem_weightSpace (η : I →₀ ℕ)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η w ∈ weightSpace C k η := by
  unfold tensorAdjoint
  split_ifs with h
  · exact Subtype.property _
  · exact zero_mem _

/-- The defining property of the adjoint: `(Ψ_η w, z) = (w, Φ z)` for `z` of weight `ν - η`, when
`V(ν)` has no singular vectors up to `ξ` and `η ≤ ξ`. -/
theorem polarization_tensorAdjoint {ξ η : I →₀ ℕ} (h : NoSingular C k ξ) (hη : η ≤ ξ)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) {z : IntegrableModule.RootForm C k}
    (hz : z ∈ weightSpace C k η) :
    polarization C k (tensorAdjoint C n m Φ η w) z = productForm C n m w (Φ z) := by
  have hnd := polarization_restrict_nondegenerate C k h hη
  have := finiteDimensional_weightSpace C k η
  unfold tensorAdjoint
  rw [dif_pos hnd]
  exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd)
    ((productForm C n m).compl₂ (Φ ∘ₗ (weightSpace C k η).subtype) w) ⟨z, hz⟩

/-- The adjoint is determined by its defining property. -/
theorem eq_tensorAdjoint {ξ η : I →₀ ℕ} (h : NoSingular C k ξ) (hη : η ≤ ξ)
    {w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m} {x : IntegrableModule.RootForm C k}
    (hx : x ∈ weightSpace C k η)
    (H : ∀ z ∈ weightSpace C k η, polarization C k x z = productForm C n m w (Φ z)) :
    x = tensorAdjoint C n m Φ η w := by
  refine sub_eq_zero.mp (polarization_nondegenerate C k h hη
    (sub_mem hx (tensorAdjoint_mem_weightSpace η w)) fun z hz => ?_)
  rw [map_sub, LinearMap.sub_apply, H z hz, polarization_tensorAdjoint h hη w hz, sub_self]

/-- `Ψ_η Φ` is the identity on the vectors of weight `ν - η`, for a morphism `Φ`. -/
theorem tensorAdjoint_apply_of_mem (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (hη : η ≤ ξ) {x : IntegrableModule.RootForm C k} (hx : x ∈ weightSpace C k η) :
    tensorAdjoint C n m Φ η (Φ x) = x :=
  (eq_tensorAdjoint h hη hx fun z _ => (hΦ.productForm_apply x z).symm).symm

/-- `Ψ` commutes with `F_i`: `Ψ_(η + α_i) (F_i w) = F_i (Ψ_η w)`. -/
theorem tensorAdjoint_tensorF (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (hη : η + Finsupp.single i 1 ≤ ξ)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ (η + Finsupp.single i 1) (tensorF C n m i w) =
      opF C k i (tensorAdjoint C n m Φ η w) := by
  refine (eq_tensorAdjoint h hη (opF_mem_weightSpace C k i (tensorAdjoint_mem_weightSpace η w))
    fun z hz => ?_).symm
  rw [polarization_opF, polarization_tensorAdjoint h (le_trans le_self_add hη) w
    (opG_mem_weightSpace C k i hz), productForm_tensorF, opG_apply, map_smul, hΦ.map_opK,
    hΦ.map_opE]

/-- `Ψ` commutes with `K_i`: `Ψ_η (K_i w) = K_i (Ψ_η w)`. -/
theorem tensorAdjoint_tensorK (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (hη : η ≤ ξ)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η (tensorK C n m i w) = opK C k i (tensorAdjoint C n m Φ η w) := by
  refine (eq_tensorAdjoint h hη (opK_mem_weightSpace C k i (tensorAdjoint_mem_weightSpace η w))
    fun z hz => ?_).symm
  rw [polarization_opK, polarization_tensorAdjoint h hη w (opK_mem_weightSpace C k i hz),
    productForm_tensorK, hΦ.map_opK]

/-- `Ψ` commutes with `E_i`: `Ψ_η (E_i w) = E_i (Ψ_(η + α_i) w)`. -/
theorem tensorAdjoint_tensorE (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (hη : η + Finsupp.single i 1 ≤ ξ)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η (tensorE C n m i w) =
      opE C k i (tensorAdjoint C n m Φ (η + Finsupp.single i 1) w) := by
  refine (eq_tensorAdjoint h (le_trans le_self_add hη)
    (opE_mem_weightSpace C k i (tensorAdjoint_mem_weightSpace _ w)) fun z hz => ?_).symm
  rw [polarization_opE, polarization_tensorAdjoint h hη w
    (Submodule.smul_mem _ _ (opKInv_mem_weightSpace C k i (opF_mem_weightSpace C k i hz))),
    productForm_tensorE, map_smul, hΦ.map_opKInv, hΦ.map_opF]

end IntegrableModule.RootForm

end QuantumGroup
