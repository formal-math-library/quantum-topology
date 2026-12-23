/-
Shapovalov forms of tensor products in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeightTensor
import Canon.Lemmas.QuantumGroup.TwistedShapovalov
import Canon.Lemmas.QuantumGroup.TensorLatticeForm
import Canon.Lemmas.QuantumGroup.TwistedShapovalovUnique
import Canon.Other.Proofs.QuantumGroup.TensorShapovalovForm

/-!
# Shapovalov forms of tensor products in the two parts of the library

The Shapovalov form of a tensor product of integrable highest weight modules of this library,
linear in its first variable, is that of the other part of the library, linear in its second variable, with
the variables exchanged. Both are Hermitian for `τ` and preserved by tensoring with a highest
weight vector, which determines them.

## Main statements

* `QuantumGroup.IntegrableModule.RootForm.twistedShapovalov_tensorOfOther`.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

/-- The bar involutions of `ℚ(q)` of the two parts of the library agree. -/
theorem otherBarQ_eq (a : RatFunc ℚ) : Canon.barQ a = ratFuncBar a := rfl

namespace IntegrableModule.RootForm

universe u

variable {I : Type u} (C : CartanDatum I) {l : ℕ}

/-- The Shapovalov form of the other part of the library, with its variables exchanged, on the tensor
product of this library. -/
def otherTwistedShapovalov (lam : Fin l → I → ℕ) :
    (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ where
  toFun x :=
    { toFun := fun y => Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm C.toOther lam
        ((tensorOfOther C lam).symm y) ((tensorOfOther C lam).symm x)
      map_add' := fun y y' => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c y => by
        rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, RingHom.coe_coe, otherBarQ_eq] }
  map_add' x x' := LinearMap.ext fun y => by simp
  map_smul' c x := LinearMap.ext fun y => by simp

/-- The defining value. -/
theorem otherTwistedShapovalov_apply (lam : Fin l → I → ℕ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    otherTwistedShapovalov C lam x y =
      Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm C.toOther lam
        ((tensorOfOther C lam).symm y) ((tensorOfOther C lam).symm x) :=
  rfl

/-- The value on vectors of the other part of the library. -/
theorem otherTwistedShapovalov_tensorOfOther (lam : Fin l → I → ℕ)
    (v w : Canon.QuantumGroup.HighestWeightTensor C.toOther lam) :
    otherTwistedShapovalov C lam (tensorOfOther C lam v) (tensorOfOther C lam w) =
      Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm C.toOther lam w v := by
  rw [otherTwistedShapovalov_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The form of the other part of the library is Hermitian for `τ`. -/
theorem otherTwistedShapovalov_adjoint (lam : Fin l → I → ℕ) (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    otherTwistedShapovalov C lam x (PiTensorProduct.map (fun m => opK C (lam m) i) y) =
        otherTwistedShapovalov C lam (PiTensorProduct.map (fun m => opKInv C (lam m) i) x) y ∧
      otherTwistedShapovalov C lam x (Carrier.piTensorE C lam i y) =
        otherTwistedShapovalov C lam (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opKInv C (lam m) i) (Carrier.piTensorF C lam i x)) y ∧
      otherTwistedShapovalov C lam x (Carrier.piTensorF C lam i y) =
        otherTwistedShapovalov C lam (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opK C (lam m) i) (Carrier.piTensorE C lam i x)) y := by
  obtain ⟨v, rfl⟩ := (tensorOfOther C lam).surjective x
  obtain ⟨w, rfl⟩ := (tensorOfOther C lam).surjective y
  have h := (Canon.QuantumGroup.HighestWeightTensor.isTensorShapovalovSystem_twistedShapovalovForm
    C.toOther).smul_left l lam
  refine ⟨?_, ?_, ?_⟩
  · rw [← tensorOfOther_K_smul, ← tensorOfOther_K_neg_smul,
      otherTwistedShapovalov_tensorOfOther, otherTwistedShapovalov_tensorOfOther, h]
    simp [Canon.QuantumGroup.Ki_eq]
  · rw [← tensorOfOther_E_smul, ← tensorOfOther_F_smul, ← tensorOfOther_K_neg_smul, ← map_smul,
      otherTwistedShapovalov_tensorOfOther, otherTwistedShapovalov_tensorOfOther, h]
    simp [smul_assoc, mul_smul]
  · rw [← tensorOfOther_F_smul, ← tensorOfOther_E_smul, ← tensorOfOther_K_smul, ← map_smul,
      otherTwistedShapovalov_tensorOfOther, otherTwistedShapovalov_tensorOfOther, h]
    simp [smul_assoc, mul_smul]

/-- Tensoring with a highest weight vector preserves the form of the other part of the library. -/
theorem otherTwistedShapovalov_snoc_vector (lam : Fin (l + 1) → I → ℕ)
    (ih : otherTwistedShapovalov C (fun k : Fin l => lam k.castSucc) =
      Carrier.twistedShapovalov C fun k : Fin l => lam k.castSucc)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)) :
    otherTwistedShapovalov C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y
          (vector C (lam (Fin.last l)))) =
      Carrier.twistedShapovalov C (fun k : Fin l => lam k.castSucc) x y := by
  obtain ⟨v, rfl⟩ := (tensorOfOther C fun k : Fin l => lam k.castSucc).surjective x
  obtain ⟨w, rfl⟩ := (tensorOfOther C fun k : Fin l => lam k.castSucc).surjective y
  have hsnoc : ∀ u : Canon.QuantumGroup.HighestWeightTensor C.toOther
      fun k : Fin l => lam k.castSucc,
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (tensorOfOther C (fun k : Fin l => lam k.castSucc) u) (vector C (lam (Fin.last l))) =
        tensorOfOther C lam (Canon.QuantumGroup.HighestWeightTensor.snoc C.toOther lam
          (u ⊗ₜ Canon.QuantumGroup.highestWeightVector C.toOther (lam (Fin.last l)))) := fun u =>
    ((tensorOfOther_snoc C lam u _).trans (by rw [ofOther_vector])).symm
  rw [hsnoc v, hsnoc w, ← ih, otherTwistedShapovalov_tensorOfOther,
    otherTwistedShapovalov_tensorOfOther]
  exact (Canon.QuantumGroup.HighestWeightTensor.isTensorShapovalovSystem_twistedShapovalovForm
    C.toOther).isometry l lam w v

/-- The Shapovalov form of this library is that of the other part of the library with the variables
exchanged. -/
theorem otherTwistedShapovalov_eq : ∀ {l : ℕ} (lam : Fin l → I → ℕ),
    otherTwistedShapovalov C lam = Carrier.twistedShapovalov C lam
  | 0, lam => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := (tensorOfOther C lam).surjective x
    obtain ⟨w, rfl⟩ := (tensorOfOther C lam).surjective y
    obtain ⟨a, rfl⟩ := (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam).surjective v
    obtain ⟨b, rfl⟩ := (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam).surjective w
    have he : ∀ c : RatFunc ℚ, Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam c =
        c • Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam 1 := fun c => by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h1 : tensorOfOther C lam (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam 1) =
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
      tensorOfOther_highest C lam
    rw [he a, he b, map_smul (tensorOfOther C lam) a, map_smul (tensorOfOther C lam) b,
      map_smul (otherTwistedShapovalov C lam),
      map_smul (Carrier.twistedShapovalov C lam), LinearMap.smul_apply, LinearMap.smul_apply,
      map_smulₛₗ (otherTwistedShapovalov C lam _), map_smulₛₗ (Carrier.twistedShapovalov C lam _), otherTwistedShapovalov_tensorOfOther,
      (Canon.QuantumGroup.HighestWeightTensor.isTensorShapovalovSystem_twistedShapovalovForm
        C.toOther).empty_one, h1, twistedShapovalov_tprod_vector]
  | l + 1, lam =>
    eq_twistedShapovalov_of_adjoint C lam _
      (fun i x y => (otherTwistedShapovalov_adjoint C lam i x y).1)
      (fun i x y => (otherTwistedShapovalov_adjoint C lam i x y).2.1)
      (fun i x y => (otherTwistedShapovalov_adjoint C lam i x y).2.2)
      (otherTwistedShapovalov_snoc_vector C lam
        (otherTwistedShapovalov_eq fun k : Fin l => lam k.castSucc))

/-- The values of the two Shapovalov forms. -/
theorem twistedShapovalov_tensorOfOther (lam : Fin l → I → ℕ)
    (v w : Canon.QuantumGroup.HighestWeightTensor C.toOther lam) :
    Carrier.twistedShapovalov C lam (tensorOfOther C lam v) (tensorOfOther C lam w) =
      Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm C.toOther lam w v := by
  rw [← otherTwistedShapovalov_eq, otherTwistedShapovalov_tensorOfOther]

end IntegrableModule.RootForm

end QuantumGroup

end
