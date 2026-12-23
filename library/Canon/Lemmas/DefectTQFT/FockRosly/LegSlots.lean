/-
Products of two pairs of operators and maps of two of their four slots.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegAction

/-!
# Two pairs of operators

For two pairs of families of operators, `f₁`, `f₂` and `g₁`, `g₂`, a map of two slots is carried
to the four slots. Where each `f` passes each `g` at the cost of such a map on one of the two
sides, the product of the first pair and the second passes to that of the second and the first,
provided that no slot is crossed in both senses where this matters.

## Main results

* `DefectTQFT.FockRosly.mulMap_pairs_exchange`: the exchange of the two pairs.
* `DefectTQFT.FockRosly.mulMap_pairs_merge`: the product of two pairs of the same legs.
-/

open TensorProduct

noncomputable section

namespace DefectTQFT.FockRosly

variable {R : Type*} [CommRing R] {X₁ X₂ Y₁ Y₂ P₁ P₂ N : Type*}
  [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂] [AddCommGroup Y₁] [Module R Y₁]
  [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup N] [Module R N]

/-- A map of the second slot of the first pair and the first of the second, on the four slots. -/
def slot21 (k : Module.End R (X₂ ⊗[R] Y₁)) : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂)) :=
  let e := TensorProduct.congr (TensorProduct.comm R X₁ X₂) (LinearEquiv.refl R (Y₁ ⊗[R] Y₂)) ≪≫ₗ
    TensorProduct.tensorTensorTensorComm R X₂ X₁ Y₁ Y₂
  e.symm.toLinearMap ∘ₗ k.rTensor _ ∘ₗ e.toLinearMap

/-- A map of the first slot of the first pair and the second of the second, on the four slots. -/
def slot12 (k : Module.End R (X₁ ⊗[R] Y₂)) : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂)) :=
  let e := TensorProduct.congr (TensorProduct.comm R X₁ X₂) (LinearEquiv.refl R (Y₁ ⊗[R] Y₂)) ≪≫ₗ
    TensorProduct.tensorTensorTensorComm R X₂ X₁ Y₁ Y₂
  e.symm.toLinearMap ∘ₗ k.lTensor _ ∘ₗ e.toLinearMap

/-- A map of the first slots of the two pairs, on the four slots. -/
def slot11 (k : Module.End R (X₁ ⊗[R] Y₁)) : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂)) :=
  let e := TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂
  e.symm.toLinearMap ∘ₗ k.rTensor _ ∘ₗ e.toLinearMap

/-- A map of the second slots of the two pairs, on the four slots. -/
def slot22 (k : Module.End R (X₂ ⊗[R] Y₂)) : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂)) :=
  let e := TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂
  e.symm.toLinearMap ∘ₗ k.lTensor _ ∘ₗ e.toLinearMap

/-- The identity of two slots is that of the four. -/
theorem slot21_id : slot21 (X₁ := X₁) (Y₂ := Y₂) (LinearMap.id : Module.End R (X₂ ⊗[R] Y₁)) = 1 :=
  LinearMap.ext fun z => by simp [slot21, -tensorTensorTensorComm_symm]

theorem slot12_id : slot12 (X₂ := X₂) (Y₁ := Y₁) (LinearMap.id : Module.End R (X₁ ⊗[R] Y₂)) = 1 :=
  LinearMap.ext fun z => by simp [slot12, -tensorTensorTensorComm_symm]

theorem slot11_id : slot11 (X₂ := X₂) (Y₂ := Y₂) (LinearMap.id : Module.End R (X₁ ⊗[R] Y₁)) = 1 :=
  LinearMap.ext fun z => by simp [slot11, -tensorTensorTensorComm_symm]

theorem slot22_id : slot22 (X₁ := X₁) (Y₁ := Y₁) (LinearMap.id : Module.End R (X₂ ⊗[R] Y₂)) = 1 :=
  LinearMap.ext fun z => by simp [slot22, -tensorTensorTensorComm_symm]

/-- Maps of disjoint slots commute. -/
theorem slot21_slot12_comm (k : Module.End R (X₂ ⊗[R] Y₁)) (k' : Module.End R (X₁ ⊗[R] Y₂)) :
    slot21 k * slot12 k' = slot12 k' * slot21 k :=
  LinearMap.ext fun z => by
    simp only [slot21, slot12, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply (k.rTensor _), ← LinearMap.comp_apply (k'.lTensor _),
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- Maps of disjoint slots commute. -/
theorem slot11_slot22_comm (k : Module.End R (X₁ ⊗[R] Y₁)) (k' : Module.End R (X₂ ⊗[R] Y₂)) :
    slot11 k * slot22 k' = slot22 k' * slot11 k :=
  LinearMap.ext fun z => by
    simp only [slot11, slot22, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply (k.rTensor _), ← LinearMap.comp_apply (k'.lTensor _),
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- The map on two slots seen from the two pairs in the opposite order. -/
def slotFlip {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (k : Module.End R (Y ⊗[R] X)) : Module.End R (X ⊗[R] Y) :=
  (TensorProduct.comm R Y X).toLinearMap ∘ₗ k ∘ₗ (TensorProduct.comm R X Y).toLinearMap

/-- The identity seen from the other side is the identity. -/
theorem slotFlip_id {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :
    slotFlip (LinearMap.id : Module.End R (Y ⊗[R] X)) = LinearMap.id :=
  TensorProduct.ext' fun x y => by simp [slotFlip]

/-- Exchanging the pairs turns a map of slots into the one seen from the other side. -/
theorem slot21_comm (k : Module.End R (Y₂ ⊗[R] X₁)) :
    slot21 k ∘ₗ (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap =
      (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ slot12 (slotFlip k) := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot21, slot12, slotFlip, LinearMap.comp_apply, LinearEquiv.coe_coe, comm_tmul,
    LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply, tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction k (y₂ ⊗ₜ[R] x₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul y x => simp

/-- Exchanging the pairs turns a map of slots into the one seen from the other side. -/
theorem slot12_comm (k : Module.End R (Y₁ ⊗[R] X₂)) :
    slot12 k ∘ₗ (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap =
      (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ slot21 (slotFlip k) := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot21, slot12, slotFlip, LinearMap.comp_apply, LinearEquiv.coe_coe, comm_tmul,
    LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply, tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction k (y₁ ⊗ₜ[R] x₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul y x => simp

/-- Exchanging the pairs turns a map of slots into the one seen from the other side. -/
theorem slot11_comm (k : Module.End R (Y₁ ⊗[R] X₁)) :
    slot11 k ∘ₗ (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap =
      (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ slot11 (slotFlip k) := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot11, slotFlip, LinearMap.comp_apply, LinearEquiv.coe_coe, comm_tmul,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
  induction k (y₁ ⊗ₜ[R] x₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  | tmul y x => simp

/-- Exchanging the pairs turns a map of slots into the one seen from the other side. -/
theorem slot22_comm (k : Module.End R (Y₂ ⊗[R] X₂)) :
    slot22 k ∘ₗ (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap =
      (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ slot22 (slotFlip k) := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot22, slotFlip, LinearMap.comp_apply, LinearEquiv.coe_coe, comm_tmul,
    tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul]
  induction k (y₂ ⊗ₜ[R] x₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul y x => simp

/-- Reversing the first pair moves a map of two slots. -/
theorem slot11_map_left (k : Module.End R (X₂ ⊗[R] Y₁)) :
    slot11 k ∘ₗ
        TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) =
      TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) ∘ₗ
        slot21 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot11, slot21, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
  induction k (x₂ ⊗ₜ[R] y₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the first pair moves a map of two slots. -/
theorem slot21_map_left (k : Module.End R (X₁ ⊗[R] Y₁)) :
    slot21 k ∘ₗ
        TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) =
      TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) ∘ₗ
        slot11 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot21, slot11, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
  induction k (x₁ ⊗ₜ[R] y₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the first pair moves a map of two slots. -/
theorem slot22_map_left (k : Module.End R (X₁ ⊗[R] Y₂)) :
    slot22 k ∘ₗ
        TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) =
      TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) ∘ₗ
        slot12 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot22, slot12, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul]
  induction k (x₁ ⊗ₜ[R] y₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the first pair moves a map of two slots. -/
theorem slot12_map_left (k : Module.End R (X₂ ⊗[R] Y₂)) :
    slot12 k ∘ₗ
        TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) =
      TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
          (LinearMap.id : Y₁ ⊗[R] Y₂ →ₗ[R] Y₁ ⊗[R] Y₂) ∘ₗ
        slot22 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot12, slot22, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul]
  induction k (x₂ ⊗ₜ[R] y₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the second pair moves a map of two slots. -/
theorem slot11_map_right (k : Module.End R (X₁ ⊗[R] Y₂)) :
    slot11 k ∘ₗ
        TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap =
      TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap ∘ₗ
        slot12 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot11, slot12, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction k (x₁ ⊗ₜ[R] y₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the second pair moves a map of two slots. -/
theorem slot12_map_right (k : Module.End R (X₁ ⊗[R] Y₁)) :
    slot12 k ∘ₗ
        TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap =
      TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap ∘ₗ
        slot11 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot12, slot11, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction k (x₁ ⊗ₜ[R] y₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the second pair moves a map of two slots. -/
theorem slot22_map_right (k : Module.End R (X₂ ⊗[R] Y₁)) :
    slot22 k ∘ₗ
        TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap =
      TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap ∘ₗ
        slot21 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot22, slot21, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction k (x₂ ⊗ₜ[R] y₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- Reversing the second pair moves a map of two slots. -/
theorem slot21_map_right (k : Module.End R (X₂ ⊗[R] Y₂)) :
    slot21 k ∘ₗ
        TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap =
      TensorProduct.map (LinearMap.id : X₁ ⊗[R] X₂ →ₗ[R] X₁ ⊗[R] X₂)
          (TensorProduct.comm R Y₁ Y₂).toLinearMap ∘ₗ
        slot22 k := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot21, slot22, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    LinearMap.id_apply, comm_tmul, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction k (x₂ ⊗ₜ[R] y₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- Four maps of slots, seen from the two pairs in the opposite order. -/
theorem comm_comp_slots (k : Module.End R (Y₂ ⊗[R] X₁)) (l : Module.End R (Y₁ ⊗[R] X₁))
    (l' : Module.End R (Y₂ ⊗[R] X₂)) (k' : Module.End R (Y₁ ⊗[R] X₂)) :
    (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ
        (slot12 (slotFlip k) * slot11 (slotFlip l) * slot22 (slotFlip l') * slot21 (slotFlip k')) =
      (slot21 k * slot11 l * slot22 l' * slot12 k') ∘ₗ
        (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap := by
  simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, slot12_comm k']
  simp only [← LinearMap.comp_assoc, slot22_comm, slot11_comm, slot21_comm]

/-- Reversing neither pair. -/
theorem comp_map_id_id {L K : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂))} (h : L = K) :
    L ∘ₗ TensorProduct.map LinearMap.id LinearMap.id =
      TensorProduct.map LinearMap.id LinearMap.id ∘ₗ K := by
  rw [h, TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]

/-- Reversing both pairs, one after the other. -/
theorem comp_map_comm_comm {L : Module.End R ((X₂ ⊗[R] X₁) ⊗[R] (Y₂ ⊗[R] Y₁))}
    {M : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₂ ⊗[R] Y₁))}
    {K : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂))}
    (h : L ∘ₗ TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap LinearMap.id =
      TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap LinearMap.id ∘ₗ M)
    (h' : M ∘ₗ TensorProduct.map LinearMap.id (TensorProduct.comm R Y₁ Y₂).toLinearMap =
      TensorProduct.map LinearMap.id (TensorProduct.comm R Y₁ Y₂).toLinearMap ∘ₗ K) :
    L ∘ₗ TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
        (TensorProduct.comm R Y₁ Y₂).toLinearMap =
      TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
        (TensorProduct.comm R Y₁ Y₂).toLinearMap ∘ₗ K := by
  have e : TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap
      (TensorProduct.comm R Y₁ Y₂).toLinearMap =
        TensorProduct.map (TensorProduct.comm R X₁ X₂).toLinearMap LinearMap.id ∘ₗ
          TensorProduct.map LinearMap.id (TensorProduct.comm R Y₁ Y₂).toLinearMap := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [e, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, h', LinearMap.comp_assoc]

variable {f₁ : X₁ →ₗ[R] Module.End R N} {f₂ : X₂ →ₗ[R] Module.End R N}
  {g₁ : Y₁ →ₗ[R] Module.End R N} {g₂ : Y₂ →ₗ[R] Module.End R N}

/-- The product after a map of the middle slots. -/
theorem mulMap_slot21 (k : Module.End R (X₂ ⊗[R] Y₁)) (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    mulMap (mulMap f₁ f₂) (mulMap g₁ g₂) (slot21 k ((x₁ ⊗ₜ[R] x₂) ⊗ₜ[R] (y₁ ⊗ₜ[R] y₂))) =
      f₁ x₁ * mulMap f₂ g₁ (k (x₂ ⊗ₜ[R] y₁)) * g₂ y₂ := by
  simp only [slot21, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    congr_tmul, comm_tmul, LinearEquiv.refl_apply, tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul]
  induction k (x₂ ⊗ₜ[R] y₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb, mul_add, add_mul]
  | tmul x y => simp [mulMap_tmul, mul_assoc]

/-- The two middle factors of a product of two pairs are exchanged. -/
theorem mulMap_middle {k k' : Module.End R (X₂ ⊗[R] Y₁)}
    (h : mulMap f₂ g₁ ∘ₗ k = mulMap g₁ f₂ ∘ₗ (TensorProduct.comm R X₂ Y₁).toLinearMap ∘ₗ k') :
    mulMap (mulMap f₁ f₂) (mulMap g₁ g₂) ∘ₗ slot21 k =
      mulMap (mulMap f₁ g₁) (mulMap f₂ g₂) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot21 k' := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  rw [LinearMap.comp_apply, mulMap_slot21, ← LinearMap.comp_apply (mulMap f₂ g₁), h]
  simp only [slot21, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    congr_tmul, comm_tmul, LinearEquiv.refl_apply, tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul]
  induction k' (x₂ ⊗ₜ[R] y₁) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, mul_add, add_mul, ha, hb]
  | tmul x y => simp [mulMap_tmul, mul_assoc]

/-- The first slots are exchanged inside a product. -/
theorem mulMap_first {k k' : Module.End R (X₁ ⊗[R] Y₁)}
    (h : mulMap f₁ g₁ ∘ₗ k = mulMap g₁ f₁ ∘ₗ (TensorProduct.comm R X₁ Y₁).toLinearMap ∘ₗ k') :
    mulMap (mulMap f₁ g₁) (mulMap f₂ g₂) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot11 k =
      mulMap (mulMap g₁ f₁) (mulMap f₂ g₂) ∘ₗ
        ((TensorProduct.comm R X₁ Y₁).toLinearMap).rTensor (X₂ ⊗[R] Y₂) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot11 k' := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot11, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, mulMap_tmul]
  rw [← LinearMap.comp_apply (mulMap f₁ g₁), h]
  rfl

/-- The second slots are exchanged inside a product. -/
theorem mulMap_second {k k' : Module.End R (X₂ ⊗[R] Y₂)}
    (h : mulMap f₂ g₂ ∘ₗ k = mulMap g₂ f₂ ∘ₗ (TensorProduct.comm R X₂ Y₂).toLinearMap ∘ₗ k') :
    mulMap (mulMap g₁ f₁) (mulMap f₂ g₂) ∘ₗ
        ((TensorProduct.comm R X₁ Y₁).toLinearMap).rTensor (X₂ ⊗[R] Y₂) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot22 k =
      mulMap (mulMap g₁ f₁) (mulMap g₂ f₂) ∘ₗ
        TensorProduct.map (TensorProduct.comm R X₁ Y₁).toLinearMap
            (TensorProduct.comm R X₂ Y₂).toLinearMap ∘ₗ
          (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot22 k' := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot22, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, mulMap_tmul]
  rw [← LinearMap.comp_apply (mulMap f₂ g₂), h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul, mulMap_tmul]

/-- The outer factors, which have become neighbours, are exchanged. -/
theorem mulMap_outer {k k' : Module.End R (X₁ ⊗[R] Y₂)}
    (h : mulMap f₁ g₂ ∘ₗ k = mulMap g₂ f₁ ∘ₗ (TensorProduct.comm R X₁ Y₂).toLinearMap ∘ₗ k') :
    mulMap (mulMap g₁ f₁) (mulMap g₂ f₂) ∘ₗ
        TensorProduct.map (TensorProduct.comm R X₁ Y₁).toLinearMap
            (TensorProduct.comm R X₂ Y₂).toLinearMap ∘ₗ
          (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot12 k =
      mulMap (mulMap g₁ g₂) (mulMap f₁ f₂) ∘ₗ
        (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ slot12 k' := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  have h' := LinearMap.congr_fun h (x₁ ⊗ₜ[R] y₂)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
  simp only [slot12, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    congr_tmul, comm_tmul, LinearEquiv.refl_apply, tensorTensorTensorComm_tmul,
    LinearMap.lTensor_tmul]
  calc _ = g₁ y₁ * mulMap f₁ g₂ (k (x₁ ⊗ₜ[R] y₂)) * f₂ x₂ := by
        induction k (x₁ ⊗ₜ[R] y₂) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, mul_add, add_mul, ha, hb]
        | tmul x y => simp [mulMap_tmul, mul_assoc]
    _ = _ := by
        rw [h']
        induction k' (x₁ ⊗ₜ[R] y₂) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, mul_add, add_mul, ha, hb]
        | tmul x y => simp [mulMap_tmul, mul_assoc]

/-- **Exchange of two pairs.** -/
theorem mulMap_pairs_exchange {k₂₁ d₂₁ : Module.End R (X₂ ⊗[R] Y₁)}
    {k₁₁ d₁₁ : Module.End R (X₁ ⊗[R] Y₁)} {k₂₂ d₂₂ : Module.End R (X₂ ⊗[R] Y₂)}
    {k₁₂ d₁₂ : Module.End R (X₁ ⊗[R] Y₂)}
    (h₂₁ : mulMap f₂ g₁ ∘ₗ k₂₁ = mulMap g₁ f₂ ∘ₗ (TensorProduct.comm R X₂ Y₁).toLinearMap ∘ₗ d₂₁)
    (h₁₁ : mulMap f₁ g₁ ∘ₗ k₁₁ = mulMap g₁ f₁ ∘ₗ (TensorProduct.comm R X₁ Y₁).toLinearMap ∘ₗ d₁₁)
    (h₂₂ : mulMap f₂ g₂ ∘ₗ k₂₂ = mulMap g₂ f₂ ∘ₗ (TensorProduct.comm R X₂ Y₂).toLinearMap ∘ₗ d₂₂)
    (h₁₂ : mulMap f₁ g₂ ∘ₗ k₁₂ = mulMap g₂ f₁ ∘ₗ (TensorProduct.comm R X₁ Y₂).toLinearMap ∘ₗ d₁₂)
    (c₁ : d₂₁ = LinearMap.id ∨ k₁₁ = LinearMap.id) (c₂ : d₂₁ = LinearMap.id ∨ k₂₂ = LinearMap.id)
    (c₃ : d₁₁ = LinearMap.id ∨ k₁₂ = LinearMap.id) (c₄ : d₂₂ = LinearMap.id ∨ k₁₂ = LinearMap.id) :
    mulMap (mulMap f₁ f₂) (mulMap g₁ g₂) ∘ₗ (slot21 k₂₁ * slot11 k₁₁ * slot22 k₂₂ * slot12 k₁₂) =
      mulMap (mulMap g₁ g₂) (mulMap f₁ f₂) ∘ₗ
        (TensorProduct.comm R (X₁ ⊗[R] X₂) (Y₁ ⊗[R] Y₂)).toLinearMap ∘ₗ
          (slot12 d₁₂ * slot11 d₁₁ * slot22 d₂₂ * slot21 d₂₁) := by
  have e₁ : slot21 d₂₁ * slot11 k₁₁ =
      slot11 k₁₁ * (slot21 d₂₁ : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂))) := by
    rcases c₁ with rfl | rfl <;> simp [slot21_id, slot11_id]
  have e₂ : slot21 d₂₁ * slot22 k₂₂ =
      slot22 k₂₂ * (slot21 d₂₁ : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂))) := by
    rcases c₂ with rfl | rfl <;> simp [slot21_id, slot22_id]
  have e₃ : slot11 d₁₁ * slot12 k₁₂ =
      slot12 k₁₂ * (slot11 d₁₁ : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂))) := by
    rcases c₃ with rfl | rfl <;> simp [slot11_id, slot12_id]
  have e₄ : slot22 d₂₂ * slot12 k₁₂ =
      slot12 k₁₂ * (slot22 d₂₂ : Module.End R ((X₁ ⊗[R] X₂) ⊗[R] (Y₁ ⊗[R] Y₂))) := by
    rcases c₄ with rfl | rfl <;> simp [slot22_id, slot12_id]
  -- move the inner pair
  calc _ = (mulMap (mulMap f₁ f₂) (mulMap g₁ g₂) ∘ₗ slot21 k₂₁) ∘ₗ
        (slot11 k₁₁ * slot22 k₂₂ * slot12 k₁₂) := by
        rw [mul_assoc, mul_assoc, Module.End.mul_eq_comp, LinearMap.comp_assoc, mul_assoc]
    _ = (mulMap (mulMap f₁ g₁) (mulMap f₂ g₂) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap) ∘ₗ
            (slot21 d₂₁ * (slot11 k₁₁ * slot22 k₂₂ * slot12 k₁₂)) := by
        rw [mulMap_middle h₂₁]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = (mulMap (mulMap f₁ g₁) (mulMap f₂ g₂) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot11 k₁₁) ∘ₗ
            (slot22 k₂₂ * slot12 k₁₂ * slot21 d₂₁) := by
        rw [mul_assoc (slot11 k₁₁), ← mul_assoc (slot21 d₂₁), e₁, mul_assoc,
          ← mul_assoc (slot21 d₂₁), e₂, mul_assoc (slot22 k₂₂), slot21_slot12_comm]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = (mulMap (mulMap g₁ f₁) (mulMap f₂ g₂) ∘ₗ
          ((TensorProduct.comm R X₁ Y₁).toLinearMap).rTensor (X₂ ⊗[R] Y₂) ∘ₗ
            (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap) ∘ₗ
              (slot11 d₁₁ * (slot22 k₂₂ * slot12 k₁₂ * slot21 d₂₁)) := by
        rw [mulMap_first h₁₁]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = (mulMap (mulMap g₁ f₁) (mulMap f₂ g₂) ∘ₗ
          ((TensorProduct.comm R X₁ Y₁).toLinearMap).rTensor (X₂ ⊗[R] Y₂) ∘ₗ
            (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot22 k₂₂) ∘ₗ
              (slot12 k₁₂ * slot11 d₁₁ * slot21 d₂₁) := by
        rw [← mul_assoc, ← mul_assoc (slot11 d₁₁), slot11_slot22_comm, mul_assoc (slot22 k₂₂), e₃]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = (mulMap (mulMap g₁ f₁) (mulMap g₂ f₂) ∘ₗ
          TensorProduct.map (TensorProduct.comm R X₁ Y₁).toLinearMap
              (TensorProduct.comm R X₂ Y₂).toLinearMap ∘ₗ
            (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap) ∘ₗ
              (slot22 d₂₂ * (slot12 k₁₂ * slot11 d₁₁ * slot21 d₂₁)) := by
        rw [mulMap_second h₂₂]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = (mulMap (mulMap g₁ f₁) (mulMap g₂ f₂) ∘ₗ
          TensorProduct.map (TensorProduct.comm R X₁ Y₁).toLinearMap
              (TensorProduct.comm R X₂ Y₂).toLinearMap ∘ₗ
            (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap ∘ₗ slot12 k₁₂) ∘ₗ
              (slot22 d₂₂ * slot11 d₁₁ * slot21 d₂₁) := by
        rw [← mul_assoc, ← mul_assoc (slot22 d₂₂), e₄]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = _ := by
        rw [mulMap_outer h₁₂, ← slot11_slot22_comm]
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- **The product of two pairs of the same legs.** -/
theorem mulMap_pairs_merge {k₂₁ : Module.End R (X₂ ⊗[R] Y₁)} {k₁₁ : Module.End R (X₁ ⊗[R] Y₁)}
    {k₂₂ : Module.End R (X₂ ⊗[R] Y₂)} {F₁ : P₁ →ₗ[R] Module.End R N}
    {F₂ : P₂ →ₗ[R] Module.End R N} {m₁ : X₁ ⊗[R] Y₁ →ₗ[R] P₁} {m₂ : X₂ ⊗[R] Y₂ →ₗ[R] P₂}
    (h₂₁ : mulMap f₂ g₁ ∘ₗ k₂₁ = mulMap g₁ f₂ ∘ₗ (TensorProduct.comm R X₂ Y₁).toLinearMap)
    (h₁₁ : mulMap f₁ g₁ ∘ₗ k₁₁ = F₁ ∘ₗ m₁) (h₂₂ : mulMap f₂ g₂ ∘ₗ k₂₂ = F₂ ∘ₗ m₂) :
    mulMap (mulMap f₁ f₂) (mulMap g₁ g₂) ∘ₗ (slot21 k₂₁ * slot11 k₁₁ * slot22 k₂₂) =
      mulMap F₁ F₂ ∘ₗ TensorProduct.map m₁ m₂ ∘ₗ
        (TensorProduct.tensorTensorTensorComm R X₁ X₂ Y₁ Y₂).toLinearMap := by
  rw [mul_assoc, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    mulMap_middle (k' := LinearMap.id) (by rwa [LinearMap.comp_id]), slot21_id]
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [slot11, slot22, LinearMap.comp_apply, Module.End.one_apply, Module.End.mul_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tensorTensorTensorComm_tmul,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, mulMap_tmul, map_tmul]
  rw [← LinearMap.comp_apply (mulMap f₁ g₁), h₁₁, ← LinearMap.comp_apply (mulMap f₂ g₂), h₂₂]
  rfl

end DefectTQFT.FockRosly
