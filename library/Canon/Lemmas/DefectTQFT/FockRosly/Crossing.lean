/-
The inverse crossing of two factors of a product of weight representations.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.DefectTQFT.FockRosly.Braided
import Canon.Lemmas.DefectTQFT.FockRosly.TensorSlot

/-!
# Crossings

The crossing `crossingOp X Y` of the graph algebra has an inverse `crossInv X Y` on `Y ⊗ X`. It is
natural in both factors, passes a product of factors one after the other and, for the braiding of
the R-matrix, is the identity modulo the variable.

## Main definitions

* `DefectTQFT.FockRosly.crossInv`: the inverse crossing.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

section Modules

variable {R : Type*} [CommSemiring R] {A A' C C' D : Type*} [AddCommMonoid A] [Module R A]
  [AddCommMonoid A'] [Module R A'] [AddCommMonoid C] [Module R C] [AddCommMonoid C'] [Module R C']
  [AddCommMonoid D] [Module R D]

/-- Two flips are the identity. -/
private theorem comm_comm' (z : A ⊗[R] C) :
    TensorProduct.comm R C A (TensorProduct.comm R A C z) = z := by
  rw [← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]

/-- A map after the flip of two factors is the flip after the flipped map. -/
private theorem comm_map (f : A →ₗ[R] A') (g : C →ₗ[R] C') (z : A ⊗[R] C) :
    TensorProduct.comm R A' C' (TensorProduct.map f g z) =
      TensorProduct.map g f (TensorProduct.comm R A C z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a c => rfl

/-- A factor passing two factors one after the other, in slots. -/
private theorem comm_pass_right (a : C ⊗[R] A →ₗ[R] A ⊗[R] C) (b : D ⊗[R] A →ₗ[R] A ⊗[R] D)
    (z : C ⊗[R] (D ⊗[R] A)) :
    TensorProduct.comm R A (C ⊗[R] D) (TensorProduct.assoc R A C D (a.rTensor D
        ((TensorProduct.assoc R C A D).symm (b.lTensor C (TensorProduct.assoc R C D A
          ((TensorProduct.assoc R C D A).symm z)))))) =
      (TensorProduct.assoc R C D A).symm (past D ((TensorProduct.comm R A C).toLinearMap ∘ₗ a)
        (((TensorProduct.comm R A D).toLinearMap ∘ₗ b).lTensor C z)) := by
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c u =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction b u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x y =>
      simp only [assoc_symm_tmul, LinearMap.rTensor_tmul, comm_tmul, past_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction a (c ⊗ₜ[R] x) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
      | tmul x' c' => simp

/-- Two factors passing a factor one after the other, in slots. -/
private theorem comm_pass_left (a : C ⊗[R] A →ₗ[R] A ⊗[R] C) (b : C ⊗[R] D →ₗ[R] D ⊗[R] C)
    (z : C ⊗[R] (A ⊗[R] D)) :
    TensorProduct.comm R (A ⊗[R] D) C ((TensorProduct.assoc R A D C).symm (b.lTensor A
        (TensorProduct.assoc R A C D (a.rTensor D ((TensorProduct.assoc R C A D).symm z))))) =
      past A ((TensorProduct.comm R D C).toLinearMap ∘ₗ b)
        (front D ((TensorProduct.comm R A C).toLinearMap ∘ₗ a) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x y =>
      simp only [assoc_symm_tmul, LinearMap.rTensor_tmul, front_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      induction a (c ⊗ₜ[R] x) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul x' c' =>
        simp only [assoc_tmul, LinearMap.lTensor_tmul, comm_tmul, past_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        induction b (c' ⊗ₜ[R] y) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
        | tmul y' c'' => simp

end Modules

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

/-- The inverse of the crossing of `X` over `Y`, on `Y ⊗ X`. -/
def crossInv (X Y : HadicWeightRep Λ B α) : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M) :=
  (TensorProduct.comm ℂ⟦X⟧ X.M Y.M).toLinearMap ∘ₗ (β_ X Y).inv.hom

variable (X Y : HadicWeightRep Λ B α)

@[simp]
theorem crossingOp_crossInv (z : Y.M ⊗[ℂ⟦X⟧] X.M) : crossingOp X Y (crossInv X Y z) = z :=
  (congrArg (fun u => (β_ X Y).hom.hom u) (comm_comm' ((β_ X Y).inv.hom z))).trans
    (LinearMap.congr_fun (congrArg Hom.hom (β_ X Y).inv_hom_id) z)

@[simp]
theorem crossInv_crossingOp (z : Y.M ⊗[ℂ⟦X⟧] X.M) : crossInv X Y (crossingOp X Y z) = z :=
  (congrArg (fun u => TensorProduct.comm ℂ⟦X⟧ X.M Y.M u) (LinearMap.congr_fun
    (congrArg Hom.hom (β_ X Y).hom_inv_id) (TensorProduct.comm ℂ⟦X⟧ Y.M X.M z))).trans
      (comm_comm' z)

variable {X Y}
variable {X' Y' : HadicWeightRep Λ B α}

/-- Inverse crossings are natural in both factors. -/
theorem crossInv_natural (g : X ⟶ X') (h : Y ⟶ Y') (z : Y.M ⊗[ℂ⟦X⟧] X.M) :
    crossInv X' Y' (TensorProduct.map h.hom g.hom z) =
      TensorProduct.map h.hom g.hom (crossInv X Y z) :=
  (congrArg (fun u => TensorProduct.comm ℂ⟦X⟧ X'.M Y'.M u) (LinearMap.congr_fun
    (congrArg Hom.hom (BraidedCategory.braiding_inv_naturality h g)) z)).trans
      (comm_map g.hom h.hom _)

variable (X X' Y Y')

/-- A factor passes a product of two factors one after the other, the last first. -/
theorem crossInv_tensor_right (z : Y.M ⊗[ℂ⟦X⟧] (Y'.M ⊗[ℂ⟦X⟧] X.M)) :
    crossInv X (Y ⊗ Y') ((TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M X.M).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M X.M).symm
        (past Y'.M (crossInv X Y) ((crossInv X Y').lTensor Y.M z)) :=
  (congrArg (fun u => TensorProduct.comm ℂ⟦X⟧ X.M (Y.M ⊗[ℂ⟦X⟧] Y'.M) u) (LinearMap.congr_fun
    (congrArg Hom.hom (BraidedCategory.braiding_tensor_right_inv X Y Y')) _)).trans
      (comm_pass_right _ _ z)

/-- A product of two factors passes a factor one after the other, the first first. -/
theorem crossInv_tensor_left (z : Y.M ⊗[ℂ⟦X⟧] (X.M ⊗[ℂ⟦X⟧] X'.M)) :
    crossInv (X ⊗ X') Y z = past X.M (crossInv X' Y) (front X'.M (crossInv X Y) z) :=
  (congrArg (fun u => TensorProduct.comm ℂ⟦X⟧ (X.M ⊗[ℂ⟦X⟧] X'.M) Y.M u) (LinearMap.congr_fun
    (congrArg Hom.hom (BraidedCategory.braiding_tensor_left_inv X X' Y)) z)).trans
      (comm_pass_left _ _ z)

/-- A factor passes the trivial representation by the identity. -/
theorem crossInv_trivial : crossInv X (trivial Λ B α) = LinearMap.id := by
  refine TensorProduct.ext' fun (r : ℂ⟦X⟧) (x : X.M) => ?_
  refine (congrArg (fun u => TensorProduct.comm ℂ⟦X⟧ X.M ℂ⟦X⟧ u) (LinearMap.congr_fun
    (congrArg Hom.hom (braiding_inv_tensorUnit_right X)) _)).trans ?_
  change TensorProduct.comm ℂ⟦X⟧ X.M ℂ⟦X⟧ ((TensorProduct.rid ℂ⟦X⟧ X.M).symm
    (TensorProduct.lid ℂ⟦X⟧ X.M (r ⊗ₜ[ℂ⟦X⟧] x))) = r ⊗ₜ[ℂ⟦X⟧] x
  rw [lid_tmul, rid_symm_apply, comm_tmul, tmul_smul, smul_tmul', smul_eq_mul, mul_one]

variable {X Y}

/-- For the braiding of the R-matrix a crossing is the identity modulo the variable. -/
theorem crossingOp_sub_mem (hβ : IsRMatrixBraiding (β_ X Y).hom) (z : Y.M ⊗[ℂ⟦X⟧] X.M) :
    crossingOp X Y z - z ∈ varSubmodule (Y.M ⊗[ℂ⟦X⟧] X.M) := by
  have h := (isPartialBraiding_of_isRMatrixBraiding hβ).sub_comm_mem
    (TensorProduct.comm ℂ⟦X⟧ Y.M X.M z)
  rw [comm_comm'] at h
  exact h

/-- For the braiding of the R-matrix an inverse crossing is the identity modulo the variable. -/
theorem crossInv_sub_mem (hβ : IsRMatrixBraiding (β_ X Y).hom) (z : Y.M ⊗[ℂ⟦X⟧] X.M) :
    crossInv X Y z - z ∈ varSubmodule (Y.M ⊗[ℂ⟦X⟧] X.M) := by
  have h := crossingOp_sub_mem hβ (crossInv X Y z)
  rw [crossingOp_crossInv] at h
  simpa using neg_mem h

end DefectTQFT.FockRosly
