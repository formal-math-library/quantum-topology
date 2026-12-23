import Canon.Bridge.Proofs.FockRosly.SymbolAction
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Mathlib.Algebra.DirectSum.Module

/-!
# The central factor of the R-matrix of a reductive quantum group

The Cartan part of the universal R-matrix of the formal quantum group sees only the coroots: on
weights `l`, `m` it is the form of `m` projected on the span of the roots and `l`. The rest of
`q ^ (l, m)` is the action on the first factor of the operator `K` of the part of `m` orthogonal to
the roots, which commutes with the quantum group.

## Main definitions

* `Bridge.FockRosly.centralPart`: the part of a weight orthogonal to the roots.
* `Bridge.FockRosly.centralTwist`: `v ⊗ w ↦ K (γ m) v ⊗ w` for `w` of weight `m`.

## Main results

* `Bridge.FockRosly.form_centralPart_root`: the central part is orthogonal to the roots.
* `Bridge.FockRosly.commute_K_symbolAction`: its operator commutes with the symbols.
-/

noncomputable section

open PowerSeries
open scoped TensorProduct

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep hadicPow IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing weightSpace mem_weightSpace ext_of_iSup_weightSpace)
open Canon.FormalQuantumGroup

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι] [Fintype ι]
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α]
  (D : Canon.CartanDatum ι)

/-- The coefficient of the root `α j` in a weight, from the inverse of the Gram matrix. -/
def rootCoefficient (j : ι) : Module.Dual ℂ 𝔥 →ₗ[ℂ] ℂ :=
  ∑ i, ((gramMatrix D.a (scaling B α))⁻¹ i j / (scaling B α j : ℂ)) •
    Module.Dual.eval ℂ 𝔥 (coroot B α i)

/-- The projection of a weight on the span of the roots. -/
def rootPart : Module.Dual ℂ 𝔥 →ₗ[ℂ] Module.Dual ℂ 𝔥 :=
  ∑ j, (rootCoefficient B α D j).smulRight (α j)

/-- The part of a weight orthogonal to the roots. -/
def centralPart : Module.Dual ℂ 𝔥 →ₗ[ℂ] Module.Dual ℂ 𝔥 :=
  LinearMap.id - rootPart B α D

variable {B α D}

/-- The form of a projected weight and a weight is the Cartan part of the R-matrix. -/
theorem form_rootPart (m l : Module.Dual ℂ 𝔥) :
    B (rootPart B α D m) l = 1 / 2 * ∑ i, ∑ j, (gramMatrix D.a (scaling B α))⁻¹ i j *
      (m (coroot B α i) * l (coroot B α j)) := by
  have hd : ∀ j, B (α j) (α j) ≠ 0 := IsCartanForm.root_self_ne_zero (B := B) (α := α)
  simp only [rootPart, rootCoefficient, LinearMap.sum_apply, map_sum, LinearMap.smulRight_apply,
    LinearMap.smul_apply, Module.Dual.eval_apply, smul_eq_mul, map_smul, LinearMap.smul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [form_root_eq B α j l]
  simp only [scaling, Units.val_mk0]
  have := hd j
  field_simp

variable (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ)) (hD : D.IsFiniteType)
include hA hD

/-- The row of a root in the Cartan matrix is a row of the Gram matrix. -/
theorem sum_inverse_gramMatrix_mul (i k : ι) :
    ∑ j, (gramMatrix D.a (scaling B α))⁻¹ i j * (α k (coroot B α j)) =
      if i = k then (scaling B α k : ℂ) else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _
    (isUnit_det_gramMatrix hD (scaling B α))) i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have key : ∀ j, α k (coroot B α j) =
      gramMatrix D.a (scaling B α) j k * (scaling B α k : ℂ) := fun j => by
    rw [root_apply_coroot hA, gramMatrix, Matrix.of_apply, mul_right_comm,
      mul_comm _ (scaling B α k : ℂ), ← scaling_mul_cartan hA j k, mul_comm, ← mul_assoc,
      Units.inv_mul, one_mul]
  simp only [key, ← mul_assoc, ← Finset.sum_mul, h, ite_mul, one_mul, zero_mul]

/-- The central part is orthogonal to the roots. -/
theorem form_centralPart_root (m : Module.Dual ℂ 𝔥) (k : ι) :
    pairing B (α k) (centralPart B α D m) = 0 := by
  have hB := (IsCartanForm.isSymm (B := B) (α := α)).eq (centralPart B α D m) (α k)
  rw [pairing, ← hB, add_self_div_two, centralPart, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, LinearMap.sub_apply, form_rootPart, sub_eq_zero,
    (IsCartanForm.isSymm (B := B) (α := α)).eq m (α k), form_root_eq B α k m]
  simp_rw [fun i j => mul_left_comm ((gramMatrix D.a (scaling B α))⁻¹ i j)
    (m (coroot B α i)) (α k (coroot B α j)), ← Finset.mul_sum,
    sum_inverse_gramMatrix_mul hA hD]
  simp [scaling, mul_ite]
  ring

/-- The coefficients of a root. -/
theorem rootCoefficient_root (k j : ι) :
    rootCoefficient B α D j (α k) = if k = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _
    (isUnit_det_gramMatrix hD (scaling B α))) k) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have key : ∀ i, α k (coroot B α i) =
      gramMatrix D.a (scaling B α) k i * (scaling B α k : ℂ) := fun i => by
    rw [root_apply_coroot hA, gramMatrix, Matrix.of_apply, mul_assoc, Units.inv_mul, mul_one]
  calc rootCoefficient B α D j (α k)
      = (∑ i, gramMatrix D.a (scaling B α) k i * (gramMatrix D.a (scaling B α))⁻¹ i j) *
          ((scaling B α k : ℂ) / scaling B α j) := by
        simp only [rootCoefficient, LinearMap.sum_apply, LinearMap.smul_apply,
          Module.Dual.eval_apply, smul_eq_mul, key, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [h]
        split_ifs with hkj
        · rw [hkj, one_mul, div_self (Units.ne_zero _)]
        · rw [zero_mul]

/-- The central part of a root is zero. -/
theorem centralPart_root (k : ι) : centralPart B α D (α k) = 0 := by
  rw [centralPart, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, rootPart,
    LinearMap.sum_apply, Finset.sum_eq_single k]
  · rw [LinearMap.smulRight_apply, show rootCoefficient B α D k (α k) = 1 from ?_, one_smul]
    rw [rootCoefficient_root hA hD k k, if_pos rfl]
  · intro j _ hj
    rw [LinearMap.smulRight_apply, rootCoefficient_root hA hD k j, if_neg hj.symm, zero_smul]
  · simp

omit hA hD [Fintype ι]

variable {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)]

/-- The operator `K` of a form orthogonal to the roots commutes with the symbols. -/
theorem commute_K_symbolAction (M : HadicWeightRep Λ B α) {μ : Module.Dual ℂ 𝔥}
    (hμ : ∀ i, pairing B (α i) μ = 0) (x : Free ι ℂ) :
    M.K μ ∘ₗ symbolAction M x = symbolAction M x ∘ₗ M.K μ := by
  have hle : Set.range (FreeAlgebra.ι ℂ) ⊆
      (Canon.WeightRepresentation.intertwiner (M.K μ) (symbolAction M) (symbolAction M) :
        Set (Free ι ℂ)) := by
    rintro _ ⟨i | i | i, rfl⟩
    · change M.K μ * symbolAction M (freeH i) = symbolAction M (freeH i) * M.K μ
      rw [symbolAction_H, QuantumGroup.HadicWeightRep.K_mul_H]
    · change M.K μ * symbolAction M (freeE i) = symbolAction M (freeE i) * M.K μ
      rw [symbolAction_E, QuantumGroup.HadicWeightRep.K_mul_E, hμ,
        QuantumGroup.hadicPow_zero, Units.val_one, one_smul]
    · change M.K μ * symbolAction M (freeF i) = symbolAction M (freeF i) * M.K μ
      rw [symbolAction_F, QuantumGroup.HadicWeightRep.K_mul_F, hμ, neg_zero,
        QuantumGroup.hadicPow_zero, Units.val_one, one_smul]
  exact Algebra.adjoin_le hle
    ((FreeAlgebra.adjoin_range_ι ℂ (ι ⊕ ι ⊕ ι)).symm ▸ Algebra.mem_top)

/-- Morphisms commute with the operators `K`. -/
theorem hom_comp_K {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (μ : Module.Dual ℂ 𝔥) :
    f.hom ∘ₗ M.K μ = N.K μ ∘ₗ f.hom := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, M.K_apply μ l v hv, map_smul,
    N.K_apply μ l _ (mem_weightSpace.2 fun x => by
      rw [← LinearMap.comp_apply, ← f.comm_H, LinearMap.comp_apply, mem_weightSpace.1 hv x,
        map_smul])]

/-- Linear maps on a tensor product that agree on tensors of weight vectors are equal. -/
theorem ext_tmul_weight {M N : HadicWeightRep Λ B α} {P : Type*} [AddCommGroup P]
    [Module ℂ⟦X⟧ P] {f g : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] P}
    (h : ∀ l m, ∀ v ∈ weightSpace M.H l, ∀ w ∈ weightSpace N.H m,
      f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g :=
  TensorProduct.ext (ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv =>
    ext_of_iSup_weightSpace N.iSup_weightSpace fun m w hw => h l m v hv w hw)

open scoped Classical in
/-- The weight spaces of a weight representation form an internal direct sum. -/
theorem isInternal_weightSpace (M : HadicWeightRep Λ B α) :
    DirectSum.IsInternal (weightSpace M.H) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨QuantumGroup.HadicWeightRep.iSupIndep_weightSpace M.H, M.iSup_weightSpace⟩

variable (γ : Module.Dual ℂ 𝔥 →ₗ[ℂ] Module.Dual ℂ 𝔥) (M N : HadicWeightRep Λ B α)

open scoped Classical in
/-- The map `v ⊗ w ↦ K (γ m) v ⊗ w` for `w` of weight `m`. -/
def centralTwist : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.lift (LinearMap.flip
    ((DirectSum.toModule ℂ⟦X⟧ _ _ fun m =>
        ((LinearMap.lcomp ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) (M.K (γ m))) ∘ₗ
          (TensorProduct.mk ℂ⟦X⟧ M.M N.M).flip) ∘ₗ (weightSpace N.H m).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace N.H))
        (isInternal_weightSpace N)).symm.toLinearMap))

open scoped Classical in
/-- The twist on a tensor with a weight vector second. -/
theorem centralTwist_tmul (v : M.M) {m : Module.Dual ℂ 𝔥} {w : N.M}
    (hw : w ∈ weightSpace N.H m) : centralTwist γ M N (v ⊗ₜ w) = M.K (γ m) v ⊗ₜ w := by
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace N.H))
      (isInternal_weightSpace N)).symm w =
      DirectSum.lof ℂ⟦X⟧ _ (fun μ => weightSpace N.H μ) m ⟨w, hw⟩ := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    exact (DirectSum.coeLinearMap_of (weightSpace N.H) m ⟨w, hw⟩).symm
  rw [centralTwist, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e, DirectSum.toModule_lof]
  rfl

/-- Opposite twists are inverse to one another. -/
theorem centralTwist_neg_comp : centralTwist (-γ) M N ∘ₗ centralTwist γ M N = LinearMap.id :=
  ext_tmul_weight fun l m v hv w hw => by
    rw [LinearMap.comp_apply, centralTwist_tmul γ M N v hw, centralTwist_tmul (-γ) M N _ hw,
      ← Module.End.mul_apply, ← QuantumGroup.HadicWeightRep.K_add, LinearMap.neg_apply,
      neg_add_cancel, QuantumGroup.HadicWeightRep.K_zero]
    rfl

end Bridge.FockRosly

end
