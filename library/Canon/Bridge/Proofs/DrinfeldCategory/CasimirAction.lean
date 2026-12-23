import Canon.Bridge.Proofs.DrinfeldCategory.CasimirSplit
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.CasimirOperator
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.TensorBaseChange

/-!
# The action of the Casimir tensor on two formal representations

On two modules of the Lie algebra of a reductive group, extended to formal power series, the
extended action of the Casimir tensor is the action of the Casimir tensor of the form on the
lattice of the root datum.

## Main definitions

* `Bridge.FormalRep.pairOp`: a tensor acting on two modules.

## Main results

* `Bridge.FormalRep.IsGroupMatch.isCasimirTensorAction_pairOp`
-/

noncomputable section

open LinearAlgebraicGroup

open scoped TensorProduct Matrix.Norms.L2Operator
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Bridge.FormalRep

open Canon.WeightRepresentation (baseChangeOne lieAction pairAction pairWeightScalar)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Canon.WeightRepresentation.endAlgebra

section PairOp

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The action of a tensor on two modules, factor by factor. -/
def pairOp (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (σ' : g →ₗ⁅ℂ⁆ Module.End ℂ W) :
    g ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map
    ((Module.End.rTensorAlgHom ℂ V W).toLinearMap ∘ₗ σ.toLinearMap)
    ((Module.End.lTensorAlgHom ℂ W V).toLinearMap ∘ₗ σ'.toLinearMap)

/-- The action of a simple tensor. -/
@[simp]
theorem pairOp_tmul (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (σ' : g →ₗ⁅ℂ⁆ Module.End ℂ W) (a b : g) :
    pairOp σ σ' (a ⊗ₜ b) = (σ a).rTensor W * (σ' b).lTensor V := by
  simp only [pairOp, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- Two maps extended to formal power series and applied factor by factor are the extension of
the maps applied factor by factor. -/
theorem rTensor_mul_lTensor_baseChange (f : Module.End ℂ V) (f' : Module.End ℂ W) :
    (f.baseChange (PowerSeries ℂ)).rTensor (PowerSeries ℂ ⊗[ℂ] W) *
        (f'.baseChange (PowerSeries ℂ)).lTensor (PowerSeries ℂ ⊗[ℂ] V) =
      (distribBaseChange ℂ (PowerSeries ℂ) V W).conj
        ((f.rTensor W * f'.lTensor V).baseChange (PowerSeries ℂ)) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (distribBaseChange ℂ (PowerSeries ℂ) V W).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | tmul p u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, map_add, map_add]
    | tmul v w => simp [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

/-- An eigenvector of a map gives an eigenvector of its extension to formal power series, seen on
the tensor product of the extensions. -/
theorem conj_baseChange_tmul {f : Module.End ℂ (V ⊗[ℂ] W)} {c : ℂ} {v : V} {w : W}
    (hf : f (v ⊗ₜ w) = c • (v ⊗ₜ w)) :
    (distribBaseChange ℂ (PowerSeries ℂ) V W).conj (f.baseChange (PowerSeries ℂ))
        (((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] w)) =
      (PowerSeries.C c : PowerSeries ℂ) •
        (((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] w)) := by
  have e : (distribBaseChange ℂ (PowerSeries ℂ) V W)
      ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
        ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] w) := by simp
  rw [← e, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    hf, ← TensorProduct.smul_tmul, PowerSeries.smul_eq_C_mul, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul]

end PairOp

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [DecidableEq I]
  {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {R : Canon.RootDatum D Y} {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ}
  {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)} {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : IsGroupMatch G T κ R B φ Ψ) {V W : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V} {σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ W}
  (hσ : IsWeightDiagonal φ σ) (hσ' : IsWeightDiagonal φ σ')

namespace IsGroupMatch

include h

/-- A module extended to formal power series, as a weight representation at one. -/
abbrev formalObj : Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ) :=
  (h.classicalRep σ hσ).baseChangeOne (PowerSeries ℂ)

/-- Serre's Lie algebra acts on an extended module by the extended action. -/
theorem lieAction_formalObj (a : D.lieAlgebra ℂ) :
    lieAction (h.formalObj hσ) a = (σ (Ψ a)).baseChange (PowerSeries ℂ) := by
  let ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V) :=
    { toFun := fun a => (σ (Ψ a)).baseChange (PowerSeries ℂ)
      map_add' := fun a b => by simp [LinearMap.baseChange_add]
      map_smul' := fun c a => LinearMap.ext fun z => by
        rw [map_smul, map_smul, RingHom.id_apply, Canon.WeightRepresentation.endAlgebra_smul,
          LinearMap.smul_apply]
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
        | tmul p v =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
            TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, PowerSeries.smul_eq_C_mul,
            smul_eq_mul]
      map_lie' := fun {a b} => by
        simp [LieRing.of_associative_ring_bracket, LinearMap.baseChange_sub,
          LinearMap.baseChange_mul] }
  exact LieHom.congr_fun (Canon.SerreAlgebra.lieHom_ext (φ := lieAction (h.formalObj hσ)) (ψ := ψ)
    (fun i => (Canon.WeightRepresentation.lieAction_gen (h.formalObj hσ) i).2.1)
    fun i => (Canon.WeightRepresentation.lieAction_gen (h.formalObj hσ) i).2.2) a

/-- The image of a tensor of Serre's Lie algebra acts by the extended action. -/
theorem pairAction_formalObj (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) :
    pairAction (h.formalObj hσ) (h.formalObj hσ') t =
      (distribBaseChange ℂ (PowerSeries ℂ) V W).conj
        ((pairOp σ σ' (TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap t)).baseChange
          (PowerSeries ℂ)) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.baseChange_zero, map_zero]; rfl
  | add u v hu hv =>
    rw [map_add, map_add, map_add, LinearMap.baseChange_add, map_add, hu, hv]
    rfl
  | tmul a b =>
    rw [Canon.WeightRepresentation.pairAction_tmul, h.lieAction_formalObj hσ,
      h.lieAction_formalObj hσ']
    exact rTensor_mul_lTensor_baseChange (σ (Ψ a)) (σ' (Ψ b)) |>.trans
      (by rw [TensorProduct.map_tmul, pairOp_tmul]; rfl)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ Y)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The tensor of a biadditive function in the torus is that function on weight vectors. -/
theorem pairOp_torusTensor {c : Y → Y → ℂ} (hl : ∀ μ μ' ν, c (μ + μ') ν = c μ ν + c μ' ν)
    (hs : ∀ μ ν, c μ ν = c ν μ) {μ ν : Y} {v : V} {w : W} (hv : v ∈ weightEigen φ σ μ)
    (hw : w ∈ weightEigen φ σ' ν) :
    pairOp σ σ' (h.torusTensor b c) (v ⊗ₜ[ℂ] w) = c μ ν • (v ⊗ₜ[ℂ] w) := by
  simp only [torusTensor, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    pairOp_tmul, Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    mem_weightEigen.1 hv, mem_weightEigen.1 hw, h.weight_dualVector b,
    TensorProduct.tmul_smul, map_smul, TensorProduct.smul_tmul', smul_smul]
  simp only [← TensorProduct.sum_tmul, ← Finset.sum_smul]
  congr 2
  rw [← sum_repr_mul b hl μ ν]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hs (b l) ν, ← sum_repr_mul b hl ν (b l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [hs (b m) (b l)]; ring

/-- **The action of the Casimir tensor.** -/
theorem isCasimirTensorAction_pairOp {s : ℂ} (hs0 : s ≠ 0) :
    Canon.WeightRepresentation.IsCasimirTensorAction (s • B) (h.formalObj hσ) (h.formalObj hσ')
      ((distribBaseChange ℂ (PowerSeries ℂ) V W).conj
        ((pairOp σ σ' (s • LieAlgebra.casimirTensor κ)).baseChange (PowerSeries ℂ))) := by
  classical
  have := h.reductive.free
  have := h.reductive.finite
  have := h.reductive.finiteType.1
  let _ := Fintype.ofFinite I
  have hD := h.reductive.finiteType
  let bY := Module.finBasis ℤ Y
  have hsB : ∀ μ ν, (s • B) μ ν = (s • B) ν μ := fun μ ν => by simp [h.form_symm μ ν]
  have hinj : Function.Injective ((s • B).liftBaseChange ℂ) := by
    have e : (s • B).liftBaseChange ℂ = s • B.liftBaseChange ℂ :=
      TensorProduct.AlgebraTensorModule.ext fun c μ => LinearMap.ext fun ν => by simp
    rw [e]
    exact fun u v e => h.form_injective (smul_right_injective _ hs0 e)
  have hi : ∀ i μ ν, (s • B) (R.reflection i μ) (R.reflection i ν) = (s • B) μ ν :=
    fun i μ ν => by simp [h.form_reflection i μ ν]
  obtain ⟨te, hte, hval⟩ :=
    Canon.WeightRepresentation.exists_casimirData bY hD (s • B) hsB hinj hi
  have hex := Canon.WeightRepresentation.isCasimirTensorAction_pairEval hsB hinj hi hte hval
    (h.formalObj hσ) (h.formalObj hσ')
  obtain ⟨t, hΩ, hsplit⟩ := h.exists_casimir_split bY hD hs0
  refine (congrArg (Canon.WeightRepresentation.IsCasimirTensorAction (s • B) (h.formalObj hσ)
    (h.formalObj hσ')) ?_).mpr hex
  rw [hΩ _ _ _ hex, hsplit, map_add, LinearMap.baseChange_add, map_add,
    ← h.pairAction_formalObj hσ hσ']
  congr 1
  set c := Canon.WeightRepresentation.centralForm R hD (s • B)
  refine (h.formalObj hσ).ext_tensor (h.formalObj hσ')
    (M := (h.formalObj hσ).space ⊗[PowerSeries ℂ] (h.formalObj hσ').space)
    fun μ ν x hx y hy => ?_
  rw [Canon.WeightRepresentation.pairWeightScalar_tmul _ _ _ hx hy]
  set N : Submodule (PowerSeries ℂ)
      ((h.formalObj hσ).space ⊗[PowerSeries ℂ] (h.formalObj hσ').space) :=
    LinearMap.eqLocus ((distribBaseChange ℂ (PowerSeries ℂ) V W).conj
      ((pairOp σ σ' (h.torusTensor bY c)).baseChange (PowerSeries ℂ)))
      (DistribSMul.toLinearMap (PowerSeries ℂ) _ (PowerSeries.C (c μ ν) : PowerSeries ℂ)) with hN
  show x ⊗ₜ[PowerSeries ℂ] y ∈ N
  refine (h.classicalRep σ hσ).mem_of_mem_baseChangeWeightSpace (PowerSeries ℂ) (N := N)
    ((TensorProduct.mk (PowerSeries ℂ) (h.formalObj hσ).space _).flip y) (fun v hv => ?_) hx
  refine (h.classicalRep σ' hσ').mem_of_mem_baseChangeWeightSpace (PowerSeries ℂ) (N := N)
    (TensorProduct.mk (PowerSeries ℂ) (h.formalObj hσ).space (h.formalObj hσ').space
      ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v)) (fun w hw => ?_) hy
  exact conj_baseChange_tmul (h.pairOp_torusTensor bY
    (Canon.WeightRepresentation.centralForm_add hD (s • B))
    (Canon.WeightRepresentation.centralForm_symm hD hsB hinj hi) hv hw)

end IsGroupMatch

end Bridge.FormalRep

end
