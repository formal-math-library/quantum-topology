import Canon.Bridge.Proofs.DrinfeldCategory.CasimirAction
import Canon.Bridge.Proofs.DrinfeldCategory.Functor
import Canon.Lemmas.DrinfeldCategory.Standard

/-!
# Tensor products of formal representations as tensor products of weight representations

The extension of a tensor product of constant terms is the tensor product of the extensions. On
formal representations this identification is an isomorphism of weight representations, natural in
both factors and compatible with the unit constraints.

## Main definitions

* `Bridge.FormalRep.IsGroupMatch.tensorIso`: the tensor product.
* `Bridge.FormalRep.IsGroupMatch.unitIso`: the unit.
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup

open scoped TensorProduct Matrix.Norms.L2Operator
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Bridge.FormalRep

open Canon.SerreAlgebra (genE genF)
open Canon.WeightRepresentation (isoOfLinearEquiv lieAction lieAction_gen lieAction_tensor
  leftUnitor rightUnitor tensorHom)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Canon.WeightRepresentation.endAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- A tensor product acts on the constant terms factor by factor. -/
theorem classicalAction_tensorObj (X Y : TopologicallyFreeLieModule ℂ (lieAlgebra G))
    (A : lieAlgebra G) :
    classicalAction (TopologicallyFreeLieModule.tensorObj X Y) A =
      (classicalAction X A).rTensor Y.V + (classicalAction Y A).lTensor X.V := by
  refine (congrArg (PowerSeries.constantCoeff (R := Module.End ℂ (X.V ⊗[ℂ] Y.V)))
    (TopologicallyFreeLieModule.tensorObj_ρ_apply X Y A)).trans ?_
  rw [map_add, TopologicallyFreeLieModule.constantCoeff_mapAlgHom,
    TopologicallyFreeLieModule.constantCoeff_mapAlgHom]
  rfl

/-- The tensor product of two formal representations. -/
noncomputable abbrev tensorObj (V W : (IsFormalRep G).FullSubcategory) :
    (IsFormalRep G).FullSubcategory :=
  TopologicallyFreeLieModule.IsDrinfeldCategory.tensorObj (isFormalRep_tensorObj G) V W

/-- The unit has the zero action. -/
theorem classicalAction_unit (A : lieAlgebra G) :
    classicalAction (TopologicallyFreeLieModule.unit ℂ (lieAlgebra G)) A = 0 := by
  show PowerSeries.constantCoeff ((TopologicallyFreeLieModule.unit ℂ (lieAlgebra G)).ρ A) = _
  rw [TopologicallyFreeLieModule.unit_ρ_apply, map_zero]

/-- If an isomorphism maps each member of a spanning family into the member of an independent
family, then its inverse maps back. -/
theorem symm_mem_of_map_mem {S M N ι : Type*} [Ring S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {P : ι → Submodule S M} {Q : ι → Submodule S N} (e : M ≃ₗ[S] N)
    (hQ : iSupIndep Q) (hP : ⨆ i, P i = ⊤) (he : ∀ i, ∀ a ∈ P i, e a ∈ Q i) :
    ∀ i, ∀ b ∈ Q i, e.symm b ∈ P i := by
  intro i
  have hle : ∀ j, (P j).map e.toLinearMap ≤ Q j := fun j => Submodule.map_le_iff_le_comap.2 (he j)
  have hsup : (P i).map e.toLinearMap ⊔ ⨆ (j) (_ : j ≠ i), Q j = ⊤ := by
    refine eq_top_iff.2 ?_
    calc (⊤ : Submodule S N) = (⨆ j, P j).map e.toLinearMap := by
          rw [hP, Submodule.map_top, LinearEquiv.range]
      _ ≤ _ := by
          rw [Submodule.map_iSup]
          refine iSup_le fun j => ?_
          rcases eq_or_ne j i with rfl | hj
          · exact le_sup_left
          · exact (hle j).trans (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl))
  have key : Q i ≤ (P i).map e.toLinearMap := by
    have h := sup_inf_assoc_of_le (⨆ (j) (_ : j ≠ i), Q j) (hle i)
    rw [hsup, top_inf_eq, inf_comm, (hQ i).eq_bot, sup_bot_eq] at h
    exact h.le
  intro b hb
  obtain ⟨a, ha, rfl⟩ := key hb
  simpa using ha

variable (G) in
/-- The unit among the formal representations of a group. -/
def formalUnit :
    (IsFormalRep G).FullSubcategory :=
  ⟨TopologicallyFreeLieModule.unit ℂ (lieAlgebra G), isFormalRep_unit G⟩

/-- A linear map sends zero into every submodule. -/
theorem mem_apply_of_eq_zero {S M N : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    [AddCommMonoid N] [Module S N] (f : M →ₗ[S] N) {x : M} (hx : x = 0) (p : Submodule S N) :
    f x ∈ p := by
  rw [hx, map_zero]
  exact zero_mem _

section Distrib

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Maps acting on each factor of two extensions act on the extension of the tensor product. -/
theorem rTensor_add_lTensor_distrib (f : Module.End ℂ V) (f' : Module.End ℂ W)
    (x : PowerSeries ℂ ⊗[ℂ] (V ⊗[ℂ] W)) :
    ((f.baseChange (PowerSeries ℂ)).rTensor (PowerSeries ℂ ⊗[ℂ] W) +
        (f'.baseChange (PowerSeries ℂ)).lTensor (PowerSeries ℂ ⊗[ℂ] V))
          (distribBaseChange ℂ (PowerSeries ℂ) V W x) =
      distribBaseChange ℂ (PowerSeries ℂ) V W
        ((f.rTensor W + f'.lTensor V).baseChange (PowerSeries ℂ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | tmul p u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, map_add, map_add]
    | tmul v w => simp [LinearMap.baseChange_add]

end Distrib

variable {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- The tensor product of two weight vectors has the sum of the weights. -/
theorem tmul_mem_weightEigen {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V} {σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ W}
    {σ'' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W)}
    (hσ : ∀ A, σ'' A = (σ A).rTensor W + (σ' A).lTensor V) {a b : Y} {p : V} {q : W}
    (hp : p ∈ weightEigen φ σ a) (hq : q ∈ weightEigen φ σ' b) :
    p ⊗ₜ[ℂ] q ∈ weightEigen φ σ'' (a + b) :=
  mem_weightEigen.2 fun z => by
    rw [hσ, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      mem_weightEigen.1 hp, mem_weightEigen.1 hq, map_add, LinearMap.add_apply, add_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- A zero action has weight zero alone. -/
theorem weightEigen_of_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V} (hσ : ∀ A, σ A = 0) (hφ : Function.Injective φ)
    (μ : Y) (v : V) : v ∈ weightEigen φ σ μ ↔ μ = 0 ∨ v = 0 := by
  rw [mem_weightEigen]
  simp only [hσ, LinearMap.zero_apply, eq_comm (a := (0 : V)), smul_eq_zero]
  refine ⟨fun hv => or_iff_not_imp_right.2 fun hv0 => hφ ?_, fun hv y => ?_⟩
  · rw [map_zero]
    exact LinearMap.ext fun y => (hv y).resolve_right hv0
  · rcases hv with rfl | hv
    · simp
    · exact Or.inr hv

namespace IsGroupMatch

variable (h : IsGroupMatch G T κ R B φ Ψ)
  (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))

include h

/-- Serre's Lie algebra acts on the image of a formal representation by the extended action. -/
theorem lieAction_toWeightFunctor (X : (IsFormalRep G).FullSubcategory) (a : D.lieAlgebra ℂ) :
    lieAction ((h.toWeightFunctor hw).obj X) a =
      (classicalAction X.obj (Ψ a)).baseChange (PowerSeries ℂ) :=
  h.lieAction_formalObj (hw _ X.property) a

/-- A tensor product of images acts as the image of the tensor product. -/
theorem lieAction_tensor_toWeightFunctor (V W : (IsFormalRep G).FullSubcategory)
    (a : D.lieAlgebra ℂ) (x : PowerSeries ℂ ⊗[ℂ] (V.obj.V ⊗[ℂ] W.obj.V)) :
    lieAction (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W)) a (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V x) =
      distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V
        ((classicalAction (tensorObj V W).obj (Ψ a)).baseChange (PowerSeries ℂ) x) := by
  rw [lieAction_tensor, h.lieAction_toWeightFunctor hw, h.lieAction_toWeightFunctor hw,
    show classicalAction (tensorObj V W).obj (Ψ a) = _ from classicalAction_tensorObj _ _ _]
  exact rTensor_add_lTensor_distrib _ _ x

/-- The identification of the tensor product of images with the image of the tensor product takes
weights to weights. -/
theorem distribBaseChange_symm_mem {V W : (IsFormalRep G).FullSubcategory} (μ : Y)
    (w : (PowerSeries ℂ ⊗[ℂ] V.obj.V) ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] W.obj.V))
    (hmem : w ∈ ((h.toWeightFunctor hw).obj V).tensorWeightSpace
      ((h.toWeightFunctor hw).obj W) μ) :
    (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm w ∈
      ((h.toWeightFunctor hw).obj (tensorObj V W)).weightSpace μ := by
  refine (Canon.WeightRepresentation.tensorWeightSpace_le _ _
    (N := (((h.toWeightFunctor hw).obj (tensorObj V W)).weightSpace μ).comap
      (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm.toLinearMap)
    fun a b e x hx y hy => ?_) hmem
  refine (h.classicalRep _ (hw _ V.property)).mem_of_mem_baseChangeWeightSpace (PowerSeries ℂ)
    (N := ((h.toWeightFunctor hw).obj (tensorObj V W)).weightSpace μ)
    ((distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm.toLinearMap ∘ₗ
      (TensorProduct.mk (PowerSeries ℂ) ((h.toWeightFunctor hw).obj V).space
        ((h.toWeightFunctor hw).obj W).space).flip y) (fun p hp => ?_) hx
  refine (h.classicalRep _ (hw _ W.property)).mem_of_mem_baseChangeWeightSpace (PowerSeries ℂ)
    (N := ((h.toWeightFunctor hw).obj (tensorObj V W)).weightSpace μ)
    ((distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm.toLinearMap ∘ₗ
      TensorProduct.mk (PowerSeries ℂ) ((h.toWeightFunctor hw).obj V).space
        ((h.toWeightFunctor hw).obj W).space ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] p))
    (fun q hq => ?_) hy
  have e1 : ∀ (v : V.obj.V) (w : W.obj.V),
      (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm
        (((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v) ⊗ₜ[PowerSeries ℂ] ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] w)) =
          (1 : PowerSeries ℂ) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) := fun v w => by simp
  show (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm _ ∈ _
  refine (e1 p q).symm ▸
    (h.classicalRep _ (hw _ (tensorObj V W).property)).tmul_mem_baseChangeWeightSpace _ 1 ?_
  exact e ▸ tmul_mem_weightEigen
    (fun A => classicalAction_tensorObj V.obj W.obj A) hp hq

/-- The tensor product of the images is the image of the tensor product. -/
def tensorIso (V W : (IsFormalRep G).FullSubcategory) :
    Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W) ≅
      (h.toWeightFunctor hw).obj (tensorObj V W) :=
  (isoOfLinearEquiv (V := (h.toWeightFunctor hw).obj (tensorObj V W))
    (W := Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
      ((h.toWeightFunctor hw).obj W))
    (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V)
    (symm_mem_of_map_mem
      (P := (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W)).weightSpace)
      (M := (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W)).space)
      (N := ((h.toWeightFunctor hw).obj (tensorObj V W)).space)
      (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).symm
      ((h.toWeightFunctor hw).obj (tensorObj V W)).weightSpace_indep
      (Canon.WeightRepresentation.iSup_tensorWeightSpace _ _)
      (fun μ w => h.distribBaseChange_symm_mem hw μ w))
    (h.distribBaseChange_symm_mem hw)
    (fun i x => (congrArg _ (LinearMap.congr_fun ((lieAction_gen _ i).2.1.symm.trans
      (h.lieAction_toWeightFunctor hw (tensorObj V W) _)) x)).trans
        ((h.lieAction_tensor_toWeightFunctor hw V W _ x).symm.trans
          (LinearMap.congr_fun (lieAction_gen _ i).2.1 _)))
    (fun i x => (congrArg _ (LinearMap.congr_fun ((lieAction_gen _ i).2.2.symm.trans
      (h.lieAction_toWeightFunctor hw (tensorObj V W) _)) x)).trans
        ((h.lieAction_tensor_toWeightFunctor hw V W _ x).symm.trans
          (LinearMap.congr_fun (lieAction_gen _ i).2.2 _)))).symm

/-- The image of the unit is the unit. -/
def unitIso :
    Canon.WeightRepresentation.unit R (1 : (PowerSeries ℂ)ˣ) ≅
    (h.toWeightFunctor hw).obj (formalUnit G) :=
  isoOfLinearEquiv
    (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ) (PowerSeries ℂ)).symm
    (fun μ v hv => by
      rcases eq_or_ne μ 0 with rfl | hμ
      · show (v : PowerSeries ℂ) ⊗ₜ[ℂ] (1 : ℂ) ∈ _
        exact (h.classicalRep (classicalAction (formalUnit G).obj)
          (hw _ (formalUnit G).property)).tmul_mem_baseChangeWeightSpace _ v
            ((weightEigen_of_eq_zero classicalAction_unit h.injective 0 _).2 (Or.inl rfl))
      · rw [Canon.WeightRepresentation.unit_weightSpace_eq_bot R 1 hμ, Submodule.mem_bot] at hv
        subst hv
        exact mem_apply_of_eq_zero (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ)
          (PowerSeries ℂ)).symm.toLinearMap rfl _)
    (fun μ w hmem => by
      rcases eq_or_ne μ 0 with rfl | hμ
      · exact Canon.WeightRepresentation.mem_unit_weightSpace_zero R 1 _
      · refine (h.classicalRep (classicalAction (formalUnit G).obj)
          (hw _ (formalUnit G).property)).mem_of_mem_baseChangeWeightSpace
          (PowerSeries ℂ) (N := (Canon.WeightRepresentation.unit R
            (1 : (PowerSeries ℂ)ˣ)).weightSpace μ)
          (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ) (PowerSeries ℂ)).toLinearMap
          (fun v hv => ?_) hmem
        obtain rfl : v = (0 : ℂ) :=
          ((weightEigen_of_eq_zero classicalAction_unit h.injective μ v).1 hv).resolve_left hμ
        exact mem_apply_of_eq_zero (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ)
          (PowerSeries ℂ)).toLinearMap (TensorProduct.tmul_zero _ _) _)
    (fun i x => by
      change (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ) (PowerSeries ℂ)).symm 0 =
        (classicalAction (formalUnit G).obj _).baseChange (PowerSeries ℂ) _
      rw [show ∀ A, classicalAction (formalUnit G).obj A = 0 from classicalAction_unit,
        LinearMap.baseChange_zero, map_zero]
      rfl)
    (fun i x => by
      change (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ) (PowerSeries ℂ)).symm 0 =
        (classicalAction (formalUnit G).obj _).baseChange (PowerSeries ℂ) _
      rw [show ∀ A, classicalAction (formalUnit G).obj A = 0 from classicalAction_unit,
        LinearMap.baseChange_zero, map_zero]
      rfl)

end IsGroupMatch

end Bridge.FormalRep

end
