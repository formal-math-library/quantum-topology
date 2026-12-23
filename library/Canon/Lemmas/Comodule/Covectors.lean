import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Dual
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Covectors as elements of the dual comodule

The elements of the dual of a finite-dimensional comodule are the linear forms on the comodule, so
that maps of comodules have transposes and, over a commutative bialgebra, products of linear forms
are elements of the tensor product of the duals.

## Main definitions and results

* `FDComod.covector`: the linear forms on `V` as the elements of its dual.
* `FDComod.rightAdjointMate_covector_symm`: transposes.
* `FDComod.exists_tensor_dual`: products of linear forms.
* `FDComod.coeff_dual`: the coefficients of the dual in the dual basis.
-/

universe u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [CommSemiring A] [Bialgebra k A]

section Pairing

variable (V V' : FDComod k A) [ExactPairing V V']

/-- The evaluation as a bilinear form. -/
def evalForm : V'.carrier →ₗ[k] V.carrier →ₗ[k] k :=
  TensorProduct.curry (Hom.toLinearMap (ε_ V V'))

/-- The evaluation is a perfect pairing. -/
instance isPerfPair_evalForm : (evalForm V V').IsPerfPair := by
  let c : V.carrier ⊗[k] V'.carrier := Hom.toLinearMap (η_ V V') (1 : k)
  have h₁ (y : V'.carrier) :
      TensorProduct.lid k V'.carrier ((evalForm V V' y).rTensor V'.carrier c) = y := by
    have h : (Hom.toLinearMap (ε_ V V')).rTensor V'.carrier
        ((TensorProduct.assoc k _ _ _).symm (y ⊗ₜ[k] c)) = (1 : k) ⊗ₜ[k] ((1 : k) • y) :=
      congrArg (fun f => Hom.toLinearMap f (y ⊗ₜ[k] (1 : k)))
        (ExactPairing.coevaluation_evaluation V V')
    refine Eq.trans (congrArg (TensorProduct.lid k V'.carrier) ?_) ((congrArg _ h).trans (by simp))
    generalize c = c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => rfl
    | add a b ha hb => rw [map_add, ha, hb, TensorProduct.tmul_add, map_add, map_add]
  have h₂ (x : V.carrier) :
      TensorProduct.rid k V.carrier (((evalForm V V').flip x).lTensor V.carrier c) = x := by
    have h : (Hom.toLinearMap (ε_ V V')).lTensor V.carrier
        (TensorProduct.assoc k _ _ _ (c ⊗ₜ[k] x)) = ((1 : k) • x) ⊗ₜ[k] (1 : k) :=
      congrArg (fun f => Hom.toLinearMap f ((1 : k) ⊗ₜ[k] x))
        (ExactPairing.evaluation_coevaluation V V')
    refine Eq.trans (congrArg (TensorProduct.rid k V.carrier) ?_) ((congrArg _ h).trans (by simp))
    generalize c = c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => rfl
    | add a b ha hb => rw [map_add, ha, hb, TensorProduct.add_tmul, map_add, map_add]
  refine .of_injective ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  · rw [← h₁ y, hy, LinearMap.rTensor_zero]
    simp
  · rw [← h₂ x, hx, LinearMap.lTensor_zero]
    simp

end Pairing

variable {V W : FDComod k A} [HasRightDual V] [HasRightDual W]

variable (V) in
/-- **Linear forms on a comodule are the elements of its dual.** -/
def covector : Vᘁ.carrier ≃ₗ[k] Module.Dual k V.carrier :=
  (evalForm V Vᘁ).toPerfPair

/-- **Transposes** of maps of comodules. -/
theorem rightAdjointMate_covector_symm (f : V ⟶ W) (η : Module.Dual k W.carrier) :
    Hom.toLinearMap (fᘁ) ((covector W).symm η) =
      (covector V).symm (η ∘ₗ Hom.toLinearMap f) := by
  refine (covector V).injective (LinearMap.ext fun v => ?_)
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨y, rfl⟩ := (covector W).surjective η
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun g => Hom.toLinearMap g (y ⊗ₜ[k] v)) (rightAdjointMate_comp_evaluation f)

/-- A bilinear form that is a map of comodules comes from a map to the dual. -/
theorem exists_comp_evaluation {X : FDComod k A} (b : X ⊗ V ⟶ 𝟙_ _) :
    ∃ t : X ⟶ Vᘁ, t ▷ V ≫ ε_ V Vᘁ = b := by
  refine ⟨tensorRightHomEquiv X V Vᘁ _ b ≫ (λ_ _).hom, (tensorRightHomEquiv X V Vᘁ _).injective ?_⟩
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable (V W) in
/-- **Products of linear forms** are elements of the tensor product of the duals. -/
theorem exists_tensor_dual [HasRightDual (V ⊗ W)] : ∃ t : (V ⊗ W)ᘁ ⟶ Vᘁ ⊗ Wᘁ,
    ∀ (ξ : Module.Dual k V.carrier) (η : Module.Dual k W.carrier),
      Hom.toLinearMap t ((covector (V ⊗ W)).symm (TensorProduct.dualDistrib k _ _ (ξ ⊗ₜ[k] η))) =
        (covector V).symm ξ ⊗ₜ[k] (covector W).symm η := by
  obtain ⟨t, ht⟩ := exists_comp_evaluation
    (tensorμ Vᘁ Wᘁ V W ≫ (ε_ V Vᘁ ⊗ₘ ε_ W Wᘁ) ≫ (λ_ (𝟙_ (FDComod k A))).hom)
  have h (x : Vᘁ.carrier) (y : Wᘁ.carrier) :
      Hom.toLinearMap t (x ⊗ₜ[k] y) = (covector (V ⊗ W)).symm
        (TensorProduct.dualDistrib k _ _ (covector V x ⊗ₜ[k] covector W y)) := by
    refine (covector (V ⊗ W)).injective (TensorProduct.ext' fun v w => ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun g => Hom.toLinearMap g ((x ⊗ₜ[k] y) ⊗ₜ[k] (v ⊗ₜ[k] w))) ht
  let e := TensorProduct.congr (covector V) (covector W) ≪≫ₗ
    TensorProduct.dualDistribEquiv k V.carrier W.carrier ≪≫ₗ (covector (V ⊗ W)).symm
  have he : Hom.toLinearMap t = e.toLinearMap := TensorProduct.ext' h
  let i : Vᘁ ⊗ Wᘁ ≅ (V ⊗ W)ᘁ := isoOfLinearEquiv e (he ▸ Hom.comm t)
  refine ⟨i.inv, fun ξ η => e.symm_apply_eq.2 ?_⟩
  simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]
  rfl

/-- **The coefficients of the dual** in the dual basis are the antipodes of the coefficients. -/
theorem coeff_dual {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A]
    {V : FDComod k A} [HasRightDual V] {d : ℕ} (b : Module.Basis (Fin d) k V) (i l : Fin d) :
    coeff Vᘁ (b.dualBasis.map (covector V).symm) l i = HopfAlgebra.antipode k (coeff V b i l) := by
  let b' := b.dualBasis.map (covector V).symm
  have h₀ (i j) : evalForm V Vᘁ (b' i) (b j) = if i = j then 1 else 0 := by
    have h : covector V (b' i) = b.dualBasis i := (covector V).apply_symm_apply _
    refine (congrArg (fun f => f (b j)) h).trans ?_
    rw [b.coe_dualBasis, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have h₁ (j) : ∑ l, coeff Vᘁ b' l i * coeff V b l j = if i = j then 1 else 0 := by
    have h := congrArg (TensorProduct.lid k A) (Hom.comm_apply (ε_ V Vᘁ) (b' i ⊗ₜ[k] b j))
    have h₂ : (Vᘁ ⊗ V).coact (b' i ⊗ₜ[k] b j) =
        ∑ l, ∑ m, (b' l ⊗ₜ[k] b m) ⊗ₜ[k] (coeff Vᘁ b' l i * coeff V b m j) := by
      refine (tensorCoact_tmul Vᘁ V (b' i) (b j)).trans ?_
      rw [coact_basis, coact_basis]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mulTensor_tmul]
      exact Finset.sum_comm
    have h₃ (l m) : Hom.toLinearMap (ε_ V Vᘁ) (b' l ⊗ₜ[k] b m) = if l = m then (1 : k) else 0 :=
      h₀ l m
    rw [h₂, h₃] at h
    simp only [map_sum, LinearMap.rTensor_tmul, h₃, TensorProduct.lid_tmul] at h
    refine Eq.trans (h.trans ?_).symm (Eq.trans (TensorProduct.lid_tmul _ _) ?_)
    · exact Finset.sum_congr rfl fun l _ => by simp
    · split_ifs <;> simp
  have hc := isComatrix_coeff V b
  calc coeff Vᘁ b' l i
    _ = ∑ m, coeff Vᘁ b' m i * ∑ j, coeff V b m j * HopfAlgebra.antipode k (coeff V b j l) := by
      simp [hc.sum_mul_antipode]
    _ = ∑ j, (∑ m, coeff Vᘁ b' m i * coeff V b m j) * HopfAlgebra.antipode k (coeff V b j l) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = HopfAlgebra.antipode k (coeff V b i l) := by simp [h₁]

end FDComod
