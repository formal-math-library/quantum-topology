/-
Products of linear forms on weight representations, as morphisms of duals.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.HalfBraiding

/-!
# Merging forms

On the two sides of a product of entries the forms are merged in two ways: at a source leg by the
product of forms, and at a target leg after an inverse crossing, which makes the merge a morphism
`dual W ⊗ dual W' ⟶ dual (W ⊗ W')`. Both ways are associative, natural and the product of forms
modulo the variable.

## Main definitions

* `DefectTQFT.FockRosly.dualHom`: the transpose of a morphism.
* `DefectTQFT.FockRosly.dualTensorHom`: the flipped product of forms, a morphism.
* `DefectTQFT.FockRosly.formMerge`: the two merges of forms.

## Main results

* `DefectTQFT.FockRosly.HalfBraiding.yangBaxter`
* `DefectTQFT.FockRosly.formMerge_assoc`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

/-- A map of two factors on three slots, with the exchanged factors flipped back. -/
private theorem rTensor_assoc_symm {R A C D : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    (c : A ⊗[R] C →ₗ[R] C ⊗[R] A) (u : A ⊗[R] (C ⊗[R] D)) :
    c.rTensor D ((TensorProduct.assoc R A C D).symm u) =
      (TensorProduct.assoc R C A D).symm (TensorProduct.leftComm R A C D
        (front D ((TensorProduct.comm R C A).toLinearMap ∘ₗ c) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x m =>
      rw [assoc_symm_tmul, front_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      induction c (y ⊗ₜ[R] x) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul x' y' => simp

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The transpose of a morphism, as a morphism of duals. -/
def dualHom {W W' : HadicWeightRep Λ B α} (g : W ⟶ W') : dual W' ⟶ dual W where
  hom := LinearMap.dualMap g.hom
  comm_H x := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun v => by
    change -φ (W'.H x (g.hom v)) = -φ (g.hom (W.H x v))
    exact congrArg (fun u => -φ u) (LinearMap.congr_fun (g.comm_H x) v).symm
  comm_E i := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun v => by
    change -φ (W'.E i (W'.K (-α i) (g.hom v))) = -φ (g.hom (W.E i (W.K (-α i) v)))
    rw [← LinearMap.comp_apply g.hom (W.E i), g.comm_E, LinearMap.comp_apply,
      ← LinearMap.comp_apply g.hom (W.K (-α i)), g.comm_K, LinearMap.comp_apply]
  comm_F i := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun v => by
    change -φ (W'.K (α i) (W'.F i (g.hom v))) = -φ (g.hom (W.K (α i) (W.F i v)))
    rw [← LinearMap.comp_apply g.hom (W.K (α i)), g.comm_K, LinearMap.comp_apply,
      ← LinearMap.comp_apply g.hom (W.F i), g.comm_F, LinearMap.comp_apply]

variable (W W' : HadicWeightRep Λ B α)

/-- The product of forms in the opposite order, `ψ ⊗ φ ↦ φ ⊗ ψ`, is a morphism of duals. -/
def dualTensorHom : dual W' ⊗ dual W ⟶ dual (W ⊗ W') where
  hom := TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W'.M) (Module.Dual ℂ⟦X⟧ W.M)).toLinearMap
  comm_H x := TensorProduct.ext' fun (ψ : Module.Dual ℂ⟦X⟧ W'.M) (φ : Module.Dual ℂ⟦X⟧ W.M) =>
    TensorProduct.ext' fun v w => by
      change TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (TensorProduct.comm ℂ⟦X⟧ _ _
          (dualH W' x ψ ⊗ₜ[ℂ⟦X⟧] φ + ψ ⊗ₜ[ℂ⟦X⟧] dualH W x φ)) (v ⊗ₜ[ℂ⟦X⟧] w) =
        -TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ)
          (W.H x v ⊗ₜ[ℂ⟦X⟧] w + v ⊗ₜ[ℂ⟦X⟧] W'.H x w)
      simp only [map_add, LinearMap.add_apply, comm_tmul, dualDistrib_apply, dualH_apply]
      ring
  comm_E i := TensorProduct.ext' fun (ψ : Module.Dual ℂ⟦X⟧ W'.M) (φ : Module.Dual ℂ⟦X⟧ W.M) =>
    TensorProduct.ext' fun v w => by
      change TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (TensorProduct.comm ℂ⟦X⟧ _ _
          (dualE W' i ψ ⊗ₜ[ℂ⟦X⟧] dualK W (α i) φ + ψ ⊗ₜ[ℂ⟦X⟧] dualE W i φ)) (v ⊗ₜ[ℂ⟦X⟧] w) =
        -TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ)
          (W.E i (W.K (-α i) v) ⊗ₜ[ℂ⟦X⟧] W'.K (α i) (W'.K (-α i) w) +
            W.K (-α i) v ⊗ₜ[ℂ⟦X⟧] W'.E i (W'.K (-α i) w))
      rw [← Module.End.mul_apply (W'.K (α i)), ← K_add, add_neg_cancel, K_zero,
        Module.End.one_apply]
      simp only [map_add, LinearMap.add_apply, comm_tmul, dualDistrib_apply]
      change φ (W.K (-α i) v) * -ψ (W'.E i (W'.K (-α i) w)) +
        -φ (W.E i (W.K (-α i) v)) * ψ w = _
      ring
  comm_F i := TensorProduct.ext' fun (ψ : Module.Dual ℂ⟦X⟧ W'.M) (φ : Module.Dual ℂ⟦X⟧ W.M) =>
    TensorProduct.ext' fun v w => by
      change TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (TensorProduct.comm ℂ⟦X⟧ _ _
          (dualF W' i ψ ⊗ₜ[ℂ⟦X⟧] φ + dualK W' (-α i) ψ ⊗ₜ[ℂ⟦X⟧] dualF W i φ))
            (v ⊗ₜ[ℂ⟦X⟧] w) =
        -TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ)
          (TensorProduct.map (W.K (α i)) (W'.K (α i))
            (W.F i v ⊗ₜ[ℂ⟦X⟧] w + W.K (-α i) v ⊗ₜ[ℂ⟦X⟧] W'.F i w))
      simp only [map_add, LinearMap.add_apply, comm_tmul, dualDistrib_apply, map_tmul]
      rw [← Module.End.mul_apply (W.K (α i)) (W.K (-α i)), ← K_add, add_neg_cancel, K_zero,
        Module.End.one_apply]
      change φ v * -ψ (W'.K (α i) (W'.F i w)) +
        -φ (W.K (α i) (W.F i v)) * ψ (W'.K (-(-α i)) w) = _
      rw [neg_neg]
      ring

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- **The Yang–Baxter equation of a half braiding and a crossing.** -/
theorem HalfBraiding.yangBaxter {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (P : HalfBraiding Λ B α M) (X Y : HadicWeightRep Λ B α)
    (z : Y.M ⊗[ℂ⟦X⟧] (X.M ⊗[ℂ⟦X⟧] M)) :
    (P.map X).lTensor Y.M (past X.M (P.map Y) (front M (crossInv X Y) z)) =
      front M (crossInv X Y) (past X.M (P.map Y) ((P.map X).lTensor Y.M z)) := by
  have h := P.natural (β_ X Y).inv ((TensorProduct.assoc ℂ⟦X⟧ Y.M X.M M).symm z)
  have hw : ∀ u : Y.M ⊗[ℂ⟦X⟧] (X.M ⊗[ℂ⟦X⟧] M),
      (β_ X Y).inv.hom.rTensor M ((TensorProduct.assoc ℂ⟦X⟧ Y.M X.M M).symm u) =
        (TensorProduct.assoc ℂ⟦X⟧ X.M Y.M M).symm
          (TensorProduct.leftComm ℂ⟦X⟧ Y.M X.M M (front M (crossInv X Y) u)) :=
    fun u => rTensor_assoc_symm (β_ X Y).inv.hom u
  have h2 := h
  rw [show P.map (Y ⊗ X) ((TensorProduct.assoc ℂ⟦X⟧ Y.M X.M M).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ Y.M X.M M).symm (past X.M (P.map Y) ((P.map X).lTensor Y.M z))
    from P.tensor Y X z] at h2
  have h3 := (congrArg (P.map (X ⊗ Y)) (hw z)).symm.trans (h2.trans (hw _))
  have h4 := (LinearEquiv.injective _) ((P.tensor X Y _).symm.trans h3)
  rw [← HalfBraiding.leftComm_past, ← HalfBraiding.leftComm_lTensor] at h4
  exact LinearEquiv.injective _ h4

/-- The two merges of forms: at a source leg (`false`) the product, at a target leg (`true`) the
product after an inverse crossing. -/
def formMerge : Bool →
    Module.Dual ℂ⟦X⟧ W.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W'.M →ₗ[ℂ⟦X⟧]
      Module.Dual ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)
  | false => TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
  | true => TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M ∘ₗ crossInv (dual W') (dual W)

/-- The merge at a target leg, as a morphism. -/
def formMergeHom : dual W ⊗ dual W' ⟶ dual (W ⊗ W') :=
  (β_ (dual W') (dual W)).inv ≫ dualTensorHom W W'

variable {W W'}

/-- The merges are natural. -/
theorem formMerge_natural (b : Bool) {V V' : HadicWeightRep Λ B α} (g : W ⟶ V) (g' : W' ⟶ V')
    (u : Module.Dual ℂ⟦X⟧ V.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ V'.M) :
    formMerge W W' b (TensorProduct.map (LinearMap.dualMap g.hom) (LinearMap.dualMap g'.hom) u) =
      LinearMap.dualMap (TensorProduct.map g.hom g'.hom) (formMerge V V' b u) := by
  have hdd : ∀ u : Module.Dual ℂ⟦X⟧ V.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ V'.M,
      TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
          (TensorProduct.map (LinearMap.dualMap g.hom) (LinearMap.dualMap g'.hom) u) =
        LinearMap.dualMap (TensorProduct.map g.hom g'.hom)
          (TensorProduct.dualDistrib ℂ⟦X⟧ V.M V'.M u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul φ ψ => exact TensorProduct.ext' fun v w => by simp
  cases b
  · exact hdd u
  · exact (congrArg (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M)
      (crossInv_natural (dualHom g') (dualHom g) u)).trans (hdd _)

/-- Products of forms are associative. -/
theorem dualDistrib_assoc {U V N : Type*} [AddCommGroup U] [Module ℂ⟦X⟧ U] [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [AddCommGroup N] [Module ℂ⟦X⟧ N]
    (u : Module.Dual ℂ⟦X⟧ U ⊗[ℂ⟦X⟧] (Module.Dual ℂ⟦X⟧ V ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ N)) :
    LinearMap.dualMap (TensorProduct.assoc ℂ⟦X⟧ U V N).toLinearMap
        (TensorProduct.dualDistrib ℂ⟦X⟧ U (V ⊗[ℂ⟦X⟧] N)
          ((TensorProduct.dualDistrib ℂ⟦X⟧ V N).lTensor _ u)) =
      TensorProduct.dualDistrib ℂ⟦X⟧ (U ⊗[ℂ⟦X⟧] V) N
        ((TensorProduct.dualDistrib ℂ⟦X⟧ U V).rTensor _
          ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul φ u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul ψ χ => exact TensorProduct.ext_threefold fun v w x => by simp [mul_assoc]

variable (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
include hβ

/-- **The merges are associative.** -/
theorem formMerge_assoc (b : Bool) (W W' W'' : HadicWeightRep Λ B α)
    (u : Module.Dual ℂ⟦X⟧ W.M ⊗[ℂ⟦X⟧]
      (Module.Dual ℂ⟦X⟧ W'.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W''.M)) :
    LinearMap.dualMap (TensorProduct.assoc ℂ⟦X⟧ W.M W'.M W''.M).toLinearMap
        (formMerge W (W' ⊗ W'') b ((formMerge W' W'' b).lTensor _ u)) =
      formMerge (W ⊗ W') W'' b ((formMerge W W' b).rTensor _
        ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm u)) := by
  cases b
  · exact dualDistrib_assoc u
  · -- move the outer crossings inside by naturality
    have hl : crossInv (dual (W' ⊗ W'')) (dual W) ((formMerge W' W'' true).lTensor _ u) =
        (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W''.M).lTensor _
          ((crossInv (dual W'') (dual W')).lTensor _
            (past (dual W').M (crossInv (dual W'') (dual W))
              (front (dual W'').M (crossInv (dual W') (dual W)) u))) := by
      have e := (crossInv_natural (formMergeHom W' W'') (𝟙 (dual W)) u).trans
        (congrArg _ (crossInv_tensor_left (dual W') (dual W) (dual W'') u))
      exact e.trans (LinearMap.lTensor_comp_apply (dual W).M (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W''.M)
        (crossInv (dual W'') (dual W')) _)
    have hr : crossInv (dual W'') (dual (W ⊗ W')) ((formMerge W W' true).rTensor _
          ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm u)) =
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M).rTensor _
          ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm (front (dual W'').M (crossInv (dual W') (dual W))
            (past (dual W').M (crossInv (dual W'') (dual W))
              ((crossInv (dual W'') (dual W')).lTensor _ u)))) := by
      have e := (crossInv_natural (𝟙 (dual W'')) (formMergeHom W W')
          ((TensorProduct.assoc ℂ⟦X⟧ (dual W).M (dual W').M (dual W'').M).symm u)).trans
        (congrArg _ (crossInv_tensor_right (dual W'') (dual W) (dual W') u))
      refine e.trans ?_
      refine (LinearMap.rTensor_comp_apply (dual W'').M (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M)
        (crossInv (dual W') (dual W)) _).trans (congrArg _ ?_)
      exact (LinearEquiv.symm_apply_apply _ _).symm
    refine (congrArg (fun z => LinearMap.dualMap
      (TensorProduct.assoc ℂ⟦X⟧ W.M W'.M W''.M).toLinearMap
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M (W'.M ⊗[ℂ⟦X⟧] W''.M) z)) hl).trans ?_
    refine (dualDistrib_assoc _).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => TensorProduct.dualDistrib ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M) W''.M z)
      hr).symm
    exact congrArg (fun z => TensorProduct.dualDistrib ℂ⟦X⟧ _ _
      ((TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M).rTensor _
        ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm z)))
      ((HalfBraiding.ofRep hβ (dual W'')).yangBaxter (dual W') (dual W) u)

/-- The merges are the product of forms modulo the variable. -/
theorem formMerge_sub_mem (b : Bool)
    (u : Module.Dual ℂ⟦X⟧ W.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W'.M) :
    formMerge W W' b u - TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M u ∈ varSubmodule _ := by
  cases b
  · simp [formMerge]
  · have h := map_mem_varSubmodule (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M)
      (crossInv_sub_mem (hβ (dual W') (dual W)) u)
    exact Eq.mp (congrArg (· ∈ varSubmodule _)
      (LinearMap.map_sub (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M)
        (crossInv (dual W') (dual W) u) u)) h

end DefectTQFT.FockRosly
