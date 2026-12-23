/-
The braidings on the representations of a finite-dimensional Hopf algebra.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.RepBraiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings and universal R-matrices

Let `A` be a finite-dimensional Hopf algebra over a field.  Every braiding on the monoidal category
of its finite-dimensional representations is the braiding of a universal R-matrix, and of exactly
one: the flip of the image of `1 ⊗ 1` under the braiding of the regular representation with itself.

## Main definition and statements

* `Checks.Braidings.tensorOf`: the two-tensor of a braiding.
* `Checks.Braidings.braiding_val`: the braiding is the action of its two-tensor, then the flip.
* `Checks.Braidings.existsUnique_braiding_val_eq`: braidings correspond to universal R-matrices.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct Hopf Hopf.FDRep

namespace Checks.Braidings

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  (b : BraidedCategory (FDRep k A))

/-- The two-tensor of a braiding: the flip of the image of `1 ⊗ 1` under the braiding of the regular
representation with itself. -/
noncomputable def tensorOf : A ⊗[k] A :=
  TensorProduct.comm k A A ((TensorProduct.congr (regularEquiv k A) (regularEquiv k A)).symm
    ((b.braiding (regular k A) (regular k A)).hom.1 (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)))

/-- A braiding is the action of its two-tensor followed by the flip. -/
theorem braiding_val (M N : FDRep k A) :
    (b.braiding M N).hom.1 = braidMap (tensorOf b) M.ρ N.ρ := by
  have h0 : (b.braiding (regular k A) (regular k A)).hom.1
      (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
      braidMap (tensorOf b) (regular k A).ρ (regular k A).ρ
        (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) := by
    rw [braidMap, LinearMap.comp_apply, extTensorRep_regular_apply]
    have h (X : A ⊗[k] A) : (TensorProduct.comm k _ _).toLinearMap
        (TensorProduct.map (regularEquiv k A).toLinearMap (regularEquiv k A).toLinearMap
          (TensorProduct.comm k A A X)) =
        TensorProduct.congr (regularEquiv k A) (regularEquiv k A) X := by
      induction X with
      | zero => simp
      | add X Y hX hY => simp only [map_add, hX, hY]
      | tmul a c => rfl
    rw [tensorOf, h, LinearEquiv.apply_symm_apply]
  refine TensorProduct.ext' fun m n => ?_
  let f := (homRegularEquiv M).symm m
  let g := (homRegularEquiv N).symm n
  have hf : f.1 (regularEquiv k A 1) = m := (homRegularEquiv M).apply_symm_apply m
  have hg : g.1 (regularEquiv k A 1) = n := (homRegularEquiv N).apply_symm_apply n
  have h1 : (f ⊗ₘ g) ≫ (b.braiding M N).hom = (b.braiding _ _).hom ≫ (g ⊗ₘ f) :=
    BraidedCategory.braiding_naturality f g
  have h2 : (b.braiding M N).hom.1 (f.1 (regularEquiv k A 1) ⊗ₜ[k] g.1 (regularEquiv k A 1)) =
      TensorProduct.map g.1 f.1 ((b.braiding (regular k A) (regular k A)).hom.1
        (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)) :=
    LinearMap.congr_fun (congrArg Subtype.val h1) (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)
  have h3 : braidMap (tensorOf b) M.ρ N.ρ
      (f.1 (regularEquiv k A 1) ⊗ₜ[k] g.1 (regularEquiv k A 1)) = _ :=
    LinearMap.congr_fun (braidMap_natural (tensorOf b) f.2 g.2)
      (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)
  rw [← hf, ← hg, h2, h0, h3]
  rfl

/-- The two-tensor of a braiding is invertible. -/
theorem isUnit_tensorOf : IsUnit (tensorOf b) := by
  have hsurj : Function.Surjective
      (extTensorRep (regular k A).ρ (regular k A).ρ (tensorOf b)) := fun y => by
    obtain ⟨x, hx⟩ : ∃ x, (b.braiding (regular k A) (regular k A)).hom.1 x =
        TensorProduct.comm k _ _ y :=
      ⟨_, LinearMap.congr_fun (congrArg Subtype.val
        (b.braiding (regular k A) (regular k A)).inv_hom_id) (TensorProduct.comm k _ _ y)⟩
    rw [braiding_val] at hx
    exact ⟨x, (TensorProduct.comm k _ _).injective hx⟩
  obtain ⟨y, hy⟩ := hsurj (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)
  let e := TensorProduct.congr (regularEquiv k A) (regularEquiv k A)
  obtain ⟨Y, rfl⟩ := e.surjective y
  have hY : e Y = extTensorRep (regular k A).ρ (regular k A).ρ Y
      (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) := (extTensorRep_regular_apply Y).symm
  rw [hY, ← Module.End.mul_apply, ← map_mul, extTensorRep_regular_apply] at hy
  have : IsNoetherianRing (A ⊗[k] A) := IsNoetherianRing.of_finite k _
  exact IsUnit.of_mul_eq_one Y (e.injective hy)

/-- The two-tensor of a braiding exchanges the coproduct and its opposite. -/
theorem tensorOf_mul_comul (x : A) : tensorOf b * Coalgebra.comul x =
    TensorProduct.comm k A A (Coalgebra.comul x) * tensorOf b := by
  have h := (b.braiding (regular k A) (regular k A)).hom.2 x
  rw [braiding_val] at h
  refine extTensorRep_regular_injective (LinearMap.ext fun y =>
    (TensorProduct.comm k _ _).injective ?_)
  rw [map_mul, map_mul]
  refine (LinearMap.congr_fun h y).trans ?_
  exact (LinearMap.congr_fun (comm_comp_extTensorRep_flip (regular k A).ρ (regular k A).ρ
    (Coalgebra.comul x)) _).symm

/-- Two-tensors of algebras that act on `V ⊗ W` are separated by one vector `v ⊗ w`, if the elements
of the algebras are separated by `v` and `w`. -/
theorem extTensorRep_tmul_injective {B C V W : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {β : B →ₐ[k] Module.End k V}
    {γ : C →ₐ[k] Module.End k W} {v : V} {w : W} (hv : Function.Injective fun x => β x v)
    (hw : Function.Injective fun x => γ x w) :
    Function.Injective fun Z => extTensorRep β γ Z (v ⊗ₜ[k] w) := by
  have h : (fun Z => extTensorRep β γ Z (v ⊗ₜ[k] w)) =
      TensorProduct.map (β.toLinearMap.flip v) (γ.toLinearMap.flip w) := funext fun Z => by
    induction Z with
    | zero => simp
    | add Y Z hY hZ => simp only [map_add, LinearMap.add_apply, hY, hZ]
    | tmul x y => simp
  rw [h]
  exact TensorProduct.map_injective_of_flat_flat _ _ hv hw

/-- The elements of the algebra are separated by their action on the unit of the algebra. -/
theorem regular_ρ_one_injective :
    Function.Injective fun x => (regular k A).ρ x (regularEquiv k A 1) := fun x y h => by
  simpa only [regular_ρ_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] using h

/-- The two-tensor of a braiding satisfies `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem comul_fst_tensorOf : (Coalgebra.comul (R := k) (A := A)).rTensor A (tensorOf b) =
    leg13 k (tensorOf b) * leg23 k (tensorOf b) := by
  have key (X : A ⊗[k] A) : extTensorRep (tensorRep (regular k A).ρ (regular k A).ρ)
      (regular k A).ρ X = extTensorRep (extTensorRep (regular k A).ρ (regular k A).ρ)
        (regular k A).ρ (comulFst k A X) := by
    induction X with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul x y => rfl
  have h := congrArg Subtype.val (b.hexagon_reverse (regular k A) (regular k A) (regular k A))
  rw [comp_val, comp_val, comp_val, comp_val, associator_inv_val, whiskerRight_val,
    whiskerLeft_val, braiding_val, braiding_val] at h
  have h2 := congrArg (TensorProduct.assoc k _ _ _) (LinearMap.congr_fun h
    (TensorProduct.assoc k _ _ _
      ((regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) ⊗ₜ[k] regularEquiv k A 1)))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h2
  rw [← comulFst_apply]
  refine extTensorRep_tmul_injective
    (extTensorRep_tmul_injective regular_ρ_one_injective regular_ρ_one_injective)
    regular_ρ_one_injective ((TensorProduct.comm k _ _).injective (Eq.trans ?_ (LinearMap.congr_fun
      (braidMap_rTensor_comp_lTensor _ _ _ (tensorOf b) (tensorOf b)) _)))
  beta_reduce
  rw [← key]
  exact h2

/-- The two-tensor of a braiding satisfies `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem comul_snd_tensorOf : (TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A (tensorOf b)) =
    leg13 k (tensorOf b) * leg12 k (tensorOf b) := by
  have key (X : A ⊗[k] A) : extTensorRep (regular k A).ρ
      (tensorRep (regular k A).ρ (regular k A).ρ) X = extTensorRep (regular k A).ρ
        (extTensorRep (regular k A).ρ (regular k A).ρ)
          (Algebra.TensorProduct.assoc k k k A A A (comulSnd k A X)) := by
    induction X with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul x y => simp [comulSnd]; rfl
  have h := congrArg Subtype.val (b.hexagon_forward (regular k A) (regular k A) (regular k A))
  rw [comp_val, comp_val, comp_val, comp_val, associator_hom_val, whiskerRight_val,
    whiskerLeft_val, braiding_val, braiding_val] at h
  have h2 := congrArg (TensorProduct.assoc k _ _ _).symm (LinearMap.congr_fun h
    ((TensorProduct.assoc k _ _ _).symm
      (regularEquiv k A 1 ⊗ₜ[k] (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1))))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h2
  rw [← comulSnd_apply]
  refine (Algebra.TensorProduct.assoc k k k A A A).injective ?_
  rw [map_mul, assoc_leg13, assoc_leg12]
  refine extTensorRep_tmul_injective regular_ρ_one_injective
    (extTensorRep_tmul_injective regular_ρ_one_injective regular_ρ_one_injective)
    ((TensorProduct.comm k _ _).injective (Eq.trans ?_ (LinearMap.congr_fun
      (braidMap_lTensor_comp_rTensor _ _ _ (tensorOf b) (tensorOf b)) _)))
  beta_reduce
  rw [← key]
  exact h2

/-- Every braiding on the representations of a finite-dimensional Hopf algebra is the action of
exactly one universal R-matrix, followed by the flip. -/
theorem existsUnique_braiding_val_eq : ∃! R : A ⊗[k] A,
    IsUniversalRMatrix k R ∧ ∀ M N : FDRep k A, (b.braiding M N).hom.1 = braidMap R M.ρ N.ρ := by
  refine ⟨tensorOf b, ⟨⟨isUnit_tensorOf b, tensorOf_mul_comul b, comul_fst_tensorOf b,
    comul_snd_tensorOf b⟩, braiding_val b⟩, fun R h => ?_⟩
  exact extTensorRep_regular_injective (LinearMap.ext fun x => (TensorProduct.comm k _ _).injective
    (LinearMap.congr_fun ((h.2 _ _).symm.trans (braiding_val b (regular k A) (regular k A))) x))

end Checks.Braidings
