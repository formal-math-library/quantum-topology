/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Cobordisms
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# A graph functor as a theory with gluing anomaly

The restriction of a symmetric monoidal functor on decorated cobordisms to surfaces without marked
points and cobordisms without ribbons, read on extended X-surfaces and weighted X-cobordisms by
forgetting the maps, is a homotopy quantum field theory with gluing anomaly.

## Main definitions

* `ShortProofs.SurgeryHQFT.rtExtended hZ hfin`: that theory.
-/

open CategoryTheory MonoidalCategory DGGPR HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open DefectTQFT.MappingCylinder
open scoped TensorProduct

universe w v u v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

variable (X x) in
/-- The theory with gluing anomaly of a graph functor with finite dimensional spaces: the maps to
the target are forgotten. -/
def rtExtended (hZ : IsGraphFunctor obj map μ ε)
    (hfin : ∀ S : DecoratedSurface C, S.marks = ∅ → Module.Finite k (obj S)) :
    ExtendedHQFT X x k where
  space M := obj (rtSurface M)
  act f := (operator hZ (rtIso f)).toLinearEquiv
  τ W := (rtMap map W).hom
  finite M := hfin _ rfl
  act_comp f g h e := by
    rw [show rtIso (C := C) h = (rtIso f).trans (rtIso g) from SurfaceIso.ext_apply e,
      operator_trans]
    rfl
  act_isotopic f g e := by rw [operator_rtIso_isotopic hZ f g e]
  tensorIso D := (rtTensor hZ D).symm.toLinearEquiv
  tensorIso_natural D D' f g h hi hj := by
    refine congrArg ModuleCat.Hom.hom (show (operator hZ (rtIso h)).hom ≫ (rtTensor hZ D').inv =
      (rtTensor hZ D).inv ≫ ((operator hZ (rtIso f)).hom ⊗ₘ (operator hZ (rtIso g)).hom) from ?_)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact rtTensor_natural hZ D D' f g h hi hj
  tensorIso_swap D D' hi hj := by
    refine congrArg ModuleCat.Hom.hom
      (show (rtTensor hZ D').inv = (rtTensor hZ D).inv ≫ (β_ _ _).hom from ?_)
    rw [Iso.eq_inv_comp, Iso.comp_inv_eq, rtTensor_swap hZ D D' hi hj]
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ := by
    refine congrArg ModuleCat.Hom.hom (show (rtTensor hZ D₂).inv ≫ (rtTensor hZ D₁).inv ▷ _ ≫
      (α_ _ _ _).hom = (rtTensor hZ E₂).inv ≫ _ ◁ (rtTensor hZ E₁).inv from ?_)
    rw [Iso.inv_comp_eq, ← cancel_epi ((rtTensor hZ D₁).hom ▷ _), hom_inv_whiskerRight_assoc,
      ← Category.assoc _ (rtTensor hZ D₂).hom, rtTensor_assoc hZ D₁ D₂ E₁ E₂ h₁ h₂ h₃]
    simp
  unitIso M hM := (rtUnit hZ M hM).symm.toLinearEquiv
  tensorIso_unit_right {M N L} D hN e he := by
    refine congrArg ModuleCat.Hom.hom (show (rtTensor hZ D).inv ≫ _ ◁ (rtUnit hZ N hN).inv ≫
      (ρ_ _).hom = (operator hZ (rtIso e)).inv from ?_)
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, ← cancel_epi (_ ◁ (rtUnit hZ N hN).hom),
      rtTensor_unit_right hZ D hN e he]
    simp
  tensorIso_unit_left {M N L} D hM e he := by
    refine congrArg ModuleCat.Hom.hom (show (rtTensor hZ D).inv ≫ (rtUnit hZ M hM).inv ▷ _ ≫
      (λ_ _).hom = (operator hZ (rtIso e)).inv from ?_)
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, ← cancel_epi ((rtUnit hZ M hM).hom ▷ _),
      rtTensor_unit_left hZ D hM e he]
    simp
  τ_natural F := congrArg ModuleCat.Hom.hom (rtMap_natural hZ F)
  τ_disjointUnion D D₀ D₁ h₀ h₁ hw := by
    refine congrArg ModuleCat.Hom.hom (show rtMap map _ ≫ (rtTensor hZ D₁).inv =
      (rtTensor hZ D₀).inv ≫ (rtMap map _ ⊗ₘ rtMap map _) from ?_)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact rtMap_union hZ D D₀ D₁ h₀ h₁ hw
  τ_gluing f g e₀ e₁ h₀ h₁ h :=
    congrArg ModuleCat.Hom.hom (rtMap_gluing hZ f g e₀ e₁ h₀ h₁ h)
  τ_cylinder Z e₀ e₁ h₀ h₁ hw :=
    congrArg ModuleCat.Hom.hom (rtMap_cylinder hZ Z e₀ e₁ h₀ h₁ hw)
  τ_homotopy W g h₀ h₁ _ e₀ e₁ he₀ he₁ := by
    refine congrArg ModuleCat.Hom.hom
      (show (operator hZ (rtIso e₀)).hom ≫ rtMap map _ = rtMap map W ≫ _ from ?_)
    exact map_plain_natural hZ rfl rfl rfl rfl rfl _ _ (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _)
      (fun y => (cobordismBordism_inCollar W.toXCobordism y).trans
        ((congrArg W.toXCobordism.incl₀ (he₀ y).symm).trans (cobordismBordism_inCollar _ _).symm))
      fun y => (cobordismBordism_outCollar W.toXCobordism y).trans
        ((congrArg W.toXCobordism.incl₁ (he₁ y).symm).trans (cobordismBordism_outCollar _ _).symm)

end ShortProofs.SurgeryHQFT

end
