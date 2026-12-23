/-
Bimodule categories restricted along monoidal functors.
-/
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.PrTensor.Bimodule

/-!
# Bimodule categories restricted along monoidal functors

A cocontinuous linear monoidal functor turns a bimodule category over its target into one over
its source. Restricted on the left, the identity bimodule category of the target is the bimodule
category of the functor; restricted on the right, the one read backwards.

* `BraidedDualizability.TensBridge.restrictLeft`, `restrictRight`: the restricted bimodule
  categories.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {A B A' B' : TensCat k}

/-- A bimodule category with left action restricted along a monoidal functor. -/
@[instance_reducible]
def restrictLeftBimodule (F : A'.carrier ⥤ A.carrier) [F.Monoidal] (M : BimodCatB A B) :
    letI := Canon.restrictLeftAction F M.carrier
    TensorCat.BimoduleCategory A'.carrier B.carrier M.carrier :=
  letI := Canon.restrictLeftAction F M.carrier
  { middleAssocIso := fun a m b => TensorCat.BimoduleCategory.middleAssocIso (F.obj a) m b
    middleAssocIso_hom_naturality := fun f g h =>
      TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (F.map f) g h
    pentagon_left := fun a a' m b => by
      change ((δ F a a' ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj a') m).hom) ⊵ᵣ b) ≫ _ ≫ _ =
        (TensorCat.BimoduleCategory.middleAssocIso (F.obj (a ⊗ a')) m b).hom ≫
          δ F a a' ⊵ₗ (m ⊙ᵣ b) ≫ (αₗ (F.obj a) (F.obj a') (m ⊙ᵣ b)).hom
      have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality
        (δ F a a') (𝟙 m) (𝟙 b)
      simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
        MonoidalRightAction.id_actionHomLeft] at h
      rw [← reassoc_of% h, ← TensorCat.BimoduleCategory.pentagon_left,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      rfl
    pentagon_right := fun a m b b' =>
      TensorCat.BimoduleCategory.pentagon_right (F.obj a) m b b'
    triangle_left := fun m b => by
      change (TensorCat.BimoduleCategory.middleAssocIso (F.obj (𝟙_ A'.carrier)) m b).hom ≫
          η F ⊵ₗ (m ⊙ᵣ b) ≫ (λₗ (m ⊙ᵣ b)).hom = (η F ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ b
      have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (η F) (𝟙 m) (𝟙 b)
      simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
        MonoidalRightAction.id_actionHomLeft] at h
      rw [← reassoc_of% h, TensorCat.BimoduleCategory.triangle_left,
        MonoidalRightAction.comp_actionHomLeft]
    triangle_right := fun a m => TensorCat.BimoduleCategory.triangle_right (F.obj a) m }

/-- A bimodule category with right action restricted along a monoidal functor. -/
@[instance_reducible]
def restrictRightBimodule (F : B'.carrier ⥤ B.carrier) [F.Monoidal] (M : BimodCatB A B) :
    letI := Canon.restrictRightAction F M.carrier
    TensorCat.BimoduleCategory A.carrier B'.carrier M.carrier :=
  letI := Canon.restrictRightAction F M.carrier
  { middleAssocIso := fun a m b => TensorCat.BimoduleCategory.middleAssocIso a m (F.obj b)
    middleAssocIso_hom_naturality := fun f g h =>
      TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f g (F.map h)
    pentagon_left := fun a a' m b =>
      TensorCat.BimoduleCategory.pentagon_left a a' m (F.obj b)
    pentagon_right := fun a m b b' => by
      change (TensorCat.BimoduleCategory.middleAssocIso a m (F.obj (b ⊗ b'))).hom ≫
          a ⊴ₗ (m ⊴ᵣ δ F b b' ≫ (αᵣ m (F.obj b) (F.obj b')).hom) =
        ((a ⊙ₗ m) ⊴ᵣ δ F b b' ≫ (αᵣ (a ⊙ₗ m) (F.obj b) (F.obj b')).hom) ≫ _ ≫ _
      have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m)
        (δ F b b')
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom] at h
      rw [MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h,
        TensorCat.BimoduleCategory.pentagon_right, Category.assoc]
      rfl
    triangle_left := fun m b => TensorCat.BimoduleCategory.triangle_left m (F.obj b)
    triangle_right := fun a m => by
      change (TensorCat.BimoduleCategory.middleAssocIso a m (F.obj (𝟙_ B'.carrier))).hom ≫
          a ⊴ₗ (m ⊴ᵣ η F ≫ (ρᵣ m).hom) = (a ⊙ₗ m) ⊴ᵣ η F ≫ (ρᵣ (a ⊙ₗ m)).hom
      have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) (η F)
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom] at h
      rw [MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h,
        TensorCat.BimoduleCategory.triangle_right] }

/-- The bimodule category `M` with left action restricted along `F`. -/
@[reducible]
def restrictLeft (F : A'.carrier ⥤ A.carrier) [F.Monoidal] (hF : IsCocontinuousLinear k F)
    (M : BimodCatB A B) : BimodCatB A' B where
  carrier := M.carrier
  leftAction := Canon.restrictLeftAction F M.carrier
  rightAction := M.rightAction
  bimodule := restrictLeftBimodule F M
  isLocallyPresentable := M.isLocallyPresentable
  leftAction_bilinear :=
    ⟨fun a => M.leftAction_bilinear.1 (F.obj a), fun m => hF.comp k (M.leftAction_bilinear.2 m)⟩
  rightAction_bilinear := M.rightAction_bilinear

/-- The bimodule category `M` with right action restricted along `F`. -/
@[reducible]
def restrictRight (F : B'.carrier ⥤ B.carrier) [F.Monoidal] (hF : IsCocontinuousLinear k F)
    (M : BimodCatB A B) : BimodCatB A B' where
  carrier := M.carrier
  leftAction := M.leftAction
  rightAction := Canon.restrictRightAction F M.carrier
  bimodule := restrictRightBimodule F M
  isLocallyPresentable := M.isLocallyPresentable
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear :=
    ⟨fun b => M.rightAction_bilinear.1 (F.obj b), fun m => hF.comp k (M.rightAction_bilinear.2 m)⟩

end BraidedDualizability.TensBridge
