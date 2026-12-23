/-
Functors between bimodule categories over vector spaces commute with the action of vector spaces.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.VectSide
import Canon.PrTensor.Bimodule

/-!
# Linearity over vector spaces

* `BraidedDualizability.TensBridge.exists_leftLinearOver_vect`: a cocontinuous linear functor
  commutes with left actions of vector spaces.
* `BraidedDualizability.TensBridge.isBilinearOver_vect`: such a structure is compatible with
  every linearity on the right.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

universe u

variable {k : Type u} [Field k] {E₁ E₂ : TensCat k}
  {M : BimodCatB (BrTensCat.vect k).toTensCat E₁} {Q : BimodCatB (BrTensCat.vect k).toTensCat E₂}
  {F : M.carrier ⥤ Q.carrier}

/-- A cocontinuous linear functor commutes with the left actions of vector spaces. -/
theorem exists_leftLinearOver_vect (hF : IsCocontinuousLinear k F) :
    Nonempty (LeftLinearOver (𝟭 (BrTensCat.vect k).toTensCat.carrier) F) := by
  have h₁ (m : M.carrier) := isCocontinuousLinear_iff.1 ((M.leftAction_bilinear.2 m).comp k hF)
  have h₂ (m : M.carrier) := isCocontinuousLinear_iff.1 (Q.leftAction_bilinear.2 (F.obj m))
  have htr (V' : (BrTensCat.vect k).toTensCat.carrier) (m : M.carrier) := isCocontinuousLinear_iff.1
    (((BrTensCat.vect k).toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 V').comp k
      ((M.leftAction_bilinear.2 m).comp k hF))
  let e (m : M.carrier) : F.obj (𝟙_ (BrTensCat.vect k).toTensCat.carrier ⊙ₗ m) ≅
      𝟙_ (BrTensCat.vect k).toTensCat.carrier ⊙ₗ F.obj m :=
    F.mapIso (λₗ m) ≪≫ (λₗ (F.obj m)).symm
  let a (V : (BrTensCat.vect k).toTensCat.carrier) (m : M.carrier) : F.obj (V ⊙ₗ m) ≅
      V ⊙ₗ F.obj m :=
    (Canon.CocontinuousModule.extendIso (h₁ m) (h₂ m) (e m)).app V
  have a₁ (m : M.carrier) :
      (a (𝟙_ (BrTensCat.vect k).toTensCat.carrier) m).hom = F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv :=
    Canon.CocontinuousModule.extend_app_line (h₁ m) (h₂ m) (e m).hom
  have nl {V V' : (BrTensCat.vect k).toTensCat.carrier} (f : V ⟶ V') (m : M.carrier) :
      F.map (f ⊵ₗ m) ≫ (a V' m).hom = (a V m).hom ≫ f ⊵ₗ F.obj m :=
    (Canon.CocontinuousModule.extendIso (h₁ m) (h₂ m) (e m)).hom.naturality f
  refine ⟨{ iso := a, naturality_left := nl, naturality_right := fun V m m' g => ?_,
            associativity := fun V V' m => ?_, unitality := fun m => ?_ }⟩
  · refine Canon.CocontinuousModule.hom_ext_of_points (h₁ m) (V := V) fun
      (t : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ V) => ?_
    change F.map (t ⊵ₗ m) ≫ F.map (V ⊴ₗ g) ≫ (a V m').hom =
      F.map (t ⊵ₗ m) ≫ (a V m).hom ≫ V ⊴ₗ F.map g
    rw [← F.map_comp_assoc, ← MonoidalLeftAction.action_exchange, F.map_comp_assoc, nl,
      reassoc_of% (nl t m), ← MonoidalLeftAction.action_exchange,
      ← Category.assoc (F.map _) (a _ m').hom, ← Category.assoc (a _ m).hom]
    congr 1
    rw [a₁, a₁, ← F.map_comp_assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      F.map_comp_assoc, Category.assoc]
    simp
  · change (a (V ⊗ V') m).hom ≫ 𝟙 (V ⊗ V') ⊵ₗ F.obj m ≫ (αₗ V V' (F.obj m)).hom =
      F.map (αₗ V V' m).hom ≫ (a V (V' ⊙ₗ m)).hom ≫ V ⊴ₗ (a V' m).hom
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
    refine Canon.CocontinuousModule.hom_ext_of_points (htr V' m) (V := V)
      fun (t : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ V) => ?_
    change F.map ((t ▷ V') ⊵ₗ m) ≫ (a (V ⊗ V') m).hom ≫ (αₗ V V' (F.obj m)).hom =
      F.map ((t ▷ V') ⊵ₗ m) ≫ F.map (αₗ V V' m).hom ≫ (a V (V' ⊙ₗ m)).hom ≫
        V ⊴ₗ (a V' m).hom
    have l₁ : (αₗ (𝟙_ (BrTensCat.vect k).toTensCat.carrier) V' m).hom ≫ (λₗ (V' ⊙ₗ m)).hom =
        (λ_ V').hom ⊵ₗ m := by simp
    have l₂ : (αₗ (𝟙_ (BrTensCat.vect k).toTensCat.carrier) V' (F.obj m)).hom =
        (λ_ V').hom ⊵ₗ F.obj m ≫ (λₗ (V' ⊙ₗ F.obj m)).inv := by simp
    rw [reassoc_of% (nl (t ▷ V') m), MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, F.map_comp]
    rw [← F.map_comp_assoc (αₗ V V' m).inv, Iso.inv_hom_id, F.map_id, Category.id_comp,
      reassoc_of% (nl t (V' ⊙ₗ m)), ← MonoidalLeftAction.action_exchange,
      ← Category.assoc (a _ m).hom, ← Category.assoc
          (a (𝟙_ (BrTensCat.vect k).toTensCat.carrier) (V' ⊙ₗ m)).hom,
      ← Category.assoc (F.map (αₗ _ V' m).hom)]
    congr 1
    rw [l₂, ← reassoc_of% (nl (λ_ V').hom m), a₁ (V' ⊙ₗ m), Category.assoc, ← F.map_comp_assoc,
      l₁, MonoidalLeftAction.actionUnitIso_inv_naturality]
  · change (a (𝟙_ (BrTensCat.vect k).toTensCat.carrier) m).hom ≫
      𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp, a₁, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- Linearity over vector spaces on the left is compatible with every linearity on the right. -/
theorem isBilinearOver_vect {G : E₁.carrier ⥤ E₂.carrier} [G.Monoidal]
    (hF : IsCocontinuousLinear k F) (l : LeftLinearOver (𝟭 (BrTensCat.vect k).toTensCat.carrier) F)
        (r : RightLinearOver G F) :
    IsBilinearOver l r := by
  intro V z x
  have h : Canon.IsCocontinuousLinear k
      (((MonoidalLeftAction.curriedAction (BrTensCat.vect k).toTensCat.carrier M.carrier).flip.obj z
          ⋙
        (MonoidalRightAction.curriedAction E₁.carrier M.carrier).obj x) ⋙ F) :=
    isCocontinuousLinear_iff.1
      (((M.leftAction_bilinear.2 z).comp k (M.rightAction_bilinear.1 x)).comp k hF)
  refine Canon.CocontinuousModule.hom_ext_of_points h (V := V) fun
      (t : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ V) => ?_
  change F.map ((t ⊵ₗ z) ⊵ᵣ x) ≫ F.map (BimoduleCategory.middleAssocIso V z x).hom ≫
      (l.iso V (z ⊙ᵣ x)).hom ≫ V ⊴ₗ (r.iso z x).hom =
    F.map ((t ⊵ₗ z) ⊵ᵣ x) ≫ (r.iso (V ⊙ₗ z) x).hom ≫ (l.iso V z).hom ⊵ᵣ G.obj x ≫
      (BimoduleCategory.middleAssocIso V (F.obj z) (G.obj x)).hom
  have n₁ := BimoduleCategory.middleAssocIso_hom_naturality t (𝟙 z) (𝟙 x)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at n₁
  have n₂ := BimoduleCategory.middleAssocIso_hom_naturality t (𝟙 (F.obj z)) (𝟙 (G.obj x))
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at n₂
  have u₁ (m : M.carrier) : (l.iso (𝟙_ (BrTensCat.vect k).toTensCat.carrier) m).hom =
      F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv := by
    have h := l.unitality m
    rw [← h]
    simp
  rw [← F.map_comp_assoc, n₁, F.map_comp_assoc,
    reassoc_of% (show F.map (t ⊵ₗ (z ⊙ᵣ x)) ≫ (l.iso V (z ⊙ᵣ x)).hom =
      (l.iso (𝟙_ (BrTensCat.vect k).toTensCat.carrier) (z ⊙ᵣ x)).hom ≫
          t ⊵ₗ F.obj (z ⊙ᵣ x) from l.naturality_left t _),
    ← MonoidalLeftAction.action_exchange, reassoc_of% (r.naturality_left (t ⊵ₗ z) x),
    ← MonoidalRightAction.comp_actionHomLeft_assoc,
    show F.map (t ⊵ₗ z) ≫ (l.iso V z).hom =
        (l.iso (𝟙_ (BrTensCat.vect k).toTensCat.carrier) z).hom ≫ t ⊵ₗ F.obj z from
      l.naturality_left t z,
    MonoidalRightAction.comp_actionHomLeft_assoc]
  dsimp only [Functor.id_obj] at n₂ ⊢
  rw [n₂]
  simp only [← Category.assoc]
  congr 1
  rw [u₁, u₁, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  have tl : (BimoduleCategory.middleAssocIso (𝟙_ (BrTensCat.vect k).toTensCat.carrier) z x).hom ≫
      (λₗ (z ⊙ᵣ x)).hom =
      (λₗ z).hom ⊵ᵣ x := BimoduleCategory.triangle_left z x
  have tl' : (λₗ (F.obj z)).inv ⊵ᵣ G.obj x ≫
      (BimoduleCategory.middleAssocIso (𝟙_ (BrTensCat.vect k).toTensCat.carrier) (F.obj z)
          (G.obj x)).hom =
        (λₗ (F.obj z ⊙ᵣ G.obj x)).inv := by
    rw [← cancel_mono (λₗ (F.obj z ⊙ᵣ G.obj x)).hom, Category.assoc,
      BimoduleCategory.triangle_left, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Iso.inv_hom_id]
  rw [tl', ← F.map_comp_assoc, tl,
    MonoidalLeftAction.actionUnitIso_inv_naturality (C := (BrTensCat.vect k).toTensCat.carrier)
        (r.iso z x).hom,
    reassoc_of% (r.naturality_left (λₗ z).hom x)]

end BraidedDualizability.TensBridge
