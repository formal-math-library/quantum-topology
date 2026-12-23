/-
Families of arrows restricted along maps of parameters.
-/
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace

/-!
# Families of arrows along maps of parameters

That families of arrows are arrows between constant families is natural in the simplicial set of
parameters.

* `FusionFieldTheory.powerPath_pre`: paths of families along maps of parameters.
* `FusionFieldTheory.powerHomSpace_pre`: arrows between constant families along them.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (swapLeft)

noncomputable section

namespace FusionFieldTheory

variable {K L : SSet.{0}} (f : L ⟶ K)

/-- Paths of families along a map of parameters. -/
theorem powerPath_pre (Z : SSet.{0}) :
    (pre f).app (pathSpace Z) ≫ powerPath L Z =
      powerPath K Z ≫ (ihom Δ[1]).map ((pre f).app Z) := by
  apply uncurry_injective
  rw [uncurry_natural_right, powerPath, powerPath, uncurry_natural_left, uncurry_curry,
    uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, uncurry_curry]
  have hs : ∀ {A B : SSet.{0}} (a : A ⟶ B), L ◁ ((Δ[1] : SSet.{0}) ◁ a) ≫ (swapLeft L Δ[1] B).hom =
      (swapLeft L Δ[1] A).hom ≫ Δ[1] ◁ (L ◁ a) := fun a ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [swapLeft]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]
  have hf : ∀ (A : SSet.{0}), f ▷ ((Δ[1] : SSet.{0}) ⊗ A) ≫ (swapLeft K Δ[1] A).hom =
      (swapLeft L Δ[1] A).hom ≫ Δ[1] ◁ (f ▷ A) := fun A ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [swapLeft]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]
  conv_rhs => rw [← Category.assoc, whisker_exchange, Category.assoc, ← uncurry_eq, uncurry_curry,
    reassoc_of% hf, ← whiskerLeft_comp_assoc]
  rw [reassoc_of% hs, ← whiskerLeft_comp_assoc]
  exact congrArg (fun t ↦ _ ≫ (Δ[1] : SSet.{0}) ◁ t ≫ _)
    ((uncurry_eq _).symm.trans (uncurry_pre f _))

section Pullback

variable {J : Type} [SmallCategory J] {A B H A' B' H' : J ⥤ SSet.{0}} {g₁ : A ⟶ H} {g₂ : B ⟶ H}
  {g₁' : A' ⟶ H'} {g₂' : B' ⟶ H'}

/-- Restricting parameters commutes with maps. -/
@[reassoc]
theorem whiskerLeft_whiskerRight (g : A ⟶ H) :
    Functor.whiskerLeft A (pre f) ≫ Functor.whiskerRight g (ihom L) =
      Functor.whiskerRight g (ihom K) ≫ Functor.whiskerLeft H (pre f) :=
  NatTrans.ext (funext fun j ↦ ((pre f).naturality (g.app j)).symm)

/-- Families of pairs along a map of parameters. -/
theorem powerTensor_pre (α : A ⋙ ihom L ⟶ A') (β : B ⋙ ihom L ⟶ B') :
    Functor.whiskerLeft (A ⊗ B) (pre f) ≫ powerTensor α β =
      powerTensor (Functor.whiskerLeft A (pre f) ≫ α) (Functor.whiskerLeft B (pre f) ≫ β) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, powerTensor_fst, powerTensor_fst, whiskerLeft_whiskerRight_assoc f]
  · rw [Category.assoc, powerTensor_snd, powerTensor_snd, whiskerLeft_whiskerRight_assoc f]

/-- Families of points of a fibre product along a map of parameters. -/
theorem powerHoPullback_pre (a : A ⋙ ihom L ⟶ A') (b : B ⋙ ihom L ⟶ B') (c : H ⋙ ihom L ⟶ H')
    (h₁ : Functor.whiskerRight g₁ (ihom L) ≫ c = a ≫ g₁')
    (h₂ : Functor.whiskerRight g₂ (ihom L) ≫ c = b ≫ g₂') :
    Functor.whiskerLeft (hoPullbackFunctor g₁ g₂) (pre f) ≫ powerHoPullback a b c h₁ h₂ =
      powerHoPullback (Functor.whiskerLeft A (pre f) ≫ a) (Functor.whiskerLeft B (pre f) ≫ b)
        (Functor.whiskerLeft H (pre f) ≫ c)
        (by rw [← whiskerLeft_whiskerRight_assoc, h₁, Category.assoc])
        (by rw [← whiskerLeft_whiskerRight_assoc, h₂, Category.assoc]) := by
  have k₁ : Functor.whiskerRight g₁ (ihom K) ≫ Functor.whiskerLeft H (pre f) ≫ c =
      (Functor.whiskerLeft A (pre f) ≫ a) ≫ g₁' := by
    rw [← whiskerLeft_whiskerRight_assoc, h₁, Category.assoc]
  have k₂ : Functor.whiskerRight g₂ (ihom K) ≫ Functor.whiskerLeft H (pre f) ≫ c =
      (Functor.whiskerLeft B (pre f) ≫ b) ≫ g₂' := by
    rw [← whiskerLeft_whiskerRight_assoc, h₂, Category.assoc]
  refine NatTrans.ext (funext fun j ↦ hoPullback.hom_ext ?_ ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg ((pre f).app _ ≫ ·) (powerPoint_fst _ _ _
      (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j))).trans ?_)
    exact ((pre f).naturality_assoc _ _).symm.trans (powerPoint_fst _ _ _
      (NatTrans.congr_app k₁ j) (NatTrans.congr_app k₂ j)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg ((pre f).app _ ≫ ·) (powerPoint_snd _ _ _
      (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j))).trans ?_)
    exact ((pre f).naturality_assoc _ _).symm.trans (powerPoint_snd _ _ _
      (NatTrans.congr_app k₁ j) (NatTrans.congr_app k₂ j)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg ((pre f).app _ ≫ ·) (powerPoint_path _ _ _
      (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j))).trans ?_)
    refine ((pre f).naturality_assoc _ _).symm.trans (Eq.trans ?_ (powerPoint_path _ _ _
      (NatTrans.congr_app k₁ j) (NatTrans.congr_app k₂ j)).symm)
    refine congrArg ((ihom K).map _ ≫ ·) ?_
    rw [reassoc_of% (powerPath_pre f (H.obj j)), ← Functor.map_comp]
    rfl

end Pullback

/-- Families of arrows restricted along a map of parameters. -/
theorem powerHomSpace_pre {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x y : X.Obj)
    (hx : objMap (Functor.whiskerLeft X (pre f)) (constObj K x) = constObj L x)
    (hy : objMap (Functor.whiskerLeft X (pre f)) (constObj K y) = constObj L y) :
    Functor.whiskerLeft (X.homSpace x y) (pre f) ≫ powerHomSpace L X x y =
      powerHomSpace K X x y ≫
        homSpaceMapOfEq (X := powerSpace K X) (Y := powerSpace L X)
          (Functor.whiskerLeft X (pre f)) hx hy := by
  refine Eq.trans ?_ (powerHoPullback_map _ _ _ _ _ _ _ _ _ _).symm
  refine (powerHoPullback_pre f _ _ _ _ _).trans (powerHoPullback_congr ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine (powerTensor_pre f _ _).trans (Eq.trans ?_ (powerTensor_tensorHom _ _ _ _).symm)
    exact congrArg₂ powerTensor ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end FusionFieldTheory
