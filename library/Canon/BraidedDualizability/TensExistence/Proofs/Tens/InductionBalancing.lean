/-
The balancing of `(y, n) ↦ F y ⊙ᵣ n` for a functor linear over a monoidal functor.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Other.Proofs.Category.RestrictedAction

/-!
# The balanced functor of a linear functor and a right action

Let `U₀ : X ⥤ X'` be monoidal and `F : Y ⥤ L` commute with right actions through it. Then
`(y, n) ↦ F y ⊙ᵣ n` is balanced over `X`, which acts on `X'` through `U₀`.

* `BraidedDualizability.TensBridge.actionData`: this functor with its balancing.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

universe v u

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {X' : Type u} [Category.{v} X'] [MonoidalCategory X'] (U₀ : X ⥤ X') [U₀.Monoidal]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {L : Type u} [Category.{v} L] [MonoidalRightAction X' L] {F : Y ⥤ L}

/-- The functor `(y, n) ↦ F y ⊙ᵣ n`, balanced over `X` by the linearity of `F` and the
associativity of the action. -/
def actionData (r : RightLinearOver U₀ F) :
    letI := Canon.restrictLeftAction U₀ X'
    BalancedData X Y X' L :=
  letI := Canon.restrictLeftAction U₀ X'
  { functor := F ⋙ (MonoidalRightAction.curriedAction X' L).flip
    balancing := fun y x n =>
      ((MonoidalRightAction.curriedAction X' L).obj n).mapIso (r.iso y x) ≪≫
        (αᵣ (F.obj y) (U₀.obj x) n).symm
    balancing_naturality := fun {y y' x x' n n'} f g h => by
      change F.map (f ⊙ᵣₘ g) ⊵ᵣ n ≫ F.obj (y' ⊙ᵣ x') ⊴ᵣ h ≫
          (r.iso y' x').hom ⊵ᵣ n' ≫ (αᵣ (F.obj y') (U₀.obj x') n').inv =
        ((r.iso y x).hom ⊵ᵣ n ≫ (αᵣ (F.obj y) (U₀.obj x) n).inv) ≫
          F.map f ⊵ᵣ (U₀.obj x ⊗ n) ≫ F.obj y' ⊴ᵣ (U₀.map g ⊗ₘ h)
      have hr : F.map (f ⊙ᵣₘ g) ≫ (r.iso y' x').hom =
          (r.iso y x).hom ≫ (F.map f ⊙ᵣₘ U₀.map g) := by
        rw [MonoidalRightAction.actionHom_def, F.map_comp, Category.assoc, r.naturality_right,
          reassoc_of% (r.naturality_left f x), ← MonoidalRightAction.actionHom_def]
      rw [← MonoidalRightAction.action_exchange_assoc,
        ← MonoidalRightAction.comp_actionHomLeft_assoc,
        hr, MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalRightAction.action_exchange_assoc,
        ← MonoidalRightAction.actionHom_def'_assoc,
        MonoidalRightAction.actionAssocIso_inv_naturality, ← MonoidalRightAction.actionHom_def,
        Category.assoc]
    pentagon := fun y x x' n => by
      change F.map (αᵣ y x x').hom ⊵ᵣ n ≫
          ((r.iso (y ⊙ᵣ x) x').hom ⊵ᵣ n ≫ (αᵣ (F.obj (y ⊙ᵣ x)) (U₀.obj x') n).inv) ≫
          (r.iso y x).hom ⊵ᵣ (U₀.obj x' ⊗ n) ≫ (αᵣ (F.obj y) (U₀.obj x) (U₀.obj x' ⊗ n)).inv =
        ((r.iso y (x ⊗ x')).hom ⊵ᵣ n ≫ (αᵣ (F.obj y) (U₀.obj (x ⊗ x')) n).inv) ≫
          F.obj y ⊴ᵣ (δ U₀ x x' ▷ n ≫ (α_ (U₀.obj x) (U₀.obj x') n).hom)
      have h := congrArg (· ⊵ᵣ n) (r.associativity y x x')
      simp only [MonoidalRightAction.comp_actionHomLeft] at h
      have a₁ : (αᵣ (F.obj (y ⊙ᵣ x)) (U₀.obj x') n).inv ≫ (r.iso y x).hom ⊵ᵣ (U₀.obj x' ⊗ n) =
          ((r.iso y x).hom ⊵ᵣ U₀.obj x') ⊵ᵣ n ≫
            (αᵣ (F.obj y ⊙ᵣ U₀.obj x) (U₀.obj x') n).inv := by
        simp
      simp only [Category.assoc]
      rw [reassoc_of% a₁, ← reassoc_of% h]
      simp only [MonoidalRightAction.actionHomRight_comp,
        MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
      congr 2
      rw [← cancel_mono (αᵣ (F.obj y) (U₀.obj x) (U₀.obj x' ⊗ n)).hom,
        ← cancel_mono (αᵣ (F.obj y ⊙ᵣ U₀.obj x) (U₀.obj x') n).hom]
      simp
    triangle := fun y n => by
      change ((r.iso y (𝟙_ X)).hom ⊵ᵣ n ≫ (αᵣ (F.obj y) (U₀.obj (𝟙_ X)) n).inv) ≫
          F.obj y ⊴ᵣ (η U₀ ▷ n ≫ (λ_ n).hom) = F.map (ρᵣ y).hom ⊵ᵣ n
      rw [← r.unitality y]
      simp }

end BraidedDualizability.TensBridge
