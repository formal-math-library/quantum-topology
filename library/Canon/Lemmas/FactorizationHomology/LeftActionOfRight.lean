/-
The left action of a braided category obtained from a right one.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# A right module category of a braided category as a left one

For a braided category `A` acting on `M` on the right, `a ⊙ₗ m := m ⊙ᵣ a` is a left action whose
associator is the braiding followed by the associator of the right action.

* `FactorizationHomology.Bridge.leftActionOfRight`: the left action.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  (M : Type u') [Category.{v'} M] [MonoidalRightAction A M]

/-- The left action `a ⊙ₗ m = m ⊙ᵣ a` of a braided category, with associator
`m ⊙ᵣ (a ⊗ b) ≅ m ⊙ᵣ (b ⊗ a) ≅ (m ⊙ᵣ b) ⊙ᵣ a`, the braiding `β_ a b` followed by that of the right
action. -/
@[instance_reducible]
def leftActionOfRight : MonoidalLeftAction A M where
  actionObj a m := m ⊙ᵣ a
  actionHomLeft f m := m ⊴ᵣ f
  actionHomRight a _ _ g := g ⊵ᵣ a
  actionHom f g := g ⊙ᵣₘ f
  actionAssocIso a b m := (MonoidalRightAction.actionLeft A m).mapIso (β_ a b) ≪≫ αᵣ m b a
  actionUnitIso m := ρᵣ m
  actionHom_def f g := MonoidalRightAction.actionHom_def' g f
  actionHomRight_id a m := MonoidalRightAction.id_actionHomLeft a m
  id_actionHomLeft a m := MonoidalRightAction.actionHomRight_id a m
  actionHom_comp f₁ f₂ g₁ g₂ := MonoidalRightAction.actionHom_comp g₁ g₂ f₁ f₂
  actionAssocIso_hom_naturality {a a' b b' m m'} f g h := by
    change (h ⊙ᵣₘ (f ⊗ₘ g)) ≫ m' ⊴ᵣ (β_ a' b').hom ≫ (αᵣ m' b' a').hom =
      (m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom) ≫ ((h ⊙ᵣₘ g) ⊙ᵣₘ f)
    rw [Category.assoc, ← actionAssocIso_hom_naturality, actionHom_def', actionHom_def',
      Category.assoc, Category.assoc, ← action_exchange_assoc, ← actionHomRight_comp_assoc,
      BraidedCategory.braiding_naturality, actionHomRight_comp, Category.assoc]
  actionUnitIso_hom_naturality f := MonoidalRightAction.actionUnitIso_hom_naturality f
  whiskerLeft_actionHomLeft c {x y} f m := by
    change m ⊴ᵣ (c ◁ f) = (m ⊴ᵣ (β_ c x).hom ≫ (αᵣ m x c).hom) ≫ (m ⊴ᵣ f) ⊵ᵣ c ≫
      (αᵣ m y c).inv ≫ m ⊴ᵣ (β_ c y).inv
    rw [Category.assoc]
    have h := actionHomRight_whiskerRight (D := M) f c m
    rw [reassoc_of% h.symm, ← actionHomRight_comp, ← actionHomRight_comp,
      ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  whiskerRight_actionHomLeft {x y} c f m := by
    change m ⊴ᵣ (f ▷ c) = (m ⊴ᵣ (β_ x c).hom ≫ (αᵣ m c x).hom) ≫ (m ⊙ᵣ c) ⊴ᵣ f ≫
      (αᵣ m c y).inv ≫ m ⊴ᵣ (β_ y c).inv
    rw [Category.assoc]
    have h := whiskerRight_actionHomLeft (D := M) c f m
    rw [reassoc_of% h.symm, ← actionHomRight_comp, ← actionHomRight_comp,
      ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  associator_actionHom a b c m := by
    change m ⊴ᵣ (α_ a b c).hom ≫ (m ⊴ᵣ (β_ a (b ⊗ c)).hom ≫ (αᵣ m (b ⊗ c) a).hom) ≫
        (m ⊴ᵣ (β_ b c).hom ≫ (αᵣ m c b).hom) ⊵ᵣ a =
      (m ⊴ᵣ (β_ (a ⊗ b) c).hom ≫ (αᵣ m c (a ⊗ b)).hom) ≫
        (m ⊙ᵣ c) ⊴ᵣ (β_ a b).hom ≫ (αᵣ (m ⊙ᵣ c) b a).hom
    have e₁ : (αᵣ m (b ⊗ c) a).hom ≫ (m ⊴ᵣ (β_ b c).hom) ⊵ᵣ a =
        m ⊴ᵣ ((β_ b c).hom ▷ a) ≫ (αᵣ m (c ⊗ b) a).hom := by
      rw [actionHomRight_whiskerRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have e₂ : (αᵣ m c (a ⊗ b)).hom ≫ (m ⊙ᵣ c) ⊴ᵣ (β_ a b).hom =
        m ⊴ᵣ (c ◁ (β_ a b).hom) ≫ (αᵣ m c (b ⊗ a)).hom := by
      rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [comp_actionHomLeft, Category.assoc, Category.assoc, reassoc_of% e₁, reassoc_of% e₂,
      ← actionHom_associator]
    simp only [← actionHomRight_comp_assoc]
    congr 2
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc]
    rw [← cancel_epi (α_ a b c).inv]
    simp only [Iso.inv_hom_id_assoc]
    exact BraidedCategory.yang_baxter a b c
  leftUnitor_actionHom a m := by
    change m ⊴ᵣ (λ_ a).hom = (m ⊴ᵣ (β_ (𝟙_ A) a).hom ≫ (αᵣ m a (𝟙_ A)).hom) ≫ (ρᵣ _).hom
    rw [Category.assoc, ← actionHom_rightUnitor, ← actionHomRight_comp, braiding_rightUnitor]
  rightUnitor_actionHom a m := by
    change m ⊴ᵣ (ρ_ a).hom = (m ⊴ᵣ (β_ a (𝟙_ A)).hom ≫ (αᵣ m (𝟙_ A) a).hom) ≫ (ρᵣ m).hom ⊵ᵣ a
    rw [Category.assoc, ← actionHom_leftUnitor, ← actionHomRight_comp, braiding_leftUnitor]

end FactorizationHomology.Bridge

end
