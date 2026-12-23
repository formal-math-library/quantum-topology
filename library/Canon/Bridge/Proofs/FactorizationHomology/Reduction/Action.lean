/-
The left action of a braided category obtained from a right one, with its loops.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Canon.Other.Proofs.Category.BraidedModuleCategory
import Canon.TensorCat.BraidedModule

/-!
# A right module category of a braided category as a left one

For a braided category `A` acting on `M` on the right, `a ⊙ₗ m := m ⊙ᵣ a` is a left action whose
associator is the braiding followed by the associator of the right action.  A braided module
structure, read backwards, is a loop for this left action, and the cocontinuity in both variables
passes over.

* `FactorizationHomology.Bridge.leftActionOfRight`: the left action.
* `FactorizationHomology.Bridge.loopsOfRight`: the loops.
* `FactorizationHomology.Bridge.adjunctionOfRight`: acting on an object is a left adjoint.
* `FactorizationHomology.Bridge.cocontinuous_leftActionOfRight_left`,
  `FactorizationHomology.Bridge.cocontinuous_leftActionOfRight_right`: cocontinuity.
-/

universe w v v' u u'

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

section Braided

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  (M : Type u') [Category.{v'} M] [MonoidalRightAction A M]

attribute [local instance] leftActionOfRight

variable {A M}

/-- The loops of a braided module structure on a right module category: the automorphisms
read backwards. -/
@[instance_reducible]
def loopsOfRight (E : TensorCat.BraidedModuleCategory A M) :
    Canon.BraidedModuleCategory A M where
  loop a m := (E.aut m a).symm
  loop_naturality_left {a b} f m := by
    have h : m ⊴ᵣ f ≫ (E.aut m b).hom = (E.aut m a).hom ≫ m ⊴ᵣ f := by
      simpa using E.aut_naturality (𝟙 m) f
    change m ⊴ᵣ f ≫ (E.aut m b).inv = (E.aut m a).inv ≫ m ⊴ᵣ f
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  loop_naturality_right a {m m'} g := by
    have h : g ⊵ᵣ a ≫ (E.aut m' a).hom = (E.aut m a).hom ≫ g ⊵ᵣ a := by
      simpa using E.aut_naturality g (𝟙 a)
    change g ⊵ᵣ a ≫ (E.aut m' a).inv = (E.aut m a).inv ≫ g ⊵ᵣ a
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  loop_action a b m := by
    change (E.aut (m ⊙ᵣ b) a).inv = ((αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv) ≫
      m ⊴ᵣ (β_ a b).hom ≫ (m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom) ≫ (E.aut m a).inv ⊵ᵣ b ≫
      ((αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv) ≫ m ⊴ᵣ (β_ b a).hom ≫
      m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom
    rw [← cancel_epi (E.aut (m ⊙ᵣ b) a).hom, Iso.hom_inv_id, E.aut_action]
    simp
  loop_tensor a b m := by
    change (E.aut m (a ⊗ b)).inv = m ⊴ᵣ ((β_ b a).inv ≫ (β_ a b).inv) ≫
      (m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom) ≫ (E.aut m b).inv ⊵ᵣ a ≫
      (E.aut (m ⊙ᵣ b) a).inv ≫ (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv
    have h : m ⊴ᵣ (β_ b a).hom ≫ (E.aut m (a ⊗ b)).hom =
        (E.aut m (b ⊗ a)).hom ≫ m ⊴ᵣ (β_ b a).hom := by
      simpa using E.aut_naturality (𝟙 m) (β_ b a).hom
    rw [← cancel_epi (E.aut m (a ⊗ b)).hom, Iso.hom_inv_id,
      ← cancel_epi (m ⊴ᵣ (β_ b a).hom), reassoc_of% h, E.aut_tensor]
    simp

/-- Acting on an object, from the left, is left adjoint to the internal morphisms out of it for
the right action. -/
def adjunctionOfRight (m : M) [(MonoidalRightAction.actionLeft A m).IsLeftAdjoint] :
    MonoidalLeftAction.actionRight A m ⊣ (MonoidalRightAction.actionLeft A m).rightAdjoint :=
  Adjunction.ofIsLeftAdjoint (MonoidalRightAction.actionLeft A m)

end Braided

section Presentable

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] (M : Pr.{w, v, u} k)
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

attribute [local instance] leftActionOfRight

/-- Acting by an object is additive, linear and cocontinuous. -/
theorem cocontinuous_leftActionOfRight_left (a : A.carrier) :
    ∃ _ : (MonoidalLeftAction.actionLeft (D := M.carrier) a).Additive,
      (MonoidalLeftAction.actionLeft (D := M.carrier) a).Linear k ∧
        PreservesColimitsOfSize.{v, v}
          (MonoidalLeftAction.actionLeft (D := M.carrier) a) :=
  (Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)).2 a

/-- Acting on an object is additive, linear and cocontinuous. -/
theorem cocontinuous_leftActionOfRight_right (m : M.carrier) :
    ∃ _ : (MonoidalLeftAction.actionRight A.carrier m).Additive,
      (MonoidalLeftAction.actionRight A.carrier m).Linear k ∧
        PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight A.carrier m) :=
  (Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A) (M := M)).1 m

end Presentable

end FactorizationHomology.Bridge
