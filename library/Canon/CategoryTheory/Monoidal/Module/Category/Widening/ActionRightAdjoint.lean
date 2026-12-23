import Canon.CategoryTheory.Monoidal.Module.Category
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace CategoryTheory.ActionRightAdjointWidening

open MonoidalCategory MonoidalLeftAction

theorem not_nonempty_preadditive_type : ¬ Nonempty (Preadditive (Type)) := by
  rintro ⟨_⟩
  exact ((0 : (PUnit : Type) ⟶ PEmpty) PUnit.unit).elim

theorem card_actionRight_bool_obj :
    Nat.card ((actionRight Type Bool).obj (Fin 3)) = 6 := by
  change Nat.card (Fin 3 × Bool) = 6
  simp

theorem isLeftAdjoint_actionRight_bool : (actionRight Type Bool).IsLeftAdjoint :=
  inferInstanceAs (tensorRight (Bool : Type)).IsLeftAdjoint

theorem card_rightAdjoint_actionRight_bool_obj :
    haveI := isLeftAdjoint_actionRight_bool
    Nat.card ((actionRight Type Bool).rightAdjoint.obj (Fin 3)) = 9 := by
  have := isLeftAdjoint_actionRight_bool
  let adj := Adjunction.ofIsLeftAdjoint (actionRight Type Bool)
  have e : (actionRight Type Bool).rightAdjoint.obj (Fin 3) ≃ (PUnit.{1} × Bool → Fin 3) :=
    (Equiv.punitArrowEquiv _).symm.trans (TypeCat.homEquiv.symm.trans
      ((adj.homEquiv PUnit (Fin 3)).symm.trans TypeCat.homEquiv))
  rw [Nat.card_congr e, Nat.card_fun]
  simp

theorem actionRight_widening :
    ¬ Nonempty (Preadditive (Type)) ∧ Nat.card ((actionRight Type Bool).obj (Fin 3)) = 6 ∧
      ∃ _ : (actionRight Type Bool).IsLeftAdjoint,
        Nat.card ((actionRight Type Bool).rightAdjoint.obj (Fin 3)) = 9 :=
  ⟨not_nonempty_preadditive_type, card_actionRight_bool_obj, isLeftAdjoint_actionRight_bool,
    card_rightAdjoint_actionRight_bool_obj⟩

end CategoryTheory.ActionRightAdjointWidening
