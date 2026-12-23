import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Canon.CategoryTheory.Basic

namespace CategoryTheory

namespace MorphismProperty

universe v u

variable {C : Type u} [Category.{v} C]

class IsStableUnderCountableComposition (P : MorphismProperty C) : Prop where
  of_isColimit {F : ℕ ⥤ C} (hF : ∀ n : ℕ, P (F.map (homOfLE (Nat.le_succ n))))
    {c : Limits.Cocone F} (hc : Limits.IsColimit c) : P (c.ι.app 0)

end MorphismProperty

end CategoryTheory
