/-
Proof: acting by an object of a rigid monoidal category is right exact.
-/
import Canon.Export.Category.PreservesFiniteColimitsActionLeft.Statements
import Canon.Bridge.Proofs.Export.Category.ActionAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Acting by an object of a rigid category: proof

The exact pairing with the left dual gives the adjunction, and left adjoints preserve colimits.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

namespace Export

universe w w' v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Proof of `Export.preservesFiniteColimits_actionLeft`.

Route: the adjunction is `Canon.actionLeftAdjunction`, through
`Export.nonempty_actionLeft_adjunction`; preservation of colimits is Mathlib's
`Adjunction.leftAdjoint_preservesColimits`. -/
theorem preservesFiniteColimits_actionLeft_proved (X : C) :
    PreservesFiniteColimits (actionLeft M X) ∧
      Nonempty (actionLeft M X ⊣ actionLeft M (ᘁX)) ∧
      PreservesColimitsOfSize.{w, w'} (actionLeft M X) := by
  obtain ⟨adj⟩ := nonempty_actionLeft_adjunction (M := M) (ᘁX) X
  have := adj.leftAdjoint_preservesColimits.{0, 0}
  exact ⟨inferInstance, ⟨adj⟩, adj.leftAdjoint_preservesColimits⟩

end Export
