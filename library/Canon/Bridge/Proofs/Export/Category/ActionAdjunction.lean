import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.Basic

/-!
# Actions of objects with duals

Acting by an object of a monoidal category that has a left dual is left adjoint to acting by
that dual, carried over from the other part of the library, whose action is Mathlib's.

## Main results

* `Export.nonempty_actionLeft_adjunction`: the adjunction.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Export

universe v₁ v₂ u₁ u₂

/-- If `(Y, X)` is an exact pairing, acting with `X` is left adjoint to acting with `Y`. -/
theorem nonempty_actionLeft_adjunction {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] (Y X : C) [ExactPairing Y X] :
    Nonempty (actionLeft M X ⊣ actionLeft M Y) :=
  ⟨Canon.actionLeftAdjunction Y X⟩

end Export
