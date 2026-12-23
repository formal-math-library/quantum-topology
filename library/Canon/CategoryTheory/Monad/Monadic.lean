import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Monad.Adjunction

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

/-- A monad is finitary if its underlying endofunctor preserves filtered colimits.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 129, prose.
Catalogue: qt-def-finitary-monad. -/
class Monad.IsFinitary {C : Type u₁} [Category.{v₁} C] (T : Monad C) : Prop where
  /-- The underlying endofunctor preserves filtered colimits. -/
  preservesFilteredColimits : PreservesFilteredColimits (T : C ⥤ C)

/-- An adjunction `L ⊣ R`, with `R : D ⥤ C`, is monadic when the comparison functor
`D ⥤ Alg_{RL}` into the Eilenberg–Moore category of its monad `RL` on `C` is an equivalence.
Equivalently, some monad `T` on `C` has an equivalence `E : D ≌ Alg_T` with `U^T E ≅ R`, so that
`L ⊣ R` is equivalent to the free–forgetful adjunction of `T`; the two forms are compared in
`CategoryTheory.Adjunction.MonadicSanity.isMonadic_iff_exists_equivalence`.
See more: schommer-pries-thesis-2d-extended-tqft p.156
See more: schommer-pries-thesis-2d-extended-tqft p.156 -/
abbrev Adjunction.IsMonadic {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) : Prop :=
  (Monad.comparison adj).IsEquivalence

end CategoryTheory
