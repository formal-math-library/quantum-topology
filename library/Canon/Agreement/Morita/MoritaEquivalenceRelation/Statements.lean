/-
Morita equivalence of fusion categories is an equivalence relation.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.Morita
import Canon.TensorCat.OppositeDualCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Morita equivalence is an equivalence relation

* `RefAgreement.moritaEquivalenceRelation`: for fusion categories, Morita equivalence is
  given by indecomposable semisimple module categories and is reflexive, symmetric and transitive.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace RefAgreement

open CategoryTheory MonoidalCategory TensorCat

/-- **Morita equivalence is an equivalence relation on fusion categories.** Let `C`, `D`, `E` be
fusion categories over an algebraically closed field `k` of characteristic zero, each in universes
of its own. First, with `k` in a universe of its own too: `C` is Morita equivalent to `D` exactly
when some indecomposable semisimple `C`-module category `M`, in the universes of `C`, has the
category of its module endofunctors with opposite composition equivalent to `D` as a `k`-linear
monoidal category; `C` is Morita equivalent to itself; the relation is symmetric; and `k`, being
the endomorphisms of the unit object, is small in the universe of morphisms of `C`. Second, the
relation is transitive.

Convention: transitivity has `k` in the universe of morphisms of `C` because only six universe parameters are available, and the three categories use all six; nothing is lost: by the clause `Small`, every field over which `C` is fusion is isomorphic to one in that universe.

Catalogue: qt-thm-w-ref-add-moritaequivalencerelation -/
theorem moritaEquivalenceRelation :
    (∀ (k : Type v₃) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
      (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D],
      (IsMoritaEquivalent k C D ↔
          ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
            (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
            IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
              IsTensorEquivalent k D (oppositeDualCat k C M)) ∧
        IsMoritaEquivalent k C C ∧
        (IsMoritaEquivalent k C D → IsMoritaEquivalent k D C) ∧
        Small.{v₁} k) ∧
    ∀ (k : Type v₁) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
      (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
      (E : Type u₃) [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [MonoidalPreadditive E] [MonoidalLinear k E] [IsFusion k E],
      IsMoritaEquivalent k C D → IsMoritaEquivalent k D E → IsMoritaEquivalent k C E :=
  sorry

end RefAgreement
