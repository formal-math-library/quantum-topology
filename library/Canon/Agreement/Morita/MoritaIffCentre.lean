/-
The two sides of the main theorem on Morita equivalence and the Drinfeld centre.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.OppositeDualCategory

/-!
# Being a dual category and having braided equivalent centres

* `RefAgreement.Morita.IsDualViaModuleCategory`: `D` is the dual of `C` with respect to some
  indecomposable finite semisimple module category.
* `RefAgreement.Morita.HaveBraidedEquivalentCentres`: the Drinfeld centres of `C` and `D` are
  braided equivalent for their inherited linear structures.
-/

universe u₃ w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

namespace RefAgreement.Morita

/-- `D` is dual to `C` by a module category: some indecomposable finite semisimple `C`-module
category `M` has `D` equivalent, as a `k`-linear monoidal category, to the category of its module
endofunctors with opposite composition (`TensorCat.oppositeDualCat`). For fusion categories this
is Morita equivalence.

Convention: the objects of `M` lie in the universe given first, its morphisms in that of `C`; the relation is defined for any linear monoidal categories, where the source has fusion categories.

See more: eno-weakly-group-theoretical p.4 -/
def IsDualViaModuleCategory (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] : Prop :=
  ∃ (M : Type u₃) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
    (_ : MonoidalLeftAction C M) (_ : TensorCat.IsModuleCategory k C M),
    TensorCat.IsFiniteAbelian k M ∧ TensorCat.IsSemisimple M ∧
      IsIndecomposableModuleCategory C M ∧
      TensorCat.IsTensorEquivalent k D (TensorCat.oppositeDualCat k C M)

/-- The Drinfeld centres of `C` and `D` are braided equivalent: with additive and `k`-linear
structures inherited from `C` and from `D`, some braided monoidal functor between them is
`k`-linear and an equivalence of categories.

Convention: the relation is defined for any linear monoidal categories; when the tensor products are bilinear, as in fusion categories, exactly one pair of structures on each centre is inherited.

See more: eno-weakly-group-theoretical p.9 -/
def HaveBraidedEquivalentCentres (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] : Prop :=
  ∃ (_ : Preadditive (TensorCat.DrinfeldCenter C)) (_ : Linear k (TensorCat.DrinfeldCenter C))
    (_ : Preadditive (TensorCat.DrinfeldCenter D)) (_ : Linear k (TensorCat.DrinfeldCenter D)),
    TensorCat.DrinfeldCenter.IsInherited k C ∧ TensorCat.DrinfeldCenter.IsInherited k D ∧
      TensorCat.IsBraidedEquivalent k (TensorCat.DrinfeldCenter C) (TensorCat.DrinfeldCenter D)

end RefAgreement.Morita
