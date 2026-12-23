import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory.ModuleTwoCategory
import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statement: finite semisimple 2-categories are 2-categories of module categories
-/

universe w v u w' v' u'

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Bicategory

/-- Over an algebraically closed field `k` of characteristic zero, every finite semisimple
2-category `B` is equivalent, as a `k`-linear 2-category, to the 2-category `Mod(A)` of finite
semisimple right module categories of a multifusion category `A`. The equivalence is a
pseudofunctor from `B` to `Mod(A)` that takes linear combinations of 2-morphisms to the linear
combinations, formed in each component, of the module transformations; it reaches every object up
to equivalence and is an equivalence on every category of 1-morphisms.

Catalogue: qt-thm-w-finite-semisimple-2-categories-are-module-2-cate
First proved or stated (we believe): Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds.
See more: douglas-reutter-fusion-2-categories-4-manifolds p.29 -/
theorem exists_multifusion_equivalence_semisimpleModuleCat (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    (hB : IsFiniteSemisimpleTwoCategory B k) :
    ∃ (A : Type (max v w')) (_ : Category.{w'} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
      (_ : TensorCat.IsMultifusion k A)
      (F : B ⥤ᵖ SemisimpleModuleCat.{w', max v w'} k A),
      (∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) (c : k),
        (F.map₂ (η + c • θ)).1 = (F.map₂ η).1 + c • (F.map₂ θ).1) ∧
      FurtherTheory.IsLinearEquivalenceToModuleTwoCategory F := sorry

end CategoryTheory.Bicategory
