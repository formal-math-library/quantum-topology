import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The action of a monoidal linear category on itself is linear

For a monoidal preadditive category `C` acting on itself by the tensor product, the functors
`V ⊗ -` and `- ⊗ X` of the action are additive, and `R`-linear when `C` is monoidal `R`-linear.
-/

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- For the action of a monoidal preadditive category on itself, the functor `V ⊗ -` of acting by
`V` is additive. -/
instance selfLeftAction_actionLeft_additive (V : C) : (actionLeft C V).Additive where
  map_add := MonoidalPreadditive.whiskerLeft_add _ _

/-- For the action of a monoidal preadditive category on itself, the functor `- ⊗ X` of acting on
`X` is additive. -/
instance selfLeftAction_actionRight_additive (X : C) : (actionRight (C := C) X).Additive where
  map_add := MonoidalPreadditive.add_whiskerRight _ _

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- For the action of a monoidal `R`-linear category on itself, the functor `V ⊗ -` of acting by `V`
is `R`-linear. -/
instance selfLeftAction_actionLeft_linear (V : C) : (actionLeft C V).Linear R where
  map_smul f r := MonoidalLinear.whiskerLeft_smul V r f

/-- For the action of a monoidal `R`-linear category on itself, the functor `- ⊗ X` of acting on `X`
is `R`-linear. -/
instance selfLeftAction_actionRight_linear (X : C) : (actionRight (C := C) X).Linear R where
  map_smul f r := MonoidalLinear.smul_whiskerRight r f X

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
