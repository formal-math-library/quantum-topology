import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Opposite


universe w v u

namespace CategoryTheory

open MonoidalCategory

class IsFiniteTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsFiniteAbelian k C where
  nonempty_hasLeftDual (X : C) : Nonempty (HasLeftDual X)
  nonempty_hasRightDual (X : C) : Nonempty (HasRightDual X)

end CategoryTheory
