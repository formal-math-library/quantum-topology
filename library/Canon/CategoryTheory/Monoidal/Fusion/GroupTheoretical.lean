/-
Group-theoretical, weakly group-theoretical and solvable fusion categories, and quotients
of fusion categories.
-/
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.Quotient
import Canon.TensorCat.Solvable

/-!
# Group-theoretical, weakly group-theoretical and solvable fusion categories

A fusion category over a field `k` is group-theoretical, weakly group-theoretical or solvable
when it is categorically Morita equivalent to a fusion category that is pointed, nilpotent or
cyclically nilpotent. A multifusion category is a quotient of a fusion category when it
receives a surjective tensor functor from it.

* `CategoryTheory.IsGroupTheoreticalFusionCategory k C`
* `CategoryTheory.IsSolvableFusionCategory k C`
* `CategoryTheory.IsWeaklyGroupTheoreticalFusionCategory k C`
* `CategoryTheory.MonoidalCategory.IsMultifusionQuotient k C D`

The categories are `k`-linear monoidal categories; being a fusion or a multifusion category
is the property `TensorCat.IsFusion` or `TensorCat.IsMultifusion` of such a category. The
first three definitions are the properties `TensorCat.IsGroupTheoretical`,
`TensorCat.IsSolvable` and `TensorCat.IsWeaklyGroupTheoretical`, and the fourth is
`TensorCat.IsQuotient` between a fusion category and a multifusion category.
-/

namespace CategoryTheory

universe w v u v' u'

section Morita

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A `k`-linear monoidal category `C` is a group-theoretical fusion category when it is a
fusion category over `k` that is categorically Morita equivalent to some pointed fusion
category over `k`, that is, to a fusion category in which every simple object is invertible.
That `C` is a fusion category is part of the condition.

See more: egno-tensor-categories p.304
See more: eno-weakly-group-theoretical p.4 -/
def IsGroupTheoreticalFusionCategory : Prop :=
  TensorCat.IsGroupTheoretical k C

/-- A `k`-linear monoidal category `C` is a solvable fusion category when it is a fusion
category over `k` that is categorically Morita equivalent to some cyclically nilpotent
fusion category over `k`. That `C` is a fusion category is part of the condition.

See more: egno-tensor-categories p.306
See more: eno-weakly-group-theoretical p.1
See more: eno-weakly-group-theoretical p.13 -/
def IsSolvableFusionCategory : Prop :=
  TensorCat.IsSolvable k C

/-- A `k`-linear monoidal category `C` is a weakly group-theoretical fusion category when it
is a fusion category over `k` that is categorically Morita equivalent to some nilpotent
fusion category over `k`. That `C` is a fusion category is part of the condition.

See more: egno-tensor-categories p.306
See more: eno-weakly-group-theoretical p.1 -/
def IsWeaklyGroupTheoreticalFusionCategory : Prop :=
  TensorCat.IsWeaklyGroupTheoretical k C

end Morita

/-- A `k`-linear monoidal category `D` is a quotient of a `k`-linear monoidal category `C`,
as a multifusion category of a fusion category, when `C` is a fusion category over `k`, `D`
is a multifusion category over `k`, and `D` receives a surjective tensor functor from `C`:
a tensor functor `F : C ⥤ D` such that every simple object of `D` is a subquotient of `F X`
for some object `X` of `C`. Every object of a multifusion category is a finite direct sum of
simple objects, so every object of `D` is then a subquotient of some `F X`.

See more: egno-tensor-categories p.306 -/
def MonoidalCategory.IsMultifusionQuotient (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Prop :=
  ∃ (_ : TensorCat.IsFusion k C) (_ : TensorCat.IsMultifusion k D),
    TensorCat.IsQuotient k C D

end CategoryTheory
