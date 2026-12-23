import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Linear symmetric monoidal functors

Two symmetric monoidal infinity-categories that receive symmetric monoidal functors from a third,
`A`, are algebras over `A`.  A symmetric monoidal functor between them is linear over `A` if it
commutes with those functors up to equivalence of symmetric monoidal functors.

## Main definitions

* `InfinityCat.IsLinearSymMonFunctor p q s t F`: the symmetric monoidal functor `F` from `p` to
  `q` is linear over the source of `s` and `t`.
-/

universe u

open CategoryTheory

namespace InfinityCat

variable {A C D : SSet.{u}}

/-- For maps `s : A ⟶ C` and `t : A ⟶ D` into symmetric monoidal infinity-categories
`p : C ⟶ N(Fin_*)` and `q : D ⟶ N(Fin_*)`, a map `F : C ⟶ D` is a *symmetric monoidal functor
linear over `A`* if it is a symmetric monoidal functor and `s ≫ F` is equivalent to `t` over the
nerve of pointed finite sets.

See more: standard textbooks
Convention: symmetric monoidal infinity-categories under a base `A` stand for algebras over it, a map of them being linear; stated for any maps `s` and `t`, the standard case being symmetric monoidal functors; the equivalence is asked to exist and is no part of the data. -/
def IsLinearSymMonFunctor (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) (s : A ⟶ C) (t : A ⟶ D)
    (F : C ⟶ D) : Prop :=
  IsSymMonFunctor p q F ∧ AreNaturallyEquivalentOver q (s ≫ F) t

end InfinityCat
