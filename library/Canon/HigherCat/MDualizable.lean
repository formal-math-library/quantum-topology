import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HasAdjointsFor

/-!
# Symmetric monoidal higher categories with adjoints up to a given degree

A symmetric monoidal `(∞, n)`-category is `m`-dualizable when it has adjoints for `k`-morphisms
for every `k < m`, where adjoints for `0`-morphisms are duals of objects. Here a symmetric
monoidal `(∞, n)`-category is a symmetric monoidal complete n-fold Segal space, a functor out
of Segal's category `Γ`, and the degrees are those of `HigherCat.HasAdjointsFor`.

## Main definitions

* `HigherCat.IsMDualizable m A`: the functor `A` is a symmetric monoidal `(∞, n)`-category
  which has adjoints for `k`-morphisms for every `k < m`.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is an `m`-dualizable
symmetric monoidal `(∞, n)`-category when it is a symmetric monoidal `(∞, n)`-category, that is
a symmetric monoidal complete n-fold Segal space, and it has adjoints for `k`-morphisms for
every `k` with `0 ≤ k ≤ m - 1`; for `k = 0` this says that every object of `A` has a dual.
No adjoint is asked for `m = 0`, and an `n`-dualizable `A` is called fully dualizable.

See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.90
Convention: a predicate on functors from `Γ`, false unless `A` is a symmetric monoidal complete n-fold Segal space; default outside the source's m ≤ n: for m > n the condition is the one for m = n + 1, which adds adjoints for the n-morphisms with paths for units and counits. -/
def IsMDualizable (m : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  IsSymmetricMonoidalComplete A ∧ ∀ k : ℕ, k < m → HasAdjointsFor k A

end HigherCat
