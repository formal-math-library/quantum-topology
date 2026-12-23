import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# Adjoints for the morphisms of one degree in a symmetric monoidal `(∞, n)`-category

Dualizability of a symmetric monoidal `(∞, n)`-category is asked degree by degree. In the
degree `0` the objects are to have duals: they are the 1-morphisms of a 2-category with one
object, composed by the tensor product, and a dual is an adjoint there. In a degree `k > 0`
the `k`-morphisms are to have adjoints in the 2-category whose objects, 1-morphisms and
2-morphisms are the morphisms of the degrees `k - 1`, `k` and `k + 1`. Here a symmetric
monoidal `(∞, n)`-category is a symmetric monoidal complete n-fold Segal space, a functor `A`
from Segal's category `Γ` to n-uple simplicial spaces; the first 2-category is read off the
delooping of `A`, and the others off the underlying n-uple simplicial space `A⟨1⟩`.

## Main definitions

* `HigherCat.HasAdjointsFor k A`: `A` is a symmetric monoidal `(∞, n)`-category whose
  `k`-morphisms have left and right adjoints, which for `k = 0` means that the objects of `A`
  have left and right duals.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces has adjoints for
`k`-morphisms when it is a symmetric monoidal `(∞, n)`-category, that is a symmetric monoidal
complete n-fold Segal space, and every `k`-morphism has a left and a right adjoint. For `k = 0`
the 0-morphisms are the objects of `A⟨1⟩`, regarded as the 1-morphisms of the delooping `B A`
of `A`, where they are composed by the tensor product: the underlying (n+1)-uple simplicial
space `(B A)⟨1⟩` of the delooping is asked to admit adjoints for 1-morphisms, so that every
object has a left and a right dual. For `k > 0` the underlying n-uple simplicial space `A⟨1⟩`
is asked to admit adjoints for `k`-morphisms, with units and counits among its
`(k + 1)`-morphisms.

See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.89
See more: dsps-dualizable-tensor-categories p.90
Convention: a predicate on functors from `Γ`, false unless `A` is a symmetric monoidal complete n-fold Segal space; adjoints as in `AdmitsAdjoints`, units and counits up to invertible morphisms of the next degree; outside `0 ≤ k < n`: for `k = n` units and counits are paths, for `k > n` no adjoint is asked. -/
def HasAdjointsFor (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  IsSymmetricMonoidalComplete A ∧
    (k = 0 → AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ))) ∧
    (0 < k → AdmitsAdjoints k (A.obj (1 : ℕ)))

end HigherCat
