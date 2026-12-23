import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# Fully dualizable symmetric monoidal `(∞, n)`-categories

A symmetric monoidal `(∞, n)`-category is `m`-dualizable when its objects have duals and its
morphisms of the degrees `1, …, m - 1` have adjoints, and it is fully dualizable when it is
`n`-dualizable: nothing is asked of the `n`-morphisms. Here a symmetric monoidal
`(∞, n)`-category is a symmetric monoidal complete n-fold Segal space, a functor `A` from
Segal's category `Γ` to n-uple simplicial spaces; a dual of an object is an adjoint of a
1-morphism of the delooping of `A`, and the adjoints of the morphisms of positive degree are
those of `HigherCat.HasAdjoints` in the underlying n-uple simplicial space `A⟨1⟩`.

An object is fully dualizable when it lies in a fully dualizable symmetric monoidal
subcategory; for that notion see `HigherCat.IsKDualizableObject`.

## Main definitions

* `HigherCat.IsFullyDualizableCategory A`: `A` is a symmetric monoidal `(∞, n)`-category whose
  objects have duals and whose morphisms of every degree strictly between `0` and `n` have
  adjoints.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is a fully dualizable
symmetric monoidal `(∞, n)`-category when it is a symmetric monoidal `(∞, n)`-category, that
is a symmetric monoidal complete n-fold Segal space, and it has adjoints for `k`-morphisms for
every `k` with `0 ≤ k ≤ n - 1`. For `k = 0` this is asked when `0 < n` and means that every
object of `A⟨1⟩` has a left and a right dual: the underlying (n+1)-uple simplicial space
`(B A)⟨1⟩` of the delooping `B A` of `A`, whose 1-morphisms are the objects of `A` composed by
the tensor product, admits adjoints for 1-morphisms. For `0 < k < n` it means that every
`k`-morphism of the underlying n-uple simplicial space `A⟨1⟩` has a left and a right adjoint.
Nothing is asked of the `n`-morphisms, and for `n = 0` every symmetric monoidal
`(∞, 0)`-category is fully dualizable. The adjoints are those of `HasAdjoints`, with units and
counits up to invertible morphisms of the next degree. An object of a symmetric monoidal
`(∞, n)`-category is called fully dualizable when it lies in a fully dualizable symmetric
monoidal subcategory: that notion for objects is `HigherCat.IsKDualizableObject` in the degree
`n`, and the objects of a fully dualizable category are fully dualizable.

See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.22
See more: dsps-dualizable-tensor-categories p.90
Convention: this is the notion for a category; an object is fully dualizable when it lies in a fully dualizable subcategory, which is `IsKDualizableObject n`. A predicate on functors from `Γ`, false unless `A` is a symmetric monoidal complete n-fold Segal space; duals are adjoints in the delooping. -/
def IsFullyDualizableCategory (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  IsSymmetricMonoidalComplete A ∧
    (0 < n → AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ))) ∧ HasAdjoints (A.obj (1 : ℕ))

end HigherCat
