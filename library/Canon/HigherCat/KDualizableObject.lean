import Canon.HigherCat.KDualizable

/-!
# Objects that are dualizable up to a given degree

In a symmetric monoidal higher category an object is `k`-dualizable when it lies in a
symmetric monoidal subcategory that is `k`-dualizable: all objects of the subcategory have
duals and its morphisms of the degrees below `k` have adjoints. For a symmetric monoidal
n-uple simplicial space `A`, a functor out of Segal's category `Γ`, a symmetric monoidal
subcategory is a monomorphism into `A` of such functors whose source is symmetric monoidal,
as in `HigherCat.IsFullyDualizablePart`.

## Main definitions

* `HigherCat.IsKDualizableObject k A x`: the object `x` of `A` is `k`-dualizable.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- An object `x` of a symmetric monoidal n-uple simplicial space `A` is `k`-dualizable when it
belongs, up to equivalence, to a symmetric monoidal subcategory of `A` that is `k`-dualizable:
there are a functor `D` from `Γ` that is symmetric monoidal and `k`-dualizable, so that the
objects of `D` have duals and its `j`-morphisms have left and right adjoints for `0 < j < k`,
a monomorphism `ι` from `D` to `A`, and an object `d` of `D⟨1⟩` such that `ι d` and `x` are
equivalent objects of `A⟨1⟩`. The monomorphism makes the levels of `D` simplicial subsets of
the levels of `A` that are preserved by all the maps of `A`. The degree `k = n` is that of full
dualizability. The predicate `IsFullyDualizable` asks for a symmetric monoidal functor into `A`
in place of a monomorphism; it follows from this one with `k = n` and is weaker on some functors
from `Γ` that are not symmetric monoidal.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.22
See more: brochier-jordan-snyder-dualizability p.2
See more: dsps-dualizable-tensor-categories p.21
See more: brochier-jordan-snyder-dualizability p.2
Convention: for `k = 0` duals are still asked, as for `k = 1`; `A` may be any functor from `Γ`; a symmetric monoidal subcategory is a monomorphism into `A` of functors from `Γ` whose source is a symmetric monoidal n-fold Segal space; it contains `x` when an object of it has image equivalent to `x` in `A`. -/
def IsKDualizableObject (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ι : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj),
    Mono ι ∧ IsSymmetricMonoidal D ∧ IsKDualizable k D ∧
      IsEquivalentObj (A.obj (1 : ℕ))
        (((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) x

end HigherCat
