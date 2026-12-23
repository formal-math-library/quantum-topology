import Canon.HigherCat.Adjoints
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.Pointed

/-!
# The free k-monoidal higher category with duals on one object

Baez and Dolan speak of a weak `k`-tuply monoidal `n`-category with duals that is free on one
object. In the model by deloopings this is a `(k+n)`-uple simplicial space with a base and a point
of the level `(1, …, 1, 0, …, 0)` with `k` ones whose boundary lies in the base, an object of the
monoidal `n`-category that it deloops. The space must present a category of that kind, and monoidal
functors out of it must be classified by their value on the chosen object.

The same category has many presentations. So the monoidal functors are taken into complete
targets, into which equivalent presentations have the same maps.

## Main definitions

* `HigherCat.IsFreeKMonoidalWithDualsOn j a`: the space `A`, with base `j : A₀ ⟶ A`, presents the
  free `k`-monoidal `n`-category with duals on the object `a`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The `(k+n)`-uple simplicial space `A`, with base `j : A₀ ⟶ A`, presents the free `k`-tuply
monoidal `n`-category with duals on the single object `a`, in delooped form.

The base is the distinguished object of the delooping, a point up to weak equivalence: every level
of `A₀` is weakly contractible, as the point and the spaces of intervals of the empty tangles are.

It is of that kind: `A` maps by a weak homotopy equivalence at every level to a `(k+n)`-fold Segal
space `A'` that has a completion `Y` in common with a `k`-monoidal complete `n`-fold Segal space
`T` whose delooping has adjoints in all dimensions.

The boundary of `a` lies in the base, by a map `b` from the boundary of the `k`-cell to `A₀`. So `a`
is a `k`-fold endomorphism of the distinguished object, which is an object of the monoidal
`n`-category.

It is free on `a`. A target is an object `x` of a complete `(k+n)`-fold Segal space `X` with
adjoints, in the universe `u`. It stands for the `k`-monoidal `n`-category with duals whose objects
are the `k`-fold endomorphisms of `x`, and the monoidal functors to it are the maps from `A` to `X`
that are constant at `x` on the base. Restriction to `a` is a weak homotopy equivalence from the
space of these maps to the space of `k`-fold endomorphisms of `x`. So a monoidal functor may send
`a` to any object, and it is determined by that object up to a contractible space of choices.

See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: n-categories are (∞,n)-categories, k-monoidal by deloopings, with duals if these have all adjoints; free: pointed maps of deloopings, the monoidal functors, are classified by the value at `a`; the object is a map `j` from a levelwise contractible space; `A` is small, need not be fibrant or complete. -/
def IsFreeKMonoidalWithDualsOn {n k : ℕ} {A₀ A : NUpleSimplicialSpace.{0} (k + n)} (j : A₀ ⟶ A)
    (a : A.obj (op (cellIndex (k + n) k)) _⦋0⦌) : Prop :=
  (∀ K, IsWeakEquivalence (CartesianMonoidalCategory.toUnit (A₀.obj K))) ∧
  (∃ (A' T Y : NUpleSimplicialSpace.{0} (k + n)) (i : A ⟶ A') (c : A' ⟶ Y) (d : T ⟶ Y),
      (∀ K, IsWeakEquivalence (i.app K)) ∧ IsCompletion c ∧ IsCompletion d ∧
        IsKMonoidal k 0 T ∧ HasAdjoints T) ∧
    ∃ (b : representableBoundary.{u} (cellIndex (k + n) k) ⟶ A₀ ⋙ SSet.uliftFunctor.{u, 0})
      (hb : representableBoundaryι _ ≫
          representable.desc (C := A ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) =
        b ≫ Functor.whiskerRight j SSet.uliftFunctor.{u, 0}),
      ∀ X : NUpleSimplicialSpace.{u} (k + n), IsCompleteNFoldSegal X → HasAdjoints X →
        ∀ x : X.Obj, IsWeakEquivalence (Y := kEnd k X x) (pointedMapSpace.map b _ hb X x)

end HigherCat
