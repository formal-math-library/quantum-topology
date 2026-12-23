/-
The cobordism category of closed oriented manifolds, as an object of the category of categories.
-/
import Canon.Bordism.Category
import Mathlib.CategoryTheory.Category.Cat

/-!
# The cobordism category

The cobordism category of closed oriented manifolds of dimension `d` has these manifolds as
objects and the classes of compact oriented cobordisms of dimension `d + 1` as morphisms.  Two
cobordisms give the same morphism when a diffeomorphism between them respects the
identifications of the boundaries.  Cobordisms are composed by gluing along the common end, and
the identity of a manifold is the cylinder over it.

## Main definitions

* `BordismB.cobordismCat d`: the cobordism category of closed oriented `d`-manifolds.
-/

open CategoryTheory

noncomputable section

namespace BordismB

/-- The **cobordism category** of closed oriented manifolds of dimension `d`.

Its objects are the closed oriented manifolds of dimension `d`.  A morphism from `M` to `N` is
the class of a compact oriented manifold `W` of dimension `d + 1` with an identification of its
boundary with the disjoint union of `M` and `N`, one of the two with the opposite orientation:
a `BordismB M N`.  Two of them give the same morphism when an orientation-preserving
diffeomorphism between them is compatible with the identifications of the boundaries; the
morphism of `W` is `Hom.mk W`.  The composite of the morphisms of `W : M → N` and of
`W' : N → P` is the morphism of the manifold made by gluing `W` and `W'` along `N`, and the
identity of `M` is the morphism of the cylinder over `M`, the product of `M` with the unit
interval.

See more: juhasz-tqft-via-surgery p.9
Convention: the category is `BordismB.ClosedOrientedManifold.category`, an object of Mathlib's category of categories; its bordisms have boundary `M` reversed together with `N`: as in the source, the incoming end is identified reversing the boundary orientation, the outgoing end preserving it. -/
def cobordismCat (d : ℕ) : Cat.{1, 1} :=
  Cat.of (ClosedOrientedManifold d)

end BordismB
