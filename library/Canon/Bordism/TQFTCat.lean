/-
The category of topological quantum field theories over a field.
-/
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category `nTQFT_k`

A topological quantum field theory of dimension `n` over a field `k` is a symmetric monoidal
functor from the category of closed oriented manifolds of dimension `n - 1` and classes of
oriented bordisms, with the disjoint union, to the category of vector spaces over `k`, with the
tensor product.  These functors and the monoidal natural transformations between them form the
category `nTQFT_k`.

* `BordismB.tqftCat k m`: the category `nTQFT_k` for `n = m + 1`.
-/

open CategoryTheory

universe u

noncomputable section

namespace BordismB

/-- The category `nTQFT_k` of the topological quantum field theories of dimension `n = m + 1` over
a field `k`, that is the category `SymMonCat(nCob, Vect(k))` of the linear representations of the
bordism category `nCob`.  Its objects are the symmetric monoidal functors from the category of
closed oriented `m`-manifolds and classes of oriented bordisms between them, with the disjoint
union as tensor product, to the category of vector spaces over `k`, with the tensor product over
`k`, the unit `k` and the standard symmetry.  A morphism between two such functors is a monoidal
natural transformation from the first to the second; morphisms are composed componentwise, and
the identities are the identity transformations.

See more: kock-frobenius-algebras-2d-tqft-notes p.34
Convention: the index `m` is the dimension of the objects of the bordism category, so the source's `n` is `m + 1`; the category is an object of Mathlib's category of categories, with objects `BordismB.TQFT m (ModuleCat k)` and structure `BordismB.TQFT.category`; vector spaces lie in the universe of `k`. -/
def tqftCat (k : Type u) [Field k] (m : ℕ) : Cat.{max 1 u, u + 1} :=
  Cat.of (TQFT m (ModuleCat.{u} k))

end BordismB

end
