import Canon.CategoryTheory.Monoidal.Functor.Strong
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Linear representations of symmetric monoidal categories

A linear representation of a symmetric monoidal category is a symmetric monoidal functor from it to
vector spaces.

## Main definition

* `CategoryTheory.LinearRepresentation`
-/

open CategoryTheory MonoidalCategory

universe u v u₁ v₁

namespace CategoryTheory

variable (K : Type v) [Field K] (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
  [SymmetricCategory V]

/-- A linear representation of the symmetric monoidal category `(V, ⊗, 𝟙, β)` over the field `K`
is a symmetric (braided strong) monoidal functor `V ⥤ Vect_K`, `Vect_K` being all `K`-vector
spaces with `⊗_K`, unit `K` and the swap; with monoidal natural transformations as morphisms they
form the category `Repr_K(V) = SymMonCat(V, Vect_K)`.
The source defines strict monoidal functors only and treats `Vect_K` as if it were strict. It is
not, so here the comparison maps `F X ⊗ F Y ≅ F (X ⊗ Y)` are isomorphisms that need not be
identities. A natural transformation between the underlying functors is a morphism of `Repr_K(V)`
exactly when it is monoidal.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.10 (its last
paragraph), p. 34.
Catalogue: qt-def-linear-representation-of-a-symmetric-monoidal-category. -/
abbrev LinearRepresentation : Type _ := BraidedFunctor V (ModuleCat.{v} K)

end CategoryTheory
