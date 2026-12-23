/-
Sifted infinity-categories.
-/
import Canon.InfinityCat.Cofinal
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Sifted ∞-categories

An ∞-category `K` is sifted when it has an object and its diagonal functor `K ⟶ K × K` is
final.

## Main definitions

* `InfinityCat.IsSiftedCategory K`: the ∞-category `K` is sifted.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- An ∞-category `K` is *sifted* if it has at least one object and its diagonal functor
`K ⟶ K × K`, which sends an object `k` to the pair `(k, k)`, is final.

See more: ayala-francis-tanaka-stratified p.12
Convention: an ∞-category is a quasicategory, a term of `SSet.QCat`, and its objects are its vertices; a functor is final when it is a cofinal map of simplicial sets, `InfinityCat.IsCofinal`. -/
def IsSiftedCategory (K : SSet.QCat.{u}) : Prop :=
  Nonempty (K.obj _⦋0⦌) ∧ IsCofinal (lift (𝟙 K.obj) (𝟙 K.obj))

end InfinityCat
