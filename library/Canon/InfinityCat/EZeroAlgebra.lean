import Canon.InfinityCat.SymmetricMonoidal

/-!
# E₀-algebras in a symmetric monoidal infinity-category

An `E₀`-algebra in a symmetric monoidal infinity-category is an object `A` with a unit map
from the monoidal unit to `A`, and nothing else.  In a symmetric monoidal infinity-category
`q : V ⟶ N(Fin_*)` the unit objects are the targets of the `q`-coCartesian edges over the map
from `{*}` to `{*, 1}`.

## Main definitions

* `InfinityCat.IsEZeroAlgebra q A η`: the object `A` with the edge `η` is an `E₀`-algebra in
  `q`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {V : SSet.{u}}

/-- The vertex `A` of `V` together with the edge `η` of `V` is an *`E₀`-algebra* in the
symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)`: the edge `η`, the unit map, is a
morphism of the underlying infinity-category of `q` with target `A` whose source is a unit
object, the target of a `q`-coCartesian edge lying over the map from `{*}` to `{*, 1}`.
There is no multiplication and no further structure.

See more: lurie-classification-tft-cobordism-hypothesis p.87
See more: lurie-classification-tft-cobordism-hypothesis p.87
Convention: the monoidal unit is any unit object, these being equivalent to one another; the statement is false when `q` is not a symmetric monoidal infinity-category. -/
def IsEZeroAlgebra (q : V ⟶ NFin.{u}) (A : V _⦋0⦌) (η : V _⦋1⦌) : Prop :=
  IsSymmetricMonoidal q ∧ η ∈ (underlying q).obj _ ∧ V.δ 0 η = A ∧
    ∃ e : V _⦋1⦌, q.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q e ∧
      V.δ 0 e = V.δ 1 η

end InfinityCat
