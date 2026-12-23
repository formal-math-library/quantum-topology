import Canon.InfinityCat.ExchangeMap

/-!
# Squares with invertible exchange map

A square of left adjoints has an exchange map between the composites through the right adjoints.
The base change property of the square says that this map is invertible.

## Main definitions

* `InfinityCat.IsExchangeEquivalence`: the exchange map of a square is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- The square filled by `α` *has an invertible exchange map*: the transformation from `G`
followed by `a` to `b` followed by `G'` that the square induces is an equivalence of functors.

See more: lurie-ha p.697 ; gaitsgory-rozenblyum-vol1 p.234
Convention: the exchange map is unique up to homotopy, so it is enough that one is invertible; invertible means invertible on every object, and the square need not commute up to equivalence. -/
def IsExchangeEquivalence (adj : Adjunction F G) (adj' : Adjunction F' G') (a : C ⟶ C')
    (b : D ⟶ D') (α : C.obj ⊗ Δ[1] ⟶ D'.obj) : Prop :=
  ∃ d, IsExchangeMap adj adj' a b α d ∧ IsInvertibleTransformation d

end InfinityCat
