import Canon.InfinityCat.ExchangeMap

/-!
# Base change for left adjoints

A transformation filling a square of functors that are right adjoints on two parallel sides has a
mate between the composites through the left adjoints.  Base change for the left adjoints says
that this mate is an equivalence, as for `f'_! g'^* → g^* f_!`.

## Main definition

* `InfinityCat.SatisfiesLeftBaseChange`: the mate exists and every mate is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- Let `F` and `F'` be left adjoint to `G` and `G'` and let `β` be a transformation from `G`
followed by `a` to `b` followed by `G'`.  The square *satisfies base change for the left adjoints*
if some transformation `δ` from `a` followed by `F'` to `F` followed by `b` has `β` as its
exchange map, so that `δ` is the mate of `β`, and every such `δ` is invertible.  For pullbacks
with left adjoints this is base change `f'_! g'^* ≃ g^* f_!`.

See more: standard notion (Lurie, Higher Algebra, 4.7.4.13, with left adjoints)
Convention: the mate is given as a condition, through the exchange map of the opposite direction; the two directions are inverse bijections on homotopy classes of transformations. -/
def SatisfiesLeftBaseChange (adj : Adjunction F G) (adj' : Adjunction F' G') (a : C ⟶ C')
    (b : D ⟶ D') (β : D.obj ⊗ Δ[1] ⟶ C'.obj) : Prop :=
  (∃ δ, IsExchangeMap adj adj' a b δ β) ∧
    ∀ δ, IsExchangeMap adj adj' a b δ β → IsInvertibleTransformation δ

end InfinityCat
