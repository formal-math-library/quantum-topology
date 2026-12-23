/-
The reverse of a monoidal infinity-category.
-/
import Canon.InfinityCat.DeltaMonoidal
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# The reverse of a monoidal infinity-category

A monoidal infinity-category is given by a map `p : C ⟶ N(Δᵒᵖ)`.  Reversing every linear order
is an involution of the simplex category that fixes each object; composing `p` with it gives
the same infinity-category with the tensor product in the opposite order.

## Main definitions

* `InfinityCat.DeltaN.reverse`: the involution of `Δⁿ` that reverses all linear orders.
* `InfinityCat.reversedMonoidal p`: the reverse of `p`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The involution of `Δⁿ` that reverses every linear order: it fixes the objects and sends a
family of maps `f` to the family `i ↦ top - f (top - i)`. -/
def DeltaN.reverse (n : ℕ) : DeltaN.{u} n ⥤ DeltaN.{u} n where
  obj X := X
  map f := fun k => SimplexCategory.rev.map (f k)
  map_id X := funext fun k => SimplexCategory.rev.map_id (X.shape k)
  map_comp f g := funext fun k => SimplexCategory.rev.map_comp (f k) (g k)

/-- The involution of `N((Δⁿ)ᵒᵖ)` induced by the reversal of linear orders. -/
def NDelta.reverse (n : ℕ) : NDelta.{u} n ⟶ NDelta.{u} n :=
  nerveMap (DeltaN.reverse.{u} n).op

/-- The *reverse* of a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)`: the same simplicial set over
`N(Δᵒᵖ)` by `p` followed by the reversal of linear orders.  Its underlying infinity-category and
its unit are those of `p`, and the tensor product of `x` and `y` is that of `y` and `x` for `p`;
it is the algebra with multiplication reversed of an algebra in infinity-categories.

See more: lurie-ha p.456
See more: ben-zvi-francis-nadler-integral-transforms p.5
Convention: defined for every map to the base; the reversal is the one induced by the order-reversing automorphism of the simplex category, which fixes objects. -/
def reversedMonoidal {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) : C ⟶ NDelta.{u} 1 :=
  p ≫ NDelta.reverse 1

end InfinityCat
