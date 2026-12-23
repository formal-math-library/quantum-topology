import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.InfinityCat.Equivalence

/-!
# Descent for left fibrations and sheafified left Kan extensions

A left fibration over `B` is a functor from `B` to spaces. Its mapping space from a simplicial
set `T` over `B` is the space of families of points over `T`: for `T` a cone over a diagram in
`B`, the restriction to the diagram is an equivalence exactly when the functor carries the cone to
a limit of spaces.

## Main definitions

* `SSet.overSHomPrecomp`: restriction of mapping spaces over `B`.
* `SSet.IsLocalAlong`: the descent condition along a map over `B`.
* `SSet.IsUniversalMapTo`: a map from `T` to a left fibration with a property, universal among
  such maps; for `T` a left fibration over a subcategory of `B` and the property of being a stack,
  this is the stackification of the left Kan extension.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet

variable {B : SSet.{u}}

/-- Restriction along a map `g : T ⟶ T'` over `B`, as a map of mapping spaces over `B` into
`W`.

See more: standard textbooks
Convention: precomposition with g in every simplicial degree. -/
noncomputable def overSHomPrecomp {T T' : Over B} (g : T ⟶ T') (W : Over B) :
    overSHom T' W ⟶ overSHom T W :=
  Subfunctor.lift ((overSHomFibre T' W).ι ≫ eHomWhiskerRight SSet g.left W.left) (by
    rintro n _ ⟨σ, rfl⟩ m f
    change (g.left.app m ≫ σ.1.app m f) ≫ W.hom.app m = T.hom.app m
    rw [Category.assoc, σ.2 m f]
    exact congr_app (Over.w g) m)

/-- A simplicial set `W` over `B` is *local along* a map `g : T ⟶ T'` over `B` if restriction
along `g` is an equivalence from the space of maps `T' ⟶ W` over `B` to the space of maps
`T ⟶ W` over `B`. For a left fibration `W` and `g` the inclusion of a diagram in a cone over it,
this says that the functor classified by `W` carries the cone to a limit of spaces.

See more: standard textbooks
Convention: the mapping spaces are the strict ones of simplicial sets over `B`, which are the derived ones when `W` is a left fibration; no condition is put on `W` here. -/
def IsLocalAlong {T T' : Over B} (g : T ⟶ T') (W : Over B) : Prop :=
  InfinityCat.IsEquivalence (overSHomPrecomp g W)

/-- A map `η : T ⟶ W` over `B` is *universal among maps from `T` to left fibrations with the
property `P`*: `W` is a left fibration with the property, and restriction along `η` is an
equivalence `Map_B(W, W') ≅ Map_B(T, W')` for every left fibration `W'` with the property.

For `T` a left fibration over `A`, pushed to `B` along `i : A ⟶ B`, and `P` the property of being a
sheaf, this says that `η` exhibits `W` as the sheafification of the left Kan extension along `i`
of the functor classified by `T`: that composite is left adjoint to restriction of sheaves along
`i`.

See more: standard textbooks -/
def IsUniversalMapTo (P : ObjectProperty (Over B)) {T W : Over B} (η : T ⟶ W) : Prop :=
  leftFibrations W.hom ∧ P W ∧
    ∀ W' : Over B, leftFibrations W'.hom → P W' → IsLocalAlong η W'

end SSet
