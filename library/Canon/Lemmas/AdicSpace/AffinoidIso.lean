import Canon.AlgebraicGeometry.Adic.ValuedSpace.TopRinged

/-!
# Isomorphisms of `(V)` as isomorphisms of topologically ringed spaces

A morphism of the category `(V)` of valued locally ringed spaces over a complete nonarchimedean
field `k` is a morphism of the underlying spaces with presheaves of topological rings, and this
is compatible with composition. So an isomorphism `X ≅ Y` of `(V)` gives an isomorphism of these
underlying spaces, which can be composed with an isomorphism of `Y` with an affinoid adic space.

## Main definitions

* `AlgebraicGeometry.ValuedSpaceOver.topHom`: the morphism of spaces with presheaves of
  topological rings underlying a morphism of `(V)`.
* `AlgebraicGeometry.ValuedSpaceOver.topIso`: the isomorphism underlying an isomorphism of `(V)`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ValuedSpaceOver

universe u v

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

namespace AlgebraicGeometry.ValuedSpaceOver

/-- The morphism of spaces with presheaves of topological rings underlying a morphism of `(V)`:
the same map of spaces, with the maps of sections, which are continuous. -/
def topHom {X Y : ValuedSpaceOver.{u, v} k} (f : X ⟶ Y) :
    X.toTopPresheafedSpace ⟶ Y.toTopPresheafedSpace where
  base := f.1.base
  c :=
    { app := fun U => ⟨(f.1.c.app U).hom, f.2.1 U.unop⟩
      naturality := fun _ _ i =>
        Subtype.ext (congrArg CommRingCat.Hom.hom (f.1.c.naturality i)) }

/-- The identity of `(V)` has the identity as underlying morphism. -/
theorem topHom_id (X : ValuedSpaceOver.{u, v} k) : topHom (𝟙 X) = 𝟙 X.toTopPresheafedSpace :=
  rfl

/-- The underlying morphism of a composite in `(V)` is the composite of the underlying
morphisms. -/
theorem topHom_comp {X Y Z : ValuedSpaceOver.{u, v} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    topHom (f ≫ g) = topHom f ≫ topHom g :=
  rfl

/-- The isomorphism of spaces with presheaves of topological rings underlying an isomorphism of
`(V)`. -/
def topIso {X Y : ValuedSpaceOver.{u, v} k} (e : X ≅ Y) :
    X.toTopPresheafedSpace ≅ Y.toTopPresheafedSpace where
  hom := topHom e.hom
  inv := topHom e.inv
  hom_inv_id := by rw [← topHom_comp, e.hom_inv_id, topHom_id]
  inv_hom_id := by rw [← topHom_comp, e.inv_hom_id, topHom_id]

end AlgebraicGeometry.ValuedSpaceOver
