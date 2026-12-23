import Canon.Geometry.Manifold.StructuredManifold.StructuredSite

/-!
# Open embeddings of structured manifolds

A morphism of a category that lies over the smooth manifolds by a reduction functor is an open
embedding when it is strongly cartesian and its reduction is an open embedding of manifolds. For
the smooth manifolds themselves, with the identity as reduction, these are the open embeddings of
manifolds.
-/

open CategoryTheory

noncomputable section

namespace Manifold

/-- A morphism `f` of a category `C` with a reduction functor `ℜ` to the small smooth manifolds
is an open embedding when it is strongly cartesian for `ℜ` and its reduction `ℜ.map f` is an open
embedding of manifolds.

See more: grady-pavlov-extended-field-theories-local p.8

Convention: stated for every functor `ℜ` from a category to `SmallSmoothManifoldCat`, the site structure and the embedding of manifolds playing no role; for a site of structured manifolds `S` the functor is `S.reduction`. Cartesian means strongly cartesian, as in Mathlib's `CategoryTheory.Functor.IsStronglyCartesian`. -/
def IsStructuredOpenEmbedding {C : Type*} [Category C] (ℜ : C ⥤ SmallSmoothManifoldCat)
    {X Y : C} (f : X ⟶ Y) : Prop :=
  ℜ.IsStronglyCartesian (ℜ.map f) f ∧ IsSmoothOpenEmbedding (ℜ.map f)

end Manifold

end
