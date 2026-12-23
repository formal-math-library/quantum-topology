import Canon.Geometry.Manifold.StructuredManifold.OpenEmbedding

/-!
# Submersions of structured manifolds

A morphism of a site of structured manifolds is a submersion with `d`-dimensional fibres when,
near every point of its domain, it is isomorphic to the projection of the product of the embedded
cartesian space `ℝ^d` with a structured cartesian space onto that space.
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StructuredSite

/-- A morphism `f : X ⟶ Y` of a site of structured manifolds is a submersion with
`d`-dimensional fibres when every point of the reduction of `X` lies in the reduction of an open
embedding `a : V ⟶ X` on which `f` is a projection: there are an open embedding `b : U ⟶ Y` of a
structured cartesian space `U`, a cartesian space `D` of dimension `d` and an isomorphism `e` of
`V` with the product of the embedded `D` and `U`, such that `a ≫ f` is `e` followed by the
projection to `U` and by `b`.

See more: grady-pavlov-extended-field-theories-local p.8

Convention: `ℝ^d` is any small smooth manifold diffeomorphic to `ℝ^d`; locally on `X` is read through the points of the reduction of `X`, which by the covering law of the site is the same as a covering family of `X`. -/
def IsSubmersion (S : StructuredSite) (d : ℕ) {X Y : S.Obj} (f : X ⟶ Y) : Prop :=
  ∀ x : S.reduction.obj X, ∃ (V : S.Obj) (a : V ⟶ X) (U : S.Obj) (b : U ⟶ Y)
    (D : SmallSmoothManifoldCat) (e : V ≅ S.embedding.obj D ⨯ U),
    IsStructuredOpenEmbedding S.reduction a ∧ x ∈ Set.range (S.reduction.map a) ∧
      IsStructuredOpenEmbedding S.reduction b ∧ IsEuclidean D d ∧ S.cartesian U ∧
      a ≫ f = e.hom ≫ prod.snd ≫ b

end StructuredSite

end Manifold

end
