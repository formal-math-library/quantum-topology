import Canon.AlgebraicGeometry.Perverse.Semismall

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism `f : X ⟶ Y` is essentially semismall if
`dim (X ×_Y X) + dim f(X) ≤ 2 dim X`. Equivalently, over each stratum `S` of its image the
fibre dimension `d_S` exceeds the generic fibre dimension `r = dim X − dim f(X)` by at most
half the codimension: `2 (d_S − r) ≤ dim f(X) − dim S`. The generic fibre need not be finite,
and `f` need not be proper or surjective. The empty map is essentially semismall.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, p. 29, prose, after Lemma 9.3.
Catalogue: rt-def-essentially-semi-small-map. -/
def IsEssentiallySemismall : Prop :=
  topologicalKrullDim ↥(pullback f f : Scheme.{u}) + topologicalKrullDim (Set.range f) ≤
    topologicalKrullDim X + topologicalKrullDim X

end AlgebraicGeometry.Scheme.Hom
