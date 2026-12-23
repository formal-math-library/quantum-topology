/-
Collared oriented bordisms with corners between collared oriented bordisms.
-/
import Canon.Bordism.Basic
import Canon.Bordism.Cylinder

/-!
# Bordisms between bordisms

The 2-morphism representatives of the oriented bordism bicategory whose objects are the closed
oriented manifolds of dimension `m`, and whose 1-morphisms are the collared oriented bordisms
`BordismB M N` of dimension `m + 1`.  For `m = 1` these are the oriented 3-manifolds with corners
between oriented surfaces with boundary.

## Main definitions

* `BordismB.TwoBordism S T`: an oriented bordism of dimension `m + 2`, with corners, from the
  bordism `S` to the bordism `T`, both from `M` to `N`, with collars of its four faces.
* `BordismB.TwoBordism.Equiv W W'`: the two are diffeomorphic, by an orientation-preserving
  diffeomorphism which respects the four collars near the boundary.

The cylinder `[0, 1] × S`, a bordism from `S` to `S`, is `BordismB.TwoBordism.cylinder` in
`Canon.Bordism.TwoCylinder`.

## Implementation notes

The manifold of a `TwoBordism` is modelled on `[0, ∞) × ([0, ∞) × ℝ^m)`, Mathlib's
`(𝓡∂ 1).prod (𝓡∂ (m + 1))`: its points have neighbourhoods which look like a neighbourhood of a
point of the interior, of a face or of a corner of codimension two.  With this model the products
`[0, ∞) × S` and `[0, 1] × S` over a bordism `S` are manifolds of the right kind without any
change of charts.  The two sides are the cylinders `BordismB.cylinder M` and
`BordismB.cylinder N`, so that the four faces are bordisms and all four collars have the same
form as the collars of a `BordismB`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- An oriented bordism of dimension `m + 2`, with corners, from the bordism `S` to the bordism
`T`, both from `M` to `N`: a compact oriented smooth manifold with corners `W`, modelled on
`[0, ∞) × ([0, ∞) × ℝ^m)`, with a collar of each of its four faces.  The faces are the source
`S`, the target `T` and the two sides, the cylinders `[0, 1] × M` and `[0, 1] × N`.  The collars
`sourceCollar : [0, ∞) × S → W`, `targetCollar : [0, ∞) × T → W`,
`inCollar : [0, ∞) × ([0, 1] × M) → W` and `outCollar : [0, ∞) × ([0, 1] × N) → W` are
diffeomorphisms onto open subsets of `W`.  The collars of the source and of the target have
disjoint images, and so have the collars of the two sides; the boundary of `W` consists of the
points of the four collars at half-line coordinate `0`.  For the product orientation of
`[0, ∞) × S` the collar of the source preserves orientation, and the collar of the target
reverses the product orientation of `[0, ∞) × T`.  Near the corners the collars fit together:
for small `s` and `t`, the collar of the source at `(s, S.inCollar (t, x))` is the collar of the
side `[0, 1] × M` at `t` and at the point of the collar of the end `{0} × M` of the cylinder
with coordinates `(s, x)`; the collar of the target at `(s, T.inCollar (t, x))` is the collar of
the side at `t` and at the point of the collar of the end `{1} × M` with coordinates `(s, x)`;
and likewise over `N`.

See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: collars as for `BordismB` (Remark 2.2, first way): the boundary parametrisations are the four collars at half-line coordinate 0; the sides are read by the cylinders over `M` and `N`, with the end `{0}` in the source and `{1}` in the target; the half-line comes first in the product orientations. -/
structure TwoBordism (S T : BordismB M N) where
  /-- The set of points of the bordism. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) carrier]
  [isManifold : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ carrier]
  /-- The orientation of the bordism. -/
  orientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) carrier
  /-- The collar of the source face; the first coordinate points into the bordism. -/
  sourceCollar : EuclideanHalfSpace 1 × S.carrier → carrier
  /-- The collar of the target face; the first coordinate points into the bordism. -/
  targetCollar : EuclideanHalfSpace 1 × T.carrier → carrier
  /-- The collar of the side over `M`; the first coordinate points into the bordism. -/
  inCollar : EuclideanHalfSpace 1 × (cylinder M).carrier → carrier
  /-- The collar of the side over `N`; the first coordinate points into the bordism. -/
  outCollar : EuclideanHalfSpace 1 × (cylinder N).carrier → carrier
  isLocalDiffeomorph_sourceCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ sourceCollar
  injective_sourceCollar : Function.Injective sourceCollar
  preserves_sourceCollar :
    (BordismB.halfLine.prod S.orientation).Preserves orientation sourceCollar
  isLocalDiffeomorph_targetCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ targetCollar
  injective_targetCollar : Function.Injective targetCollar
  reverses_targetCollar :
    (BordismB.halfLine.prod T.orientation).Reverses orientation targetCollar
  isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ inCollar
  injective_inCollar : Function.Injective inCollar
  isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ outCollar
  injective_outCollar : Function.Injective outCollar
  disjoint_range_sourceCollar_targetCollar :
    Disjoint (Set.range sourceCollar) (Set.range targetCollar)
  disjoint_range_inCollar_outCollar : Disjoint (Set.range inCollar) (Set.range outCollar)
  exists_sourceCollar_inCollar : ∃ ε : ℝ, 0 < ε ∧
    ∀ (s t : EuclideanHalfSpace 1) (x : M.carrier), s.1 0 < ε → t.1 0 < ε →
      sourceCollar (s, S.inCollar (t, x)) = inCollar (t, (cylinder M).inCollar (s, x))
  exists_sourceCollar_outCollar : ∃ ε : ℝ, 0 < ε ∧
    ∀ (s t : EuclideanHalfSpace 1) (y : N.carrier), s.1 0 < ε → t.1 0 < ε →
      sourceCollar (s, S.outCollar (t, y)) = outCollar (t, (cylinder N).inCollar (s, y))
  exists_targetCollar_inCollar : ∃ ε : ℝ, 0 < ε ∧
    ∀ (s t : EuclideanHalfSpace 1) (x : M.carrier), s.1 0 < ε → t.1 0 < ε →
      targetCollar (s, T.inCollar (t, x)) = inCollar (t, (cylinder M).outCollar (s, x))
  exists_targetCollar_outCollar : ∃ ε : ℝ, 0 < ε ∧
    ∀ (s t : EuclideanHalfSpace 1) (y : N.carrier), s.1 0 < ε → t.1 0 < ε →
      targetCollar (s, T.outCollar (t, y)) = outCollar (t, (cylinder N).outCollar (s, y))
  boundary_eq : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary carrier =
    (sourceCollar '' {p | p.1.1 0 = 0} ∪ targetCollar '' {p | p.1.1 0 = 0}) ∪
      (inCollar '' {p | p.1.1 0 = 0} ∪ outCollar '' {p | p.1.1 0 = 0})

namespace TwoBordism

variable {S T : BordismB M N} (W : TwoBordism S T)

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)))
    W.carrier :=
  W.chartedSpace

instance : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.carrier := W.isManifold

/-- Two bordisms from `S` to `T` are equivalent when there is an orientation-preserving
diffeomorphism between them which agrees with the four collars near the boundary: for some
`ε > 0` it carries `W.sourceCollar (t, p)` to `W'.sourceCollar (t, p)` whenever `t < ε`, and
likewise for the collar of the target and for the collars of the two sides.

See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: with collars as data, compatibility with the boundary parametrisations is asked of the collars near the boundary, as for `BordismB.Equiv`. -/
def Equiv (W W' : TwoBordism S T) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
    W.orientation.Preserves W'.orientation ψ ∧
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        ψ (W.targetCollar p) = W'.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
        ψ (W.inCollar p) = W'.inCollar p) ∧
      ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
        ψ (W.outCollar p) = W'.outCollar p

end TwoBordism

end BordismB
