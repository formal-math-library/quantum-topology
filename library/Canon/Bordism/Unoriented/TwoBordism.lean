/-
Collared bordisms with corners between collared bordisms, without orientations.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Bordism.Unoriented.Cylinder

/-!
# Bordisms between unoriented bordisms

The 2-morphism representatives of the unoriented bordism bicategory whose objects are the closed
manifolds of dimension `m`, and whose 1-morphisms are the collared bordisms
`Unoriented.BordismB M N` of dimension `m + 1`.  For `m = 0` these are the compact surfaces with
corners between compact 1-manifolds with boundary.

## Main definitions

* `Unoriented.BordismB.TwoBordism S T`: a bordism of dimension `m + 2`, with corners, from the
  bordism `S` to the bordism `T`, both from `M` to `N`, with collars of its four faces.
* `Unoriented.BordismB.TwoBordism.Equiv W W'`: the two are diffeomorphic, by a diffeomorphism
  which respects the four collars near the boundary.

The cylinder `[0, 1] × S`, a bordism from `S` to `S`, is
`Unoriented.BordismB.TwoBordism.cylinder` in `Canon.Bordism.Unoriented.TwoCylinder`; the classes
of bordisms from `S` to `T` are `Unoriented.BordismB.TwoBordism.Class` in
`Canon.Bordism.Unoriented.TwoClass`.

## Implementation notes

This is the oriented notion `BordismB.TwoBordism` of `Canon.Bordism.TwoBordism` with the
orientations left out; the declarations keep their names inside the namespace `Unoriented`.

The manifold of a `TwoBordism` is modelled on `[0, ∞) × ([0, ∞) × ℝ^m)`, Mathlib's
`(𝓡∂ 1).prod (𝓡∂ (m + 1))`: every point has a neighbourhood which looks like a neighbourhood of
a point of the interior, of a face, or of a corner of codimension two.  With this model the
products `[0, ∞) × S` and `[0, 1] × S` over a bordism `S` are manifolds of the right kind without
any change of charts.  The two sides are the cylinders `Unoriented.BordismB.cylinder M` and
`Unoriented.BordismB.cylinder N`, so that all four faces are bordisms, and all four collars have
the form of the collars of an `Unoriented.BordismB`.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- A bordism of dimension `m + 2`, with corners, from the bordism `S` to the bordism `T`, both
from `M` to `N`, without orientation: a compact smooth manifold with corners `W`, modelled on
`[0, ∞) × ([0, ∞) × ℝ^m)`, with a collar of each of its four faces.  The faces of the first kind
are the source `S` and the target `T`; the faces of the second kind are the two sides, the
cylinders `[0, 1] × M` and `[0, 1] × N`.  The collars `sourceCollar : [0, ∞) × S → W`,
`targetCollar : [0, ∞) × T → W`, `inCollar : [0, ∞) × ([0, 1] × M) → W` and
`outCollar : [0, ∞) × ([0, 1] × N) → W` are diffeomorphisms onto open subsets of `W`.  The
collars of the source and of the target have disjoint images, and so have the collars of the two
sides; the boundary of `W` consists of the points of the four collars at half-line coordinate
`0`.  Near the corners the collars fit together: for small `s` and `t`, the collar of the source
at `(s, S.inCollar (t, x))` is the collar of the side `[0, 1] × M` at `t` and at the point
`(cylinder M).inCollar (s, x)` of the collar of the end `{0} × M` of the cylinder; the collar of
the target at `(s, T.inCollar (t, x))` is the collar of the side at `t` and at the point
`(cylinder M).outCollar (s, x)` of the collar of the end `{1} × M`; and likewise over `N`, with
the collars of `N` in `S` and in `T`.  So the ends of `S` lie over `{0} × M` and `{0} × N`, the
ends of `T` over `{1} × M` and `{1} × N`, by the identifications which `S` and `T` carry.

See more: schommer-pries-thesis-2d-extended-tqft p.227
See more: schommer-pries-thesis-2d-extended-tqft p.207
See more: schommer-pries-thesis-2d-extended-tqft p.207
Convention: Definition 3.38 with identity `hin`, `hout`, as in `H(Bord_d)`: a co-oriented halation is a collar, the half line pointing into `W`; collars form an ⟨2⟩-diagram as in Lemma 3.7, so that of `∂₀` or `∂₁` is one embedding and they agree at corners; sides are segment times `M`, `N`, `0` at the source. -/
structure TwoBordism (S T : BordismB M N) where
  /-- The set of points of the bordism. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) carrier]
  [isManifold : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ carrier]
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
  isLocalDiffeomorph_targetCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ targetCollar
  injective_targetCollar : Function.Injective targetCollar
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

/-- Two bordisms from `S` to `T` are equivalent when there is a diffeomorphism between them
which agrees with the four collars near the boundary: for some `ε > 0` it carries
`W.sourceCollar (t, p)` to `W'.sourceCollar (t, p)` whenever `t < ε`, and likewise for the collar
of the target and for the collars of the two sides.  Such a diffeomorphism carries each of the
four faces of `W` onto the corresponding face of `W'`, compatibly with their identifications.

See more: schommer-pries-thesis-2d-extended-tqft p.228
Convention: isomorphism relative to the boundary of haloed 2-bordisms (Def. 3.38), both ends fixed by the identity: a face's halation is the germ of its collar, so it is agreement with the four collars near coordinate 0, equivalent, by uniqueness of collars, to agreement on the four faces; no orientations. -/
def Equiv (W W' : TwoBordism S T) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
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

end

end Unoriented
