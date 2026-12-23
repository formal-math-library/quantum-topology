/-
The pleated surfaces with pleating locus a given ideal triangulation.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.ProjectiveLift
import Canon.Surface.IdealTriangulation
import Canon.Topology.Covering.Deck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Covering.Basic

/-!
# The pleated surfaces with pleating locus an ideal triangulation

Let `S` be a punctured surface with an ideal triangulation `T`, and let `p : X → S` be its
universal cover.  A pleated surface with pleating locus `T` consists of two pieces of data, a map
from `X` to hyperbolic space `ℍ³` and a homomorphism from the fundamental group of `S` to the
group `PSL(2, ℂ)` of the orientation preserving isometries of `ℍ³`, which satisfy three
requirements: on the edges of the lifted triangulation, on its faces, and the equivariance of
the map.  The fundamental group acts on `X` through the deck transformations of `p`, and the
homomorphism is defined on the group of these.

## Main definitions

* `Hyperbolic.pslIsometry`: the group `PSL(2, ℂ)` as a group of isometries of `ℍ³`.
* `Hyperbolic.PleatedSurface T p`: the pleated surfaces with pleating locus `T`, on the universal
  cover `p`.
-/

universe u

namespace Hyperbolic

/-- The group `PSL(2, ℂ)` as a group of isometries of hyperbolic space `ℍ³`: the class of a
matrix `g` of `SL(2, ℂ)` is sent to the isometry `Hyperbolic.moebius g`, the Poincaré extension
of the Möbius transformation of `g`.  The two matrices `g` and `-g` above a class give the same
isometry. -/
noncomputable def pslIsometry :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ)) moebius fun g hg =>
    (moebius_eq_one_iff g).2
      ((Pleated.coe_eq_coe_iff 1 g).1 ((QuotientGroup.eq_one_iff g).2 hg).symm)

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]

/-- A *pleated surface with pleating locus* the ideal triangulation `T` of the space `S`, on the
universal cover `p : X → S` of `S`: a map `toFun` from `X` to hyperbolic space `ℍ³` together with
a group homomorphism `holonomy` to `PSL(2, ℂ)` from the group of the deck transformations of
`p`, the homeomorphisms `D` of `X` with `p ∘ D = p`, such that

* `p` is a universal cover of `S`: a surjective covering map from a simply connected space;
* `toFun` sends each connected component of the preimage of an edge of `T` homeomorphically onto
  a complete geodesic of `ℍ³`;
* `toFun` sends the closure of each connected component of the complement of the preimage of the
  edges homeomorphically onto an ideal triangle of `ℍ³`, a triangle with its three vertices on
  the sphere at infinity;
* `toFun` is equivariant: for every deck transformation `D` and every point `x` of `X`, the
  point `toFun (D x)` is the image of `toFun x` under the isometry `holonomy D` of `ℍ³`.

See more: bonahon-liu-quantum-teichmuller-representations p.28
See more: bonahon-wong-representations-II p.10
Convention: the homomorphism is defined on the group of the deck transformations of the universal cover `p`, through which `π₁(S)` acts on the cover and to which it is isomorphic; the cover is a parameter; `S` may be any space with an ideal triangulation. -/
structure PleatedSurface (T : Surface.IdealTriangulation S F E) (p : C(X, S)) where
  /-- The map from the universal cover to hyperbolic space. -/
  toFun : X → UpperHalfSpace
  /-- The homomorphism to `PSL(2, ℂ)`, on the group of the deck transformations of the cover. -/
  holonomy : deckTransformations (p : X → S) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ
  /-- The cover is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- The cover is onto. -/
  surjective : Function.Surjective p
  /-- The covering space is simply connected. -/
  simplyConnectedSpace : SimplyConnectedSpace X
  /-- Each connected component of the preimage of an edge goes homeomorphically onto a complete
  geodesic. -/
  edge : ∀ e : E, ∀ x ∈ p ⁻¹' T.edgeSet e,
    Topology.IsEmbedding ((connectedComponentIn (p ⁻¹' T.edgeSet e) x).domRestrict toFun) ∧
      IsGeodesicLine (toFun '' connectedComponentIn (p ⁻¹' T.edgeSet e) x)
  /-- The closure of each connected component of the complement of the preimage of the edges
  goes homeomorphically onto an ideal triangle. -/
  face : ∀ x ∈ (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ,
    Topology.IsEmbedding
        ((closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)).domRestrict toFun) ∧
      IsIdealTriangle (toFun '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x))
  /-- The map is equivariant for the homomorphism. -/
  equivariant : ∀ (D : deckTransformations (p : X → S)) (x : X),
    toFun (D.1 x) = pslIsometry (holonomy D) (toFun x)

end Hyperbolic
