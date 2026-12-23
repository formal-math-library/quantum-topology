/-
The Bloch invariant of admissible data on a hyperbolic 3-manifold.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.IdealVertex
import Canon.Hyperbolic.SimplexSign
import Canon.RingTheory.KTheory.PreBloch
import Canon.Topology.Triangulation.OrderedGluing

/-!
# Admissible data and their class in the pre-Bloch group

A Δ-complex structure on the cusp compactification of `H³/Γ` and an equivariant map of its lifted
vertices to the sphere at infinity, with distinct values on each lifted tetrahedron, give shapes
and signs of the tetrahedra, hence a class `∑ εⱼ [zⱼ]` in the pre-Bloch group.

## Main definitions

* `FiniteTypeFoundations.IsTorsionFreeKleinian Γ`: the groups of oriented hyperbolic manifolds.
* `Hyperbolic.AdmissibleData Γ`: the triangulation, the vertex map and lifts of the tetrahedra.
* `Hyperbolic.IdealizationData.blochClass`: the class `∑ εⱼ [zⱼ]`, for admissible data `D` written
  `D.idealization.blochClass`.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups

namespace FiniteTypeFoundations

open Hyperbolic

/-- A group `Γ` of isometries of hyperbolic 3-space is a torsion-free Kleinian group: it consists
of isometries of Möbius transformations and acts freely and properly discontinuously, so that
`H³/Γ` is an oriented hyperbolic 3-manifold.

See more: purcell-hyperbolic-knot-theory p.96 ; purcell-hyperbolic-knot-theory p.99
Convention: discrete is stated as properly discontinuous and torsion-free as free, which are the same for groups of Möbius transformations, these being written as their isometries. -/
structure IsTorsionFreeKleinian (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop where
  /-- The isometries in `Γ` preserve orientation. -/
  le_range : Γ ≤ moebius.range
  /-- Only the identity of `Γ` fixes a point of hyperbolic space. -/
  free : ∀ γ ∈ Γ, ∀ p : UpperHalfSpace, γ p = p → γ = 1
  /-- Each closed ball meets only finitely many of its translates. -/
  properlyDiscontinuous : ∀ (c : UpperHalfSpace) (r : ℝ),
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      γ ∈ Γ ∧ (γ '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite

end FiniteTypeFoundations

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- An idealization of a map `f` from a glued space to the cusp compactification of a hyperbolic
manifold `H³/Γ`, where `Γ` is a torsion-free Kleinian group and `f` is continuous away from the
vertices and sends the points there into `H³/Γ`. It is a lift to hyperbolic space of each
tetrahedron without its corners, and a `Γ`-equivariant assignment of points of `ℂ ∪ {∞}` to the
corners of the lifts, under which the four corners of every tetrahedron get distinct points. At a
corner the lift tends to a point of hyperbolic space, or it tends to a point at infinity, which is
then the point of the corner: over a cusp this is the parabolic fixed point.

See more: neumann-extended-bloch-group p.41
Convention: for maps `f` given off the vertices, as Neumann and Yang have them; a triangulation of the compactification is the case of a homeomorphism; the lifts need not be geodesic; one lift of each tetrahedron is part of the data, the points of its translates being the translates of its points. -/
structure IdealizationData (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (K : OrderedGluing)
    (f : K.Space → CuspCompactification Γ) where
  /-- `H³/Γ` is an oriented hyperbolic manifold. -/
  regime : FiniteTypeFoundations.IsTorsionFreeKleinian Γ
  /-- A lift of each tetrahedron to hyperbolic space; its values at the corners are not used. -/
  lift : Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace
  /-- The lift is continuous away from the corners. -/
  continuousOn_lift : ∀ t, ContinuousOn (lift t) {x | ∀ i, x ≠ stdSimplex.vertex i}
  /-- It is a lift of `f` there. -/
  lift_spec : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
    CuspCompactification.mk (CuspidalHalfSpace.ofPoint (lift t x)) = f (K.toSpace t x)
  /-- The point at infinity of each corner of the lifts. -/
  point : Fin K.numTet → Fin 4 → OnePoint ℂ
  /-- The four corners of a tetrahedron get four distinct points. -/
  distinct : ∀ t, Function.Injective (point t)
  /-- At a corner the lift tends to the point of the corner or to a point of hyperbolic space. -/
  tendsto_lift : ∀ t i, Tendsto (lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (point t i)) ∨
    ∃ p, Tendsto (lift t) (𝓝[≠] stdSimplex.vertex i) (𝓝 p)
  /-- An element of `Γ` carries the lift of a triangle, with the points of its corners, to the lift
  of the triangle to which it is glued, with the points of the corners of that one. -/
  exists_glue : ∀ a : Fin K.numTet × Fin 4, ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧
    (∀ x : stdSimplex ℝ (Fin 3), (∀ j, x ≠ stdSimplex.vertex j) →
      moebius g (lift a.1 (stdSimplex.map a.2.succAbove x)) =
        lift (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x)) ∧
    ∀ j, moebiusAtInfinity g (point a.1 (a.2.succAbove j)) =
      point (K.partner a).1 ((K.partner a).2.succAbove j)

/-- The shape of the `t`-th tetrahedron of an idealization: the cross-ratio of the points at
infinity of the corners of its lift, in their order.

See more: neumann-extended-bloch-group p.41 ; neumann-extended-bloch-group p.7
Convention: computed on the lift of the data; any other lift differs from it by an element of `Γ` and gives the same cross-ratio. -/
def IdealizationData.shape {K : OrderedGluing} {f : K.Space → CuspCompactification Γ}
    (D : IdealizationData Γ K f) (t : Fin K.numTet) : PreBloch.Shape :=
  PreBloch.shape (D.point t) (D.distinct t)

/-- Admissible data for an oriented hyperbolic manifold `M = H³/Γ`, closed or cusped: a finite
Δ-complex structure on the cusp compactification `M̂`, given as an ordered gluing with a
homeomorphism onto `M̂` that has the added points among the images of the vertices, together with
an idealization of it, which carries the conditions on `Γ`; `M̂` is compact as the glued space
is.

See more: neumann-extended-bloch-group p.41
Convention: the complex `K` is a finite Δ-complex, written as an ordered gluing with every triangle in two tetrahedra; its tetrahedra need not be geodesic, the position of the lifts in hyperbolic space playing no part in the shapes, and `M` may be closed. -/
structure AdmissibleData (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) where
  /-- The tetrahedra and their gluing. -/
  gluing : OrderedGluing
  /-- The glued space is the cusp compactification. -/
  homeo : gluing.Space ≃ₜ CuspCompactification Γ
  /-- The vertex map and the lifts. -/
  idealization : IdealizationData Γ gluing homeo

/-- The signed symbol `ε [z]` of a lifted tetrahedron `L` of shape `z`, with `ε` the sign of the
tetrahedron in hyperbolic space. -/
def signedSymbol (L : stdSimplex ℝ (Fin 4) → UpperHalfSpace) (z : PreBloch.Shape) :
    PreBloch.Group :=
  simplexSign (fun x => (L x).coordinates) • PreBloch.Group.symbol z

/-- The class `∑ⱼ εⱼ [zⱼ]` of an idealization of a triangulation of `M̂`, `f` being a
homeomorphism of the glued space onto `M̂`, in the pre-Bloch group: `zⱼ` is the cross-ratio of
the points of the vertices of the lifted `j`-th tetrahedron, in their order, and `εⱼ` is `+1` if
the orientation by the order of its vertices agrees with that of `M`, `-1` otherwise.

See more: neumann-yang-bloch-invariants-hyperbolic p.5 ; neumann-extended-bloch-group p.10
Convention: the signs of the second page are written in; only for triangulations of `M̂`, where the orientation of the glued space is that of `M`, read on the interior of a lift in hyperbolic space, which embeds; maps that fold are left to degree-one triangulations, which carry their signs. -/
def IdealizationData.blochClass {K : OrderedGluing} {f : K.Space ≃ₜ CuspCompactification Γ}
    (D : IdealizationData Γ K f) : PreBloch.Group :=
  ∑ t, signedSymbol (D.lift t) (D.shape t)

end Hyperbolic

end
