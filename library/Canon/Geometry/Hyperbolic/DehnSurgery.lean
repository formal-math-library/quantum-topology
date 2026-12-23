import Canon.Geometry.GX.Holonomy
import Canon.Geometry.Hyperbolic.Gluing
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.FurtherNotions.PlaneSimilarity
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

noncomputable section

open scoped MatrixGroups OnePoint Real Pointwise
open Complex

namespace UpperHalfSpace.IdealTetrahedron

/-- Ideal tetrahedra `T k` glued by the pattern `g`, vertices deleted: a point of face `a` of `T k`
(weight `0` at vertex `a`) is glued to its image under the Möbius isometry `h` sending each vertex
`c ≠ a` to the vertex `g.vertexMap (k, a) c` of the partner (unique on `H³`).
See more: thurston-gt3m-notes, §4.2, pdf p. 59.
Catalogue: qt-con-ideal-triangulation-of-the-figure-eight-knot-complement. -/
def GlueRel {τ : Type} (T : τ → IdealTetrahedron) (g : TetrahedralGluing τ)
    (p q : Σ k, (T k).toSet) : Prop :=
  ∃ a : Fin 4, (∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ c a = 0 ∧
      hermitianMatrix p.2.1 = ∑ i, c i • idealPointMatrix ((T p.1).vertex i)) ∧
    (g.partner (p.1, a)).1 = q.1 ∧ ∃ h : SL(2, ℂ), (∀ c, c ≠ a →
      Matrix.SpecialLinearGroup.toGL h • (T p.1).vertex c =
        (T q.1).vertex (g.vertexMap (p.1, a) c)) ∧ q.2.1 = h • p.2.1

end UpperHalfSpace.IdealTetrahedron

namespace FigureEightKnot

/-- The shape `e^{πi/3} = 1/2 + (√3/2) i` of the regular ideal tetrahedron (dihedral angles `60°`).
See more: thurston-gt3m-notes, §3.1, unnumbered.
Catalogue: qt-con-thurston-s-ideal-triangulation-construction-of-the-figure-ei. -/
def regularShape : ℂ := ⟨1 / 2, √3 / 2⟩

/-- Vertex `l` of the link of the ideal vertex `i` of `Δ(z)` (`k = 0`), `Δ(w)` (`k = 1`), charted in
the labels that put the vertices `0, 1, 2, 3` of `Δ(z)` at `∞, 0, 1, z` and those of `Δ(w)` at
`∞, 1, w, 0`: the link of `∞` (vertices `1, 2, 3`) is `0, 1, z` in `Δ(z)` and
`1, w, 0` in `Δ(w)`, that of `i` its image under `l ↦ l xor i`.
See more: thurston-gt3m-notes, p. 4.11, unnumbered.
Catalogue: qt-con-cusp-cross-section-triangulation. -/
def cuspVertex (z w : ℂ) (k : Fin 2) (i l : Fin 4) : ℂ :=
  ![![0, 0, 1, z], ![0, 1, w, 0]] k
    (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i l)

/-- The Euclidean (similarity) triangulation of the cusp torus `CuspTorus`: the corner triangle
`(k, i, μ)` is charted to `∑ₗ μ l · cuspVertex z w k i l`.
See more: thurston-gt3m-notes, p. 4.11, unnumbered.
Catalogue: qt-con-cusp-cross-section-triangulation. -/
def cuspChart (z w : ℂ) (c : CornerTriangle) : ℂ :=
  ∑ l, (c.1.2.2 l : ℂ) * cuspVertex z w c.1.1 c.1.2.1 l

end FigureEightKnot

namespace FurtherNotions

open planeSimilarities (stretch)

/-- A hyperbolic 3-manifold `M` obtained by gluing finitely many convex polyhedra of hyperbolic
space along their faces. A polyhedron is an intersection of finitely many half-spaces, so it may be
unbounded and have vertices at infinity. The manifold is a quotient space of the disjoint union of
the polyhedra; only boundary points are glued, by isometries, and the hyperbolic structure of `M`
agrees with that of the polyhedra.

See more: thurston-gt3m-notes p.52 ; purcell-hyperbolic-knot-theory p.60
Convention: dimension three; the gluing is given as the map from the polyhedra to `M`, two points being glued when they have the same image; finitely many isometries do the gluing, and a face need not be glued as a whole but may be glued in finitely many pieces; volumes may be infinite. -/
structure GluedManifold (M : Type*) [TopologicalSpace M] extends
    Hyperbolic.HyperbolicStructure M where
  /-- The number of the polyhedra. -/
  card : ℕ
  /-- The polyhedra, subsets of hyperbolic 3-space. -/
  polyhedron : Fin card → Set Hyperbolic.UpperHalfSpace
  /-- The gluing, by which each point of a polyhedron becomes a point of `M`. -/
  glue : (Σ i, polyhedron i) → M
  /-- `M` is a quotient space of the disjoint union of the polyhedra. -/
  isQuotientMap_glue : Topology.IsQuotientMap glue
  /-- An interior point of a polyhedron is not glued to any other point. -/
  eq_of_glue_eq : ∀ x y, glue x = glue y → x.2.1 ∈ interior (polyhedron x.1) → x = y
  /-- Finitely many isometries do the gluing: if two points are glued, one of them takes the first
  point to the second. -/
  exists_isometries : ∃ S : Set (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
    S.Finite ∧ ∀ x y, glue x = glue y → ∃ g ∈ S, g x.2 = y.2
  /-- In each chart of `M` the gluing is an isometry near each point of a polyhedron. -/
  glue_eventuallyEq : ∀ x, ∀ φ ∈ atlas, glue x ∈ φ.source →
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ᶠ y in nhds x,
      φ (glue y) = g y.2
  /-- Each polyhedron is the intersection of finitely many half-spaces with a common interior point
  `c`: the half-space of `a ≠ c` consists of the points that are no farther from `c` than from
  `a`. -/
  exists_halfSpaces : ∀ i, ∃ (c : Hyperbolic.UpperHalfSpace) (A : Set Hyperbolic.UpperHalfSpace),
    A.Finite ∧ polyhedron i = {p | ∀ a ∈ A, dist p c ≤ dist p a}

/-- An ideal vertex `v` of a hyperbolic 3-manifold `M` glued from polyhedra, with its link and a
deleted neighbourhood, in coordinates of the upper half-space in which `v` is the point `∞`.

The link `L(v)`, the set of the rays of `M` that end at `v`, is the orbit space of its universal
cover `F` by the group `Γ` of covering transformations. In the coordinates the ray `x` is the
vertical half-line above a point `dev x` of the plane `ℂ`; this is the similarity structure of the
link, with developing map `dev` and holonomy `hol`. The deleted neighbourhood `N(v)` consists of
the points `ray (x, t)`: the point of height `t` on the ray `x`, for all `t` above a bound that
depends continuously on the ray.

See more: thurston-gt3m-notes p.52 ; thurston-gt3m-notes p.65
Convention: the vertex is given by the rays that end there, with one choice of coordinates and of a neighbourhood, any one that consists of rays; the link is compact, as the polyhedra are finitely many and each has a compact polygon for its corner at `v`. -/
structure IdealVertex {M : Type*} [TopologicalSpace M] (G : GluedManifold M) (F Γ : Type*)
    [TopologicalSpace F] [SimplyConnectedSpace F] [Group Γ] [MulAction Γ F] where
  /-- The similarity structure of the link. -/
  link : GX.Structure planeSimilarities ℂ (MulAction.orbitRel.Quotient Γ F)
  /-- The developing map of the link. -/
  dev : F → ℂ
  /-- The holonomy of the link. -/
  hol : Γ →* planeSimilarities
  /-- They are a developing map and the holonomy of the similarity structure. -/
  isHolonomy : link.IsHolonomy (Quotient.mk (MulAction.orbitRel Γ F)) dev hol
  /-- The link is compact: it consists of one polygon for each corner of a polyhedron at `v`. -/
  compactSpace_link : CompactSpace (MulAction.orbitRel.Quotient Γ F)
  /-- The height above which the points of a ray belong to the neighbourhood. -/
  bound : F → ℝ
  /-- The bound is positive. -/
  bound_pos : ∀ x, 0 < bound x
  /-- The bound depends continuously on the ray. -/
  continuous_bound : Continuous bound
  /-- A covering transformation multiplies heights as it does distances. -/
  bound_smul : ∀ (γ : Γ) x, bound (γ • x) = stretch (hol γ) * bound x
  /-- The point of height `t` on the ray `x`. -/
  ray : {p : F × ℝ // bound p.1 < p.2} → M
  /-- Two points of the universal cover of the neighbourhood give the same point of `M` when a
  covering transformation takes one to the other. -/
  ray_eq_iff : ∀ p q, ray p = ray q ↔ ∃ γ : Γ, γ • p.1.1 = q.1.1 ∧
    stretch (hol γ) * p.1.2 = q.1.2
  /-- In the coordinates the ray `x` is the vertical half-line above `dev x`: each chart of `M`
  agrees with them up to an isometry. -/
  ray_eventuallyEq : ∀ p, ∀ φ ∈ G.atlas, ray p ∈ φ.source →
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ᶠ q in nhds p,
      ray q ∈ φ.source ∧ φ (ray q) = g (.mk (dev q.1.1) q.1.2 ((bound_pos _).trans q.2))
  /-- Each ray `x` ends at a vertex of a polyhedron, which the isometry `g` takes from `∞` to its
  place: above the height `k` the polyhedron consists of the points above a polygon, the convex hull
  of the finite set `V`, and these are the points of the rays of `U`. -/
  exists_corner : ∀ x : F, ∃ (i : Fin G.card)
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (U : Set F) (V : Set ℂ) (k : ℝ),
    x ∈ U ∧ IsCompact U ∧ Set.InjOn dev U ∧ V.Finite ∧ dev '' U = convexHull ℝ V ∧
    (∀ q : Hyperbolic.UpperHalfSpace, k < q.t → (g q ∈ G.polyhedron i ↔ q.z ∈ convexHull ℝ V)) ∧
    ∀ p, p.1.1 ∈ U → k < p.1.2 →
      ∃ hp : g (.mk (dev p.1.1) p.1.2 ((bound_pos _).trans p.2)) ∈ G.polyhedron i,
        ray p = G.glue ⟨i, _, hp⟩

end FurtherNotions

/-- The developing map of the deleted neighbourhood `N(v)` of an ideal vertex `v` of a hyperbolic
3-manifold glued from polyhedra, in terms of the developing map `dev` of the link `L(v)`: the point
of height `t` on the ray `x` develops to the point of height `t` above `dev x`. Here the plane `ℂ`
bounds the upper half-space, `v` is the point at infinity, and `x` and `(x, t)` are points of the
universal covers of `L(v)` and `N(v)`.

See more: thurston-gt3m-notes p.65; thurston-gt3m-notes p.65
Convention: the polyhedra are convex and finitely many; volumes may be infinite, and faces may be glued in pieces; the complex `K` and the completion of `M` are not formed, `v` being given by the rays that end there. -/
def UpperHalfSpace.coneDevelop {M : Type*} [TopologicalSpace M] {G : FurtherNotions.GluedManifold M}
    {F Γ : Type*} [TopologicalSpace F] [SimplyConnectedSpace F] [Group Γ] [MulAction Γ F]
    (v : FurtherNotions.IdealVertex G F Γ) (p : {p : F × ℝ // v.bound p.1 < p.2}) :
    Hyperbolic.UpperHalfSpace :=
  .mk (v.dev p.1.1) p.1.2 ((v.bound_pos _).trans p.2)
