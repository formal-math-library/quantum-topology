/-
Decorated cobordisms of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.DecoratedSurface
import Canon.QuantumGroup.UnrolledTensor
import Canon.RibbonGraph.Meridian
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Decorated cobordisms

A decorated cobordism between two decorated surfaces is an oriented 3-manifold with the two
surfaces as its ends, which contains a ribbon graph coloured by weight modules of the unrolled
quantum group, ending at the marked points of the surfaces, and carries a cohomology class of
the complement of the graph relative to the base points, and an integer.

The 3-manifold is a collared bordism (`BordismB`): the collars of its two ends are the
parametrisation of its boundary by the two surfaces.  The ribbon graph is presented as in
`RibbonGraphB.InManifold`, by a drawing in the cube and an orientation-preserving embedding of a
neighbourhood of the drawing; the incoming surface is at the bottom face of the cube and the
outgoing surface at the top face, and near a free end of a ribbon the embedding is a product
with the collar.

The source directs ribbons by the convention of Turaev, in which a ribbon directed downwards and
coloured by `V` stands for `V`; in the diagrams of the library a ribbon directed upwards does.
The source reads the row of marked points of a surface in a direction which, followed by their
framing vectors, is a positive basis of the surface; in the diagrams of the library the framing
vector, on the front side of the band, comes first.  So every ribbon of the source is drawn
here with the opposite direction and the opposite framing vector: a marked point is positive
exactly when the drawn ribbon is directed upwards there, the framing vector of the drawn ribbon
is minus the tangent vector of the marked point.  The source orients the meridian of an edge by
the right-hand rule around the edge.  A loop which turns by the right-hand rule around the drawn
ribbon is therefore that meridian run backwards, and the value of a class on it is minus the
value on the meridian of the source.

## Main definitions

* `CGP.IsProductEnd`: near a point of a face of the cube, an embedding is a product with a
  collar over a marked point.
* `CGP.CobordismGraph W`: a ribbon graph in the bordism `W` between two decorated surfaces,
  ending at their marked points; `CGP.CobordismGraph.support`, the set of its points, and
  `CGP.CobordismGraph.basePoints`, the base points of the two ends in its complement.
* `CGP.DecoratedCobordism S S'`: decorated cobordisms from `S` to `S'`.
* `CGP.ManifoldFigure`, `CGP.CobordismGraph.figure`: the figure of a ribbon graph in a bordism,
  which forgets how the graph is drawn.
* `CGP.DecoratedCobordism.IsDiffeomorphic`: diffeomorphic decorated cobordisms.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- Near the point `a` of the bottom face (`top = false`) or of the top face (`top = true`) of
the cube, the map `φ`, defined on the set `N` of space, is a product with the collar `c` of the
surface `F`, over the marked point `p` of `F`.

The colour of `a` is the colour of `p`, and the direction of `a` is `+`, upwards, exactly when
`p` is positive.  There are a map `g` from a neighbourhood `U` of the position of `a` in the
square to `F` and a height function `k` with `φ (x, y, k u) = c (u, g (x, y))` for `(x, y)` in
`U` and small `u > 0`, where `k u` is a height of the open cube which tends to the height of the
face when `u` tends to `0`; the map `g` sends the position of `a` to the position of `p`, and
its differential sends the framing vector of `a` to minus the tangent vector of `p`.

So the image under `φ` of the vertical segment that ends at `a` is the segment of the collar
over `p`, with the opposite of the framing of `p` pushed along the collar, and it ends at the
point of `p` on the boundary. -/
def IsProductEnd {F : ClosedOrientedManifold 2} {X : Type*}
    (c : EuclideanHalfSpace 1 × F.carrier → X) (N : Set (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → X)
    (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool) (p : MarkedPoint r F) : Prop :=
  a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive ∧
    ∃ (g : ℝ × ℝ → F.carrier) (k : ℝ → ℝ) (U : Set (ℝ × ℝ)) (δ : ℝ),
      IsOpen U ∧ a.1 ∈ U ∧ 0 < δ ∧ ContinuousOn k (Ioo 0 δ) ∧
      (∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1) ∧ Tendsto k (𝓝[>] 0) (𝓝 (level top)) ∧
      g a.1 = p.pt ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1 = -p.vec ∧
      ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) δ,
        (q.1, q.2, k u) ∈ N ∧ φ (q.1, q.2, k u) = c (Manifold.halfLineMk u, g q)

/-- A figure in a 3-manifold `X`: a set of coloured points of `X` with a tangent vector and a
framing vector at each of them, and a set of coloured squares in `X`.  It records a ribbon graph
in `X` without the numbering and the parametrisation of its ribbons; the squares, its coupons,
keep their parametrisations, which tell their bases apart. -/
abbrev ManifoldFigure (r : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] : Type 1 :=
  Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ×
    Set ((unitSquare → X) × Arrow (WeightModuleB r))

/-- The image of a figure of `X` under a map `j : X → Y`: points are moved by `j`, tangent and
framing vectors by the differential of `j`, squares by composition with `j`, and colours are
kept. -/
def ManifoldFigure.map {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (T : ManifoldFigure r X) :
    ManifoldFigure r Y :=
  ((fun z => ⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩) '' T.1,
    (fun w => (j ∘ w.1, w.2)) '' T.2)

/-- The image of a figure of space under a map `φ` of space into the 3-manifold `X`, which is
meant to be an embedding of a neighbourhood of the figure: points are moved by `φ`, tangent and
framing vectors by the differential of `φ`, squares by composition with `φ`, and colours are
kept. -/
def ManifoldFigure.ofChart {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (φ : ℝ × ℝ × ℝ → X)
    (F : Figure (WeightModuleB r)) : ManifoldFigure r X :=
  ((fun z => ⟨φ z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.2.1, z.2.2.2⟩) '' F.1,
    (fun w => (φ ∘ w.1, w.2)) '' F.2)

/-- The part of a figure of the 3-manifold `X` in the set `K`: its points which lie in `K`, with
their vectors and colours, and its squares which meet `K`. -/
def ManifoldFigure.part {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : ManifoldFigure r X) (K : Set X) :
    ManifoldFigure r X :=
  ({z ∈ T.1 | z.1 ∈ K}, {w ∈ T.2 | (range w.1 ∩ K).Nonempty})

/-- The figures `T` and `T'` of the 3-manifold `X` are the same figure up to the
parametrisations of their coupons: they have the same coloured points with the same vectors,
and every square of each of them is, with its colour, the same coupon as a square of the other
one (`RibbonGraphB.IsSameCoupon`). -/
def ManifoldFigure.IsSame {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T T' : ManifoldFigure r X) : Prop :=
  T.1 = T'.1 ∧ (∀ w ∈ T.2, ∃ w' ∈ T'.2, w'.2 = w.2 ∧ IsSameCoupon w.1 w'.1) ∧
    ∀ w' ∈ T'.2, ∃ w ∈ T.2, w'.2 = w.2 ∧ IsSameCoupon w.1 w'.1

/-- The diffeomorphism `ψ` identifies the collared bordism `W` with the collared bordism `W'`:
it preserves orientation and carries the collars of the two ends of `W` to those of `W'` near
the boundary.  Two bordisms are equivalent (`BordismB.Equiv`) when there is such a `ψ`. -/
def IsBordismEquiv {m : ℕ} {M N : ClosedOrientedManifold m} (W W' : BordismB M N)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier) : Prop :=
  W.orientation.Preserves W'.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar p

/-- A ribbon graph, coloured by weight modules of the unrolled quantum group at level `r`, in
the bordism `W` from the surface of the decorated surface `S` to that of `S'`, whose free ends
are at the marked points of `S` and `S'`.

It is given by a drawing and an embedding, as a ribbon graph in a closed manifold
(`RibbonGraphB.InManifold`).  The drawing `diagram` is a ribbon diagram in the cube, whose
ribbons may end on the bottom face, at the points of `bottom`, and on the top face, at the
points of `top`.  The map `chart` is defined on the open set `nhd` of space, which contains the
part of the drawing in the open cube; on `nhd` it is smooth and injective and its differential
is invertible and carries the standard orientation of space to the orientation of `W`.  When
`nhd` is empty there is no map to give and the graph is empty; this is the only graph of an
empty bordism.

The bottom face is at the incoming end and the top face at the outgoing end: near every point
of `bottom` the embedding is a product with the collar of the incoming end over a marked point
of `S`, as in `CGP.IsProductEnd`, every marked point of `S` occurs, and likewise for `top`, the
collar of the outgoing end and `S'`.  So the ribbons end exactly at the marked points, each
ribbon that ends at a marked point has its colour and, near the point, the opposite of its
framing vector, and a marked point is positive exactly when the drawn ribbon is directed upwards
there, from the incoming side to the outgoing side.  In the drawings of the source, which follow
Turaev, the same ribbon carries the opposite arrow: there a ribbon directed downwards stands for
its colour.

The source describes the incoming end, as a part of the boundary, by the opposite surface `-S`,
whose marked points have the opposite signs and the opposite vectors.  Here the framing of a ribbon
is compared with the vector of its marked point in the same way at every end, and the `-S` that
fits this keeps the vectors (`Published2.DecoratedSurface.opposite`).  The rule that fits the `-S`
of the source multiplies the vector of a marked point by its sign.  The cobordisms from `S` to `S'`
for that rule are those here between the surfaces with the vectors of their negative points
reversed (`CGP.ends_signed_iff`), and reversing these vectors gives a decorated surface
diffeomorphic to the old one (`CGP.exists_diffeomorph_signed`).

Every ribbon graph is drawn in this way.  A decorated cobordism whose graph consists of framed arcs,
framed circles and squares in `W` itself, without a drawing, is diffeomorphic to the one given by
such a drawing (`CGP.drawn_graphs_are_all_graphs`).

See more: bcgp-non-semisimple-tqft p.10
Convention: incoming end below; a ribbon is the source's edge reversed (Turaev reads a colour on a downward band, `RibbonGraphB.Diagram` on an upward ribbon); as ∂M = -Σ₋ ⊔ Σ₊, the source's rule (+ when the edge leaves the vertex) makes a point of either end positive iff its ribbon points up; framing reversed; `-S` keeps the vectors of its marked points, where the source reverses them. -/
structure CobordismGraph {S S' : DecoratedSurface r} (W : BordismB S.surface S'.surface) where
  /-- The points where the drawing meets the bottom face of the cube. -/
  bottom : Boundary (WeightModuleB r)
  /-- The points where the drawing meets the top face of the cube. -/
  top : Boundary (WeightModuleB r)
  /-- The graph, drawn in the cube. -/
  diagram : Diagram bottom top
  /-- An open set of space that contains the part of the drawing in the open cube. -/
  nhd : Set (ℝ × ℝ × ℝ)
  /-- The embedding into the bordism, which matters on `nhd` only.  It is given when `nhd` is
  not empty, so that an empty bordism has its empty graph. -/
  chart : nhd.Nonempty → ℝ × ℝ × ℝ → W.carrier
  isOpen_nhd : IsOpen nhd
  support_subset_nhd : diagram.support ∩ openCube ⊆ nhd
  contMDiffOn_chart : ∀ h, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (chart h) nhd
  injOn_chart : ∀ h, InjOn (chart h) nhd
  preservesAt_chart : ∀ h, ∀ p ∈ nhd,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation (chart h) p
  bottom_end : ∀ a ∈ bottom.pts, ∃ p ∈ S.marks, ∃ h,
    IsProductEnd W.inCollar nhd (chart h) false a p
  marks_bottom : ∀ p ∈ S.marks, ∃ a ∈ bottom.pts, ∃ h,
    IsProductEnd W.inCollar nhd (chart h) false a p
  top_end : ∀ a ∈ top.pts, ∃ p ∈ S'.marks, ∃ h,
    IsProductEnd W.outCollar nhd (chart h) true a p
  marks_top : ∀ p ∈ S'.marks, ∃ a ∈ top.pts, ∃ h,
    IsProductEnd W.outCollar nhd (chart h) true a p

namespace CobordismGraph

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- The set of points of a ribbon graph in a bordism between decorated surfaces: the points of
its ribbons and coupons inside the bordism, and the marked points of the two ends, where its
ribbons end. -/
def support (T : CobordismGraph W) : Set W.carrier :=
  (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) ∪ W.inEnd '' (MarkedPoint.pt '' S.marks) ∪
    W.outEnd '' (MarkedPoint.pt '' S'.marks)

/-- The base points of the two ends of a bordism between decorated surfaces, as a set of points
of the complement of a ribbon graph. -/
def basePoints (T : CobordismGraph W) : Set ↥(T.support)ᶜ :=
  Subtype.val ⁻¹' (W.inEnd '' range S.base ∪ W.outEnd '' range S'.base)

/-- The figure of a ribbon graph in a bordism: the image under the embedding of the part of the
figure of its drawing in the open cube; it is empty when the graph is.  It consists of the
points of the ribbons inside the bordism, each with its colour, a tangent vector in the
direction of the ribbon and a framing vector, and of the coupons as coloured squares; it does
not depend on the numbering and the parametrisation of the ribbons, nor on the drawing. -/
def figure (T : CobordismGraph W) : ManifoldFigure r W.carrier :=
  ⨆ h, ManifoldFigure.ofChart (T.chart h)
    ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)

end CobordismGraph

/-- A **decorated cobordism** at level `r` from the decorated surface `S` to the decorated
surface `S'`:

* a compact oriented 3-manifold with boundary, whose boundary is parametrised by the surface of
  `S` with the opposite orientation, the incoming end, and the surface of `S'`, the outgoing
  end: a collared bordism `toBordismB`;
* a ribbon graph `graph` in it, coloured by weight modules of the unrolled quantum group at
  level `r`, whose ribbons end exactly at the marked points of `S` and `S'`, with the colours
  and framings of the marked points;
* a class `cohomologyClass` in the first cohomology, with coefficients in `ℂ / 2ℤ`, of the
  complement of the graph relative to the base points of the two ends, whose restrictions to
  the two ends are the classes of `S` and `S'`;
* an integer `weight`, the signature defect;

such that every ribbon has a colour homogeneous of the degree that the class gives to the
meridian of its edge in the source, and every connected component of the manifold that does not
meet the incoming end is admissible: the class takes a value outside `ℤ / 2ℤ` on a closed curve
in the component, or a ribbon in the component has a projective colour.

The field `compatible` says the first condition with the drawn ribbon, which runs against the
edge of the source.  Its loop `γ` turns around the drawn ribbon by the right-hand rule, so it is
the meridian of the source run backwards, and the degree of the colour is minus the value of the
class on `γ`.

See more: bcgp-non-semisimple-tqft p.10
See more: bcgp-non-semisimple-tqft p.11
Convention: collars of a `BordismB` parametrise the boundary; drawn ribbons are the source's edges reversed (`CGP.CobordismGraph`), so the loop of `compatible`, right-handed about the drawn ribbon, is the source's meridian run backwards and the degree is minus the class on it; one flat meridian disc is asked per ribbon. -/
structure DecoratedCobordism (S S' : DecoratedSurface r) where
  /-- The underlying collared bordism. -/
  toBordismB : BordismB S.surface S'.surface
  /-- The ribbon graph. -/
  graph : CobordismGraph (S := S) (S' := S') toBordismB
  /-- The cohomology class of the complement of the graph relative to the base points. -/
  cohomologyClass : relativeCohomology ℤ ↥(graph.support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) graph.basePoints 1
  /-- The restriction of the class to the incoming end is the class of `S`. -/
  restrict_in : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    toBordismB.inEnd S.cohomologyClass cohomologyClass
  /-- The restriction of the class to the outgoing end is the class of `S'`. -/
  restrict_out : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    toBordismB.outEnd S'.cohomologyClass cohomologyClass
  /-- The colour of a ribbon is homogeneous of minus the value of the class on the loop `γ`, the
  boundary of a disc which turns around the drawn ribbon by the right-hand rule; `γ` is the
  meridian of the source's edge run backwards. -/
  compatible : ∀ ρ : Fin graph.diagram.graph.ribbons,
    ∃ (h : graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(graph.support)ᶜ) (γ : Path y y),
      graph.diagram.IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ graph.nhd) ∧
      (∀ t : unitInterval, (γ t : toBordismB.carrier) =
        graph.chart h (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ cohomologyClass)
        (graph.diagram.colouring.ribbon ρ)
  /-- The weight, or signature defect. -/
  weight : ℤ
  /-- The components that do not meet the incoming end are admissible. -/
  admissible : ∀ x : toBordismB.carrier,
    Disjoint (connectedComponent x) (range toBordismB.inEnd) →
      (∃ (y : ↥(graph.support)ᶜ) (γ : Path y y), (y : toBordismB.carrier) ∈ connectedComponent x ∧
        ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          cohomologyClass ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ (h : graph.nhd.Nonempty) (ρ : Fin graph.diagram.graph.ribbons) (s : ℝ),
        s ∈ Ioo (0 : ℝ) 1 ∧ graph.chart h (graph.diagram.strand ρ s) ∈ connectedComponent x ∧
        Projective (graph.diagram.colouring.ribbon ρ)

namespace DecoratedCobordism

variable {S S' : DecoratedSurface r}

/-- The decorated cobordisms `M` and `M'` from `S` to `S'` are **diffeomorphic**: there is an
orientation-preserving diffeomorphism `ψ` of their manifolds which carries the collars of the
ends of `M` to those of `M'` near the boundary, the graph of `M` onto the graph of `M'`, as
coloured ribbon graphs, and pulls the class of `M'` back to the class of `M`; and the two
weights are equal.

The graph goes onto the graph in this sense: the image under `ψ` of the figure of the graph of
`M` is the figure of the graph of `M'` up to the parametrisations of the coupons
(`CGP.ManifoldFigure.IsSame`), so ribbons go onto ribbons with their colours, directions and
framings, and coupons onto coupons with their colours and their bases.

See more: bcgp-non-semisimple-tqft p.11
Convention: the boundary is parametrised by collars, which the diffeomorphism respects near the boundary, as in `BordismB.Equiv`; ribbons correspond as sets of points with colours, directions and framing directions; coupons correspond as coloured squares with their two bases, whatever their parametrisations. -/
def IsDiffeomorphic (M M' : DecoratedCobordism S S') : Prop :=
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
    IsBordismEquiv M.toBordismB M'.toBordismB ψ ∧ (M.graph.figure.map ψ).IsSame M'.graph.figure ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      M.cohomologyClass M'.cohomologyClass ∧
    M.weight = M'.weight

end DecoratedCobordism

end CGP
