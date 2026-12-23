/-
Decorated cobordisms with ribbon graphs coloured by a category.
-/
import Canon.CGP.DecoratedCobordism
import Canon.DGGPR.DecoratedSurface
import Canon.RibbonGraph.InManifold
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Decorated cobordisms coloured by a category

A decorated cobordism between decorated surfaces is a compact oriented 3-manifold with these two
ends, a coloured ribbon graph ending at the marked points and an integer.  Ribbons read upwards,
from the incoming to the outgoing end, stand for their colours.

## Main definitions

* `DGGPR.CobordismGraph W`: coloured ribbon graphs in a bordism, with their figures.
* `DGGPR.DecoratedCobordism S S'`: decorated cobordisms.
* `DGGPR.DecoratedCobordism.IsAdmissible`: the admissibility condition.
* `DGGPR.DecoratedCobordism.IsDiffeomorphic`: diffeomorphic decorated cobordisms.
* `DGGPR.DecoratedCobordism.HasClosedGraph`: the graph without ends of a closed cobordism.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Near the point `a` of the bottom (`top = false`) or top face of the cube the map `φ` is a
product with the collar `c` of the surface over the marked point `p`: `φ (x, y, k u) = c (u, g
(x, y))`, with `g` carrying the position and the framing of `a` to those of `p`; the colours
agree, and `p` is positive when `a` points upwards. -/
def IsProductEnd {F : ClosedOrientedManifold 2} {X : Type*}
    (c : EuclideanHalfSpace 1 × F.carrier → X) (N : Set (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → X)
    (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (p : MarkedPoint C F) : Prop :=
  a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive ∧
    ∃ (g : ℝ × ℝ → F.carrier) (k : ℝ → ℝ) (U : Set (ℝ × ℝ)) (δ : ℝ),
      IsOpen U ∧ a.1 ∈ U ∧ 0 < δ ∧ ContinuousOn k (Ioo 0 δ) ∧
      (∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1) ∧ Tendsto k (𝓝[>] 0) (𝓝 (level top)) ∧
      g a.1 = p.pt ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1 = p.vec ∧
      ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) δ,
        (q.1, q.2, k u) ∈ N ∧ φ (q.1, q.2, k u) = c (Manifold.halfLineMk u, g q)

/-- The figures of a 3-manifold with boundary: coloured points with two tangent vectors, and
coloured squares. -/
abbrev BordismFigure (C : Type u) [Category.{v} C] (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] : Type (max u v) :=
  Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ×
    Set ((unitSquare → X) × Arrow C)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under a map `j` and its differential. -/
def BordismFigure.map {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (T : BordismFigure C X) :
    BordismFigure C Y :=
  ((fun z => ⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩) '' T.1,
    (fun w => (j ∘ w.1, w.2)) '' T.2)

/-- A `C`-coloured ribbon graph in the bordism `W` whose free ends are at the marked points of
the two decorated surfaces, given by a drawing in the cube and an orientation-preserving
embedding of a neighbourhood of the drawing, the incoming end below.  Its ribbons end exactly
at the marked points, with the same colours and framings, and a marked point is positive when
the ribbon there is directed upwards.

See more: standard textbooks
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: the bichrome graphs of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel without red edges; the surface's Lagrangian subspace is not seen by the graph; upward strands stand for their colours; graphs are recorded by a drawing and an embedding, compared by `DGGPR.CobordismGraph.figure`. -/
structure CobordismGraph {S S' : DecoratedSurface C} (W : BordismB S.surface S'.surface) where
  /-- The points of the bottom face of the cube on the drawing. -/
  bottom : Boundary C
  /-- The points of the top face of the cube on the drawing. -/
  top : Boundary C
  /-- The drawing. -/
  diagram : Diagram bottom top
  /-- An open set containing the drawing in the open cube. -/
  nhd : Set (ℝ × ℝ × ℝ)
  /-- The embedding, needed only when `nhd` is not empty. -/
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

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The points of the graph: those inside the bordism and the marked points of the two ends. -/
def support (T : CobordismGraph W) : Set W.carrier :=
  (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) ∪ W.inEnd '' (MarkedPoint.pt '' S.marks) ∪
    W.outEnd '' (MarkedPoint.pt '' S'.marks)

/-- The figure of the graph inside the bordism, which forgets the drawing. -/
def figure (T : CobordismGraph W) : BordismFigure C W.carrier :=
  ⨆ h, Figure.image (𝓡∂ (2 + 1)) (T.chart h)
    ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)

end CobordismGraph

/-- A decorated cobordism `(M, T, n)`: a compact oriented 3-manifold with collared boundary
`-Σ ⊔ Σ'`, a coloured ribbon graph from `P` to `P'` and an integer weight, the signature defect.

See more: standard textbooks
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: the triples of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel without red edges; a representative of a morphism, compared with others by `DGGPR.DecoratedCobordism.IsDiffeomorphic`; the collars are part of the data. -/
structure DecoratedCobordism (S S' : DecoratedSurface C) where
  /-- The underlying bordism. -/
  toBordismB : BordismB S.surface S'.surface
  /-- The ribbon graph. -/
  graph : CobordismGraph (S := S) (S' := S') toBordismB
  /-- The weight. -/
  weight : ℤ

namespace DecoratedCobordism

variable {S S' : DecoratedSurface C}

/-- A decorated cobordism is admissible if every component disjoint from the incoming boundary
contains an edge of the graph with a projective colour.

For semisimple `C` the source takes this condition to be void, as an empty graph can be replaced by
an unknot with the colour `𝟙`.  Here the condition is asked there as well, so the 3-sphere without a
graph is not admissible.  Over a modular category there is also a theory on all decorated cobordisms
(`DefectTQFT.RT.exists_isGraphTQFT`), and on the admissible closed ones it has the values of the
renormalised invariant
(`FarTopology.ConformalBlocks.Skein.exists_closedValue_locallyEquivalent`).

See more: rggpr-3-dimensional-tqfts p.20
See more: rggpr-3-dimensional-tqfts p.28 -/
def IsAdmissible (M : DecoratedCobordism S S') : Prop :=
  ∀ x : M.toBordismB.carrier, Disjoint (connectedComponent x) (range M.toBordismB.inEnd) →
    ∃ (h : M.graph.nhd.Nonempty) (ρ : Fin M.graph.diagram.graph.ribbons) (s : ℝ),
      s ∈ Ioo (0 : ℝ) 1 ∧ M.graph.chart h (M.graph.diagram.strand ρ s) ∈ connectedComponent x ∧
        Projective (M.graph.diagram.colouring.ribbon ρ)

/-- Two decorated cobordisms are diffeomorphic if an isomorphism of cobordisms carries one graph
onto the other and the weights are equal.

See more: rggpr-3-dimensional-tqfts p.27
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: an isomorphism of cobordisms respects the collars near the boundary, as in `BordismB.Equiv`; graphs are compared as figures, coupons up to parametrisation; graphs are the ribbon graphs of `DGGPR.CobordismGraph`, without red edges. -/
def IsDiffeomorphic (M M' : DecoratedCobordism S S') : Prop :=
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
    CGP.IsBordismEquiv M.toBordismB M'.toBordismB ψ ∧ M.graph.figure.map ψ = M'.graph.figure ∧
      M.weight = M'.weight

/-- The ribbon graph `T` without ends in the manifold of a decorated cobordism is its graph, as a
set of coloured framed ribbons and coupons.  For a cobordism of the empty surface to itself this
is the pair `(M, T)` of a closed decorated manifold.

See more: rggpr-3-dimensional-tqfts p.36
See more: rggpr-3-dimensional-tqfts p.28
Convention: for surfaces with marked points there is no such `T`. -/
def HasClosedGraph (M : DecoratedCobordism S S')
    (T : InManifold C M.toBordismB.orientation) : Prop :=
  T.figure = M.graph.figure

end DecoratedCobordism

end DGGPR

end
