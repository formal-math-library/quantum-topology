import Canon.Knot.Framed
import Canon.RibbonDiagram.Figure
import Canon.RibbonGraph.Deformation
import Canon.RibbonGraph.EmptyBoundary
import Canon.RibbonGraph.Skein
import Canon.Lemmas.RibbonGraph.Surface.Diagram

/-!
# Closed ribbon graphs and framed links in space

Closed coloured ribbon graphs in space are the ribbon diagrams of the cube without ends, the open
cube standing for space.  This file names their isotopy, the graph that is formed by a graph and
the components of a framed link added as coloured loops, graphs that differ only in a cube where
they are drawn by expressions in elementary graphs, and planar diagrams with marked components
of a graph and a framed link.

## Main definitions

* `Export.IsIsotopic`: isotopy of closed ribbon graphs in space.
* `Export.IsDisjointFrom`: a framed link lies in space and misses a closed ribbon graph.
* `Export.IsWithLoops`: a graph is the union of a graph and a framed link with coloured
  components.
* `Export.IsDrawnInCube`: graphs agree outside a cube and are drawn inside it by expressions.
* `Export.IsDrawnInSpaceCube`: the same for closed graphs in space.
* `Export.Depicts`: a planar diagram with marked components depicts a framed link and a graph.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- Two closed coloured ribbon graphs in space are isotopic: finitely many steps, run in either
direction, lead from the first to the second, each either between two presentations with the
same figure or a smooth deformation through coloured ribbon graphs.  An isotopy keeps colours,
directions, framings and attachments; ribbons may slide along the bases of their coupons.

See more: bcgp-non-semisimple-tqft p.7
Convention: space is the open cube `(0,1)³`; an isotopy is a smooth deformation within the class of ribbon graphs, as in Turaev I.2, so it need not extend to maps of space and may slide legs along coupon bases. -/
def IsIsotopic
    (G G' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅) : Prop :=
  G.IsDeformableTo G'

/-- The point of `ℝ × ℝ × ℝ` with the coordinates of a vector of Euclidean space. -/
def spaceCoords (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (v 0, v 1, v 2)

/-- The framed link `L` lies in space and is disjoint from the closed ribbon graph `G`: every
point of every component of `L` lies in the open cube and is no point of a ribbon or a coupon
of `G`.

See more: standard textbooks
Convention: space is the open cube `(0,1)³`, read by the three coordinates; ribbons and loops are recorded by their cores, so disjointness is that of cores and coupons, the bands being thin. -/
def IsDisjointFrom (G : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i t, spaceCoords (L.toFun i t) ∈ RibbonGraphB.openCube ∧
    spaceCoords (L.toFun i t) ∉ G.support

/-- The ribbon graph `Λ` is the union `G ∪ L` of the closed ribbon graph `G` and the framed link
`L`, whose `i`-th component is added to `G` as a loop coloured `c i`, the ribbon `κ i` of `Λ`.

The ribbons `κ i` are distinct annuli.  The annulus `κ i` has the colour `c i`, runs at the
parameter `s` through the point of the component of parameter `2πs` in the direction of the
parametrisation, and is framed there by the vector of the field of `L`, up to a positive factor
and a multiple of the velocity.  The other ribbons of `Λ` and its coupons form `G`.

See more: bcgp-non-semisimple-tqft p.8
Convention: a point of `ℝ³` is read in the cube by its three coordinates, so there is such a union only for a link inside the open cube that misses `G`; loops are directed as they are parametrised, and a framing vector is a normal to the band, as for ribbons. -/
def IsWithLoops (G : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → C)
    (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (κ : Fin n → Fin Λ.graph.ribbons) : Prop :=
  Function.Injective κ ∧
    (∀ i, Λ.graph.annular (κ i) = true ∧ Λ.graph.dir (κ i) = true ∧
      Λ.colouring.ribbon (κ i) = c i ∧
      ∀ s : ℝ, Λ.strand (κ i) s = spaceCoords (L.toFun i (2 * Real.pi * s)) ∧
        ∃ a > (0 : ℝ), ∃ b : ℝ, Λ.framing (κ i) s =
          a • spaceCoords (L.framing i (2 * Real.pi * s)) +
            b • spaceCoords (deriv (L.toFun i) (2 * Real.pi * s))) ∧
    ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) = G.figure

section Cube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [RibbonGraphB.IsOrientedAtlas M] {U : TopologicalSpace.Opens M}
  {X Y : RibbonGraphB.SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The ribbon diagrams `T i` over the oriented surface `U`, all from the boundary `X` to the
boundary `Y`, coincide outside the cube `ε` and the part of `T i` inside it is drawn, up to a
deformation fixing the ends on the faces, by the expression `D i` in elementary graphs from the
row `A` on the bottom of the cube to the row `B` on its top.

The map `ε` is an orientation-preserving smooth embedding of the closed cube `[0, 1]³` into
`U × [0, 1]`.  So the diagrams cross the boundary of the image cube only through bottom and top,
in the same points, with the colours and directions of the two rows, by ribbons that are vertical
for the cube near these faces.  Closed graphs in space are the case of the open square,
`Export.IsDrawnInSpaceCube`.

See more: cooke-excision-skein-categories p.6
Convention: the cube may lie anywhere over the surface and be curved, a cube of the square times the interval; rows run along its second coordinate and are framed by the first, as drawn by `RibbonDiagramB.figure`; the surface has no boundary: an open subset of one with an oriented atlas. -/
def IsDrawnInCube (ε : ℝ × ℝ × ℝ → M × ℝ) {A B : FreeMonoidalCategory (C × Bool)}
    (D : Fin n → RibbonDiagramB C A B) (T : Fin n → RibbonGraphB.SurfaceDiagram U X Y) : Prop :=
  RibbonGraphB.IsSurfaceCube U ε ∧
    (∀ i, ∃ E E' : RibbonGraphB.Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B),
      E.IsDeformableTo E' ∧ E'.figure = (D i).figure ∧
        (T i).figure.inside (ε '' Icc 0 1) = E.figure.push ε) ∧
    ∀ i j, (T i).figure.outside (ε '' Icc 0 1) = (T j).figure.outside (ε '' Icc 0 1)

end Cube

/-- The closed ribbon graphs `G i` in space coincide outside the cube `ε` and each of them is drawn
inside it, up to a deformation fixing its ends on the faces, by the expression `D i` in elementary
graphs.  This is `Export.IsDrawnInCube` on the open square, a point `(x, y, z)` of space being read
as the point `(x, y)` at the height `z`; it is the hypothesis of a local relation between closed
ribbon graphs.

See more: standard textbooks
Convention: space is the open cube `(0,1)³` and the cube in it may be curved; the embedding `ε` takes its values in the plane times the line, as for `Export.IsDrawnInCube`, whose conventions on rows and framings hold. -/
def IsDrawnInSpaceCube (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) {A B : FreeMonoidalCategory (C × Bool)}
    (D : Fin n → RibbonDiagramB C A B)
    (G : Fin n → RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅) : Prop :=
  IsDrawnInCube ε D fun i => (G i).toSurface

/-- One step of an isotopy of closed ribbon graphs with marked ribbons: either the two graphs
have the same figure and corresponding marked ribbons run through the same points, or the second
is reached from the first by a smooth deformation and the marks keep their numbers. -/
def IsMarkedStep
    (P P' : Σ Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅,
      Fin n → Fin Λ.graph.ribbons) : Prop :=
  (P.1.figure = P'.1.figure ∧
      ∀ i, P.1.strand (P.2 i) '' Icc 0 1 = P'.1.strand (P'.2 i) '' Icc 0 1) ∨
    (P.1.IsDeformationStep P'.1 ∧ ∀ i, (P.2 i : ℕ) = P'.2 i)

/-- The planar diagram `E`, an expression in elementary graphs without ends, drawn in the cube as
the ribbon graph `D` and with its annuli `κ i` marked as surgery components, depicts the pair
`(L, G)`: the marked graph is isotopic, by an isotopy that carries marks to marks, to a union of
`G` and `L` whose `i`-th loop is marked `i` and coloured `c i`.  So, up to an isotopy of the pair
in which link and graph stay disjoint, the marked components represent `L` with its framing and
the other part of the diagram represents `G`.

See more: standard textbooks
Convention: a planar diagram is an expression in elementary graphs drawn by `RibbonDiagramB.figure`; the marked components carry the colours `c i` beside their marks, and their numbering is the bijection with the components of `L`. -/
def Depicts (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (D : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (κ : Fin n → Fin D.graph.ribbons)
    (G : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → C) : Prop :=
  D.figure = E.figure ∧ Function.Injective κ ∧ (∀ i, D.graph.annular (κ i) = true) ∧
    ∃ (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
      (m : Fin n → Fin Λ.graph.ribbons), IsWithLoops G L c Λ m ∧
        Relation.EqvGen IsMarkedStep ⟨Λ, m⟩ ⟨D, κ⟩

end Export

end
