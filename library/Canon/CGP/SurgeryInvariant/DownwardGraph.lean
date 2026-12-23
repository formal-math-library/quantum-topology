/-
Ribbon graphs coloured as in Turaev's functor: a band stands for its colour where it is directed
downwards.
-/
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Blank
import Canon.RibbonGraph.Deformation
import Canon.RibbonGraph.InManifold

/-!
# Ribbon graphs whose downward bands stand for their colours

In `RibbonGraphB.Colouring` a band that is directed upwards at a coupon stands there for its colour,
and a band that is directed downwards for the dual.  In the convention of Turaev it is the other way
round.  This file has the ribbon graphs of that convention, with coupons: closed ones in the cube,
and those in an oriented 3-manifold.

## Main definitions

* `RefinedNotions.DownwardColouring C Γ`: colourings of a ribbon graph, downward bands for the colours.
* `RefinedNotions.DownwardDiagram C`: closed ribbon graphs in the cube with such a colouring.
* `RefinedNotions.DownwardDiagram.figure`: the figure of such a graph.
* `RefinedNotions.DownwardDiagram.IsDeformableTo`: its deformations.
* `RefinedNotions.DownwardGraph C o`: such ribbon graphs in the oriented manifold `(M, o)`.
* `RefinedNotions.DownwardGraph.shape`: the ribbon graph without its colours.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- What a band contributes to a coupon by its base `b`: its colour where it is directed downwards,
and the dual of its colour where it is directed upwards. -/
def downwardColour (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) : C :=
  if Γ.upward b below then (col b.1)ᘁ else col b.1

variable (C) in
/-- A colouring of a ribbon graph in which downward bands stand for their colours: each band has an
object, and each coupon a morphism from the tensor product of what the bands at its bottom base
contribute to that of the bands at its top base, both from left to right.

So a coupon with downward bands is coloured by a morphism `V₁ ⊗ ⋯ ⊗ Vₙ ⟶ W₁ ⊗ ⋯ ⊗ Wₘ`; when the
bands at its bottom base are redirected upwards, its colour starts at `V₁ᘁ ⊗ ⋯ ⊗ Vₙᘁ`.

See more: costantino-geer-patureau-surgery-non-semisimple p.22
Convention: combinatorial ribbon graphs, tensor products and duals are those of `RibbonGraphB.Colouring`; only the directions differ from it. -/
structure DownwardColouring (Γ : RibbonGraphB) where
  /-- The colour of a band. -/
  ribbon (r : Fin Γ.ribbons) : C
  /-- The colour of a coupon. -/
  coupon (k : Fin Γ.coupons) : tensorList ((Γ.legs k false).map (downwardColour Γ ribbon true)) ⟶
    tensorList ((Γ.legs k true).map (downwardColour Γ ribbon false))

variable (C) in
/-- A closed ribbon graph in the cube whose downward bands stand for their colours.  Its shape is a
ribbon graph without colours: there is only one blank object and one blank morphism. -/
structure DownwardDiagram where
  /-- The ribbon graph without colours. -/
  shape : Diagram (Boundary.empty : Boundary Blank) Boundary.empty
  /-- Its colours. -/
  colouring : DownwardColouring C shape.graph

namespace DownwardDiagram

/-- The figure of a ribbon graph: its bands as coloured points with tangent vectors in their
directions and framing vectors, and its coupons as coloured squares. -/
def figure (Λ : DownwardDiagram C) : Figure C :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (Λ.shape.strand r s, (a * outward (Λ.shape.graph.dir r)) • deriv (Λ.shape.strand r) s,
        b • Λ.shape.framing r s + c • deriv (Λ.shape.strand r) s, Λ.colouring.ribbon r)},
    range fun k => (unitSquare.domRestrict (Λ.shape.plaque k), Arrow.mk (Λ.colouring.coupon k)))

/-- The figure of the graph without its colours. -/
theorem figure_shape (Λ : DownwardDiagram C) : Λ.shape.figure =
    ((fun z => (z.1, z.2.1, z.2.2.1, default)) '' Λ.figure.1,
      (fun w => (w.1, Arrow.mk (𝟙 default))) '' Λ.figure.2) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩

/-- The graph `Λ` can be deformed into the graph `Λ'`: there is a chain of graphs from one to the
other in which neighbours have one figure, or are the ends of a smooth family with one colouring. -/
def IsDeformableTo : DownwardDiagram C → DownwardDiagram C → Prop :=
  Relation.EqvGen fun Λ Λ' => Λ.figure = Λ'.figure ∨ Λ.shape.IsDeformationStep Λ'.shape ∧
    (⟨_, Λ.colouring⟩ : Σ Γ, DownwardColouring C Γ) = ⟨_, Λ'.colouring⟩

end DownwardDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The image in a manifold of the figure of a graph without its colours. -/
theorem DownwardDiagram.image_figure_shape (ψ : ℝ × ℝ × ℝ → M) (Λ : DownwardDiagram C) :
    Figure.image I ψ Λ.shape.figure =
      ((fun z => ⟨z.1, z.2.1, z.2.2.1, default⟩) '' (Figure.image I ψ Λ.figure).1,
        (fun w => (w.1, Arrow.mk (𝟙 default))) '' (Figure.image I ψ Λ.figure).2) := by
  rw [figure_shape]
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · simp only [Figure.image, image_image]
  · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hw, hs⟩
    exact ⟨(w.1, w₀.2), ⟨w₀, hw₀, rfl, hs⟩, Prod.ext rfl hw.symm⟩
  · rintro ⟨_, ⟨w₀, hw₀, hw, hs⟩, rfl⟩
    exact ⟨_, ⟨w₀, hw₀, rfl⟩, rfl, hs⟩

variable [IsManifold I ∞ M]

variable (C) in
/-- A `C`-coloured ribbon graph without ends in the oriented manifold `(M, o)` whose downward bands
stand for their colours.  As in `RibbonGraphB.InManifold` it is the figure that a drawing makes, or
empty.

See more: bcgp-non-semisimple-tqft p.7
Convention: the directions of Turaev's functor; otherwise as `RibbonGraphB.InManifold`. -/
structure DownwardGraph (o : Manifold.Orientation I M) where
  /-- The set of points of the graph. -/
  carrier : Set M
  /-- The bands: coloured points with a tangent vector in the direction of the band and a framing
  vector. -/
  strands : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)
  /-- The coupons: coloured squares, each with all its parametrisations. -/
  coupons : Set ((unitSquare → M) × Arrow C)
  /-- The graph is empty, or it is the image of a closed ribbon graph in the cube. -/
  exists_drawing : (carrier = ∅ ∧ strands = ∅ ∧ coupons = ∅) ∨
    ∃ (P : InManifold.Drawing Blank o) (K : DownwardColouring C P.diagram.graph),
      P.chart '' P.diagram.support = carrier ∧
        Figure.image I P.chart (DownwardDiagram.mk P.diagram K).figure = (strands, coupons)

namespace DownwardGraph

variable {o : Manifold.Orientation I M}

/-- A ribbon graph in a manifold without its colours. -/
def shape (T : DownwardGraph C o) : InManifold Blank o where
  carrier := T.carrier
  strands := (fun z => ⟨z.1, z.2.1, z.2.2.1, default⟩) '' T.strands
  coupons := (fun w => (w.1, Arrow.mk (𝟙 default))) '' T.coupons
  exists_drawing := by
    obtain ⟨h1, h2, h3⟩ | ⟨P, K, h1, h2⟩ := T.exists_drawing
    · exact Or.inl ⟨h1, by rw [h2, image_empty], by rw [h3, image_empty]⟩
    · exact Or.inr ⟨P, h1, ((DownwardDiagram.mk P.diagram K).image_figure_shape P.chart).trans
        (by rw [h2])⟩

end DownwardGraph

end RefinedNotions
