/-
Surgery along a tube whose core is traded for a coupon.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# Surgery along a tube whose core is traded

The data of the surgery trade: a decorated cobordism `W` is the surgery along one tube of the
manifold of `V`; with the core of the tube as one ribbon of colour `G`, framed by the longitude,
the graph of `W` seen off the tube shows parallel strands in the column of a chart, and `V` shows
a coupon there and the same graph outside.

## Main definitions

* `DGGPR.Spanning.coreFigure`: the core of a tube as a ribbon.
* `DGGPR.Spanning.IsSurgeryTrade`: the data of the trade.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Core

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The core of the tube `τ` as a ribbon of colour `G`, directed along the core and framed towards
the longitude. -/
def coreFigure (τ : Circle × ℂ → X) (G : C) : BordismFigure C X :=
  ({z | ∃ s : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨τ (Canon.Link.tubeCover (s, 0)),
      a • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ Canon.Link.tubeCover) (s, 0)
        ((1 : ℝ), (0 : ℂ)),
      b • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ Canon.Link.tubeCover) (s, 0)
        ((0 : ℝ), (1 : ℂ)) +
        c • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ Canon.Link.tubeCover) (s, 0)
          ((1 : ℝ), (0 : ℂ)), G⟩}, ∅)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbon of a core lies on the core. -/
theorem fst_mem_of_mem_coreFigure (τ : Circle × ℂ → X) (G : C)
    {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ (coreFigure τ G).1) : z.1 ∈ Canon.coreCircle τ := by
  obtain ⟨s, a, -, b, -, c, rfl⟩ := hz
  exact ⟨_, rfl⟩

end Core

variable {S S' : DecoratedSurface C}

/-- `W` is the surgery of the manifold of `V` along the tube `τ 0`, by `ψ` off the core; `graph`,
the graph of `W` seen in `V` through `ψ`, and the core of colour `G` together show the parallel
strands of the row `R` in the column of the chart `χ` and `rest` outside, and the graph of `V`
shows the coupon `f` in the column and `rest` outside. -/
structure IsSurgeryTrade (R : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R) (G : C) (V W : DecoratedCobordism S S')
    (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
    (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
    (ψ : V.toBordismB.carrier → W.toBordismB.carrier)
    (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier)
    (U : Set (ℝ × ℝ × ℝ)) (graph rest : BordismFigure C V.toBordismB.carrier) : Prop where
  /-- The manifold of `W` is the surgery along the tube. -/
  surgery : V.toBordismB.toOther.IsSurgeryAlong W.toBordismB.toOther
    (fun i p => V.toBordismB.toOtherPoint (τ i p)) (fun i p => W.toBordismB.toOtherPoint (σ i p))
    (fun x => W.toBordismB.toOtherPoint (ψ (V.toBordismB.toOtherPoint.symm x)))
  /-- The chart is defined on an open set. -/
  isOpen : IsOpen U
  /-- The chart is defined on the column. -/
  column_subset : column ⊆ U
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U
  /-- The chart is injective. -/
  injOn : InjOn χ U
  /-- The chart preserves orientations. -/
  preservesAt : ∀ p ∈ U,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.toBordismB.orientation χ p
  /-- The ribbons outside avoid the slab. -/
  rest_ribbons : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab
  /-- The coupons outside avoid the column. -/
  rest_coupons : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column
  /-- The ribbons of the graph avoid the core. -/
  graph_ribbons : ∀ z ∈ graph.1, z.1 ∉ Canon.coreCircle (τ 0)
  /-- The coupons of the graph avoid the core. -/
  graph_coupons : ∀ w ∈ graph.2, ∀ q, w.1 q ∉ Canon.coreCircle (τ 0)
  /-- The gluing map carries the graph to that of `W`. -/
  graph_map : graph.map ψ = W.graph.figure
  /-- The graph and the core show parallel strands in the column. -/
  graph_core : graph ⊔ coreFigure (τ 0) G =
    rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id R))
  /-- The graph of `V` shows the coupon there. -/
  figure_eq : V.graph.figure =
    rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.coupon R R f))

end DGGPR.Spanning

end
