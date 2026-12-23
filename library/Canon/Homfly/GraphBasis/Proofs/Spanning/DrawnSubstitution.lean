/-
Fillings drawn in the chart of a given graph.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Drawings in the chart of a graph

A diagram with the ends of the drawing of a filling, inside the domain of its chart, gives a
filling of the same surface by the same manifold.  A diagram moved by a compactly supported
diffeomorphism of the domain gives a diffeomorphic filling.

## Main definitions

* `SkeinStructure.GraphBasis.drawnFilling M D hD`: the filling given by a diagram.

## Main results

* `SkeinStructure.GraphBasis.isDiffeomorphic_drawnFilling`: moved diagrams give diffeomorphic
  fillings.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- The cobordism `M` with its graph replaced by the diagram `D` in the same chart. -/
def drawnFilling (M : DecoratedCobordism S S') (D : Diagram M.graph.bottom M.graph.top)
    (hD : D.support ∩ openCube ⊆ M.graph.nhd) : DecoratedCobordism S S' :=
  ⟨M.toBordismB, M.graph.redraw D hD, M.weight⟩

/-- The part of a figure of space that a chart of a graph shows: the points in the open cube and
all coupons. -/
def innerFigure (F : Figure C) : Figure C :=
  ({z ∈ F.1 | z.1 ∈ openCube}, F.2)

/-- The figure of a graph is the image of the inner part of the figure of its diagram. -/
theorem figure_eq_image_innerFigure {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty) :
    T.figure = Figure.image (𝓡∂ (2 + 1)) (T.chart h) (innerFigure T.diagram.figure) := by
  show (⨆ h', Figure.image (𝓡∂ (2 + 1)) (T.chart h') (innerFigure T.diagram.figure)) = _
  exact iSup_pos h

/-- A graph whose chart is nowhere has no figure. -/
theorem figure_eq_empty {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (h : ¬T.nhd.Nonempty) : T.figure = (∅, ∅) :=
  Prod.ext (eq_empty_of_forall_notMem fun z hz => h ((T.mem_figure_fst_iff z).1 hz).1)
    (eq_empty_of_forall_notMem fun z hz => h ((T.mem_figure_snd_iff z).1 hz).1)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map of space carries a figure to its image, coupons up to parametrisation. -/
theorem image_map {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (χ : ℝ × ℝ × ℝ → X) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (F : Figure C)
    (hΨ : ∀ z ∈ F.1, DifferentiableAt ℝ Ψ z.1)
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (Ψ z.1)) :
    Figure.image (𝓡∂ (2 + 1)) χ (F.map Ψ) = Figure.image (𝓡∂ (2 + 1)) (χ ∘ Ψ) F := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (hχ z hz) (hΨ z hz).mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  · constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, he, hs⟩
      exact ⟨w₀, hw₀, he, hs⟩
    · rintro ⟨w₀, hw₀, he, hs⟩
      exact ⟨_, mem_image_of_mem _ hw₀, he, hs⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Images of unions of figures are unions of images. -/
theorem image_sup {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (χ : ℝ × ℝ × ℝ → X) (F G : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) χ (F ⊔ G) =
      Figure.image (𝓡∂ (2 + 1)) χ F ⊔ Figure.image (𝓡∂ (2 + 1)) χ G := by
  refine Prod.ext (image_union ..) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨w₀, hw₀ | hw₀, h⟩
    exacts [Or.inl ⟨w₀, hw₀, h⟩, Or.inr ⟨w₀, hw₀, h⟩]
  · rintro (⟨w₀, hw₀, h⟩ | ⟨w₀, hw₀, h⟩)
    exacts [⟨w₀, Or.inl hw₀, h⟩, ⟨w₀, Or.inr hw₀, h⟩]

/-- **A moved drawing.**  A diffeomorphism of space that is supported in a compact part of the
domain of the chart and keeps the orientation gives diffeomorphic cobordisms from a drawing and
its image. -/
theorem isDiffeomorphic_drawnFilling (M : DecoratedCobordism S S')
    (D D' : Diagram M.graph.bottom M.graph.top) (hD : D.support ∩ openCube ⊆ M.graph.nhd)
    (hD' : D'.support ∩ openCube ⊆ M.graph.nhd)
    (φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hdet : ∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
      (fderiv ℝ φ x (0, 0, 1)))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKN : K ⊆ M.graph.nhd) (hfix : ∀ x ∉ K, φ x = x)
    (hfig : innerFigure D'.figure = (innerFigure D.figure).map φ) :
    (drawnFilling M D hD).IsDiffeomorphic (drawnFilling M D' hD') := by
  by_cases hne : M.graph.nhd.Nonempty
  · obtain ⟨H, hH, happ, hφN, hout⟩ := exists_chartDiffeo M.graph.isOpen_nhd
      (M.graph.contMDiffOn_chart hne) (M.graph.injOn_chart hne) (M.graph.preservesAt_chart hne)
      φ hdet hK hKN hfix
    refine ⟨H, hH, ?_, rfl⟩
    have key := map_sup_figureImage M.graph.isOpen_nhd (M.graph.contMDiffOn_chart hne)
      (φ.contMDiff.contDiff.differentiable (by simp)) hφN hK hKN H happ hout (∅, ∅)
      (fun z hz => hz.elim) (fun w hw => hw.elim) (innerFigure D.figure)
      (fun z hz => (M.graph.redraw D hD).mem_nhd_of_mem_figure hz.1 hz.2)
      fun w hw q => (M.graph.redraw D hD).mem_nhd_of_mem_coupon hw q
    rw [show ((∅, ∅) : BordismFigure C M.toBordismB.carrier) = ⊥ from rfl, bot_sup_eq, bot_sup_eq,
      ← hfig] at key
    show (M.graph.redraw D hD).figure.map H = (M.graph.redraw D' hD').figure
    rw [figure_eq_image_innerFigure (M.graph.redraw D hD) hne,
      figure_eq_image_innerFigure (M.graph.redraw D' hD') hne]
    exact key
  · refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, rfl⟩
    have e : ∀ (E : Diagram M.graph.bottom M.graph.top) (hE : E.support ∩ openCube ⊆ M.graph.nhd),
        (M.graph.redraw E hE).figure = (∅, ∅) := fun E hE => Prod.ext
      (eq_empty_iff_forall_notMem.2 fun z hz =>
        hne ((CobordismGraph.mem_figure_fst_iff _ _).1 hz).1)
      (eq_empty_iff_forall_notMem.2 fun z hz =>
        hne ((CobordismGraph.mem_figure_snd_iff _ _).1 hz).1)
    show (M.graph.redraw D hD).figure.map _ = (M.graph.redraw D' hD').figure
    rw [e D hD, e D' hD']
    exact Prod.ext (image_empty _) (image_empty _)

end SkeinStructure.GraphBasis

end
