/-
Expressions in place of the lines of a ribbon graph.
-/
import Canon.Lemmas.FurtherTheory.Ribbonisation.Balls
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.RibbonDiagram.LineWeight
import Canon.Lemmas.Skein.RibbonSkein.Isotopy

/-!
# Expressions in place of the lines of a ribbon graph

In a ball about a point of every line of a ribbon graph any expression can take the place of the
piece of the line there.
-/

open scoped Manifold
open BordismB RibbonGraphB Set CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.SphereDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphisms that colour the coupons of a graph in a bordism are those of its diagram. -/
theorem exists_coupon_of_mem_figure {R R' : DGGPR.DecoratedSurface C}
    {W : BordismB R.surface R'.surface} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}
    {w : (unitSquare → W.carrier) × Arrow C} (hw : w ∈ G.figure.2) :
    ∃ c, Arrow.mk (G.diagram.colouring.coupon c) = w.2 := by
  simp only [DGGPR.CobordismGraph.figure, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
  obtain ⟨h, hw⟩ := hw
  have h1 := (ManifoldFigure.couponColours_image (I := 𝓡∂ (2 + 1)) (G.chart h)
    ({z ∈ G.diagram.figure.1 | z.1 ∈ openCube}, G.diagram.figure.2)).subset ⟨w, hw, rfl⟩
  exact G.diagram.couponColours_figure.subset h1

/-- An expression between two pieces of a strand has the coupons of the expression. -/
theorem exists_coupon_of_mem_three {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {X Y : FreeMonoidalCategory (C × Bool)}
    (E : RibbonDiagramB C X Y) (β : ℝ × ℝ × ℝ → M) {w : (unitSquare → M) × Arrow C}
    (hw : w ∈ (Figure.image (𝓡∂ (2 + 1)) β
      ((RibbonDiagramB.id X).comp (E.comp (RibbonDiagramB.id Y))).figure).2) :
    ∃ v ∈ E.figure.2, v.2 = w.2 := by
  obtain ⟨v, hv, e⟩ := (ManifoldFigure.couponColours_image (I := 𝓡∂ (2 + 1)) β _).subset
    ⟨w, hw, rfl⟩
  have h : w.2 ∈ Figure.couponColours
      ((RibbonDiagramB.id X).comp (E.comp (RibbonDiagramB.id Y))).figure := ⟨v, hv, e⟩
  simp only [RibbonDiagramB.figure, Figure.couponColours_sup, Figure.couponColours_map,
    Figure.couponColours_cylinder, empty_union, union_empty] at h
  exact h

/-- **Expressions in place of the lines** of a ribbon graph, drawn in the same part of space. -/
theorem exists_showsIn_lines {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
    (G₀ : DGGPR.CobordismGraph (S := R) (S' := R') W) {ι : Type*} [Finite ι]
    (line : Fin G₀.diagram.graph.ribbons ≃ ι) {M : ι → C}
    (hM : ∀ ρ, G₀.diagram.colouring.ribbon ρ = M (line ρ))
    (P : ∀ F, RibbonDiagramB C (FreeMonoidalCategory.of (M F, true))
      (FreeMonoidalCategory.of (M F, true))) :
    ∃ (β : ι → ℝ × ℝ × ℝ → W.carrier) (G : DGGPR.CobordismGraph (S := R) (S' := R') W),
      let ball := fun F => β F '' Icc 0 1
      G.nhd = G₀.nhd ∧ (∀ F, IsOrientedCube W.orientation (β F) ∧
        (∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G₀.diagram.strand (line.symm F) u ∈ openCube ∧
          G₀.chart h (G₀.diagram.strand (line.symm F) u) ∈ ball F) ∧
        ManifoldFigure.part G₀.figure (ball F) = Figure.image (𝓡∂ (2 + 1)) (β F)
          (RibbonDiagramB.id (FreeMonoidalCategory.of (M F, true))).figure ∧
        ManifoldFigure.part G.figure (ball F) = Figure.image (𝓡∂ (2 + 1)) (β F)
          ((RibbonDiagramB.id _).comp ((P F).comp (RibbonDiagramB.id _))).figure) ∧
      Pairwise (Function.onFun Disjoint ball) ∧
      ManifoldFigure.part G.figure (⋃ F, ball F)ᶜ = ManifoldFigure.part G₀.figure (⋃ F, ball F)ᶜ ∧
      ∀ w ∈ G.figure.2, (∃ c, Arrow.mk (G₀.diagram.colouring.coupon c) = w.2) ∨
        ∃ F, ∃ v ∈ (P F).figure.2, v.2 = w.2 := by
  obtain ⟨β, hβ, hd⟩ := FurtherTheory.Orbifold.exists_balls G₀
  have h₀ : ∀ F, ManifoldFigure.part G₀.figure (β (line.symm F) '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (β (line.symm F))
        (RibbonDiagramB.id (FreeMonoidalCategory.of (M F, true))).figure := fun F => by
    rw [(hβ _).2.2, hM, line.apply_symm_apply]
  have hd' : Pairwise (Function.onFun Disjoint fun F => β (line.symm F) '' Icc 0 1) :=
    fun F F' h => hd (line.symm.injective.ne h)
  obtain ⟨G, ⟨hG, hG'⟩, hN⟩ := FurtherTheory.Orbifold.exists_showsIn G₀
    (fun F => (hβ (line.symm F)).1) hd' h₀ P
  refine ⟨fun F => β (line.symm F), G, hN,
    fun F => ⟨(hβ _).1, (hβ (line.symm F)).2.1, h₀ F, hG F⟩, hd', hG', fun w hw => ?_⟩
  let x := w.1 ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  by_cases hx : x ∈ ⋃ F, β (line.symm F) '' Icc 0 1
  · obtain ⟨F, hF⟩ := mem_iUnion.1 hx
    exact .inr ⟨F, exists_coupon_of_mem_three (P F) _
      ((congrArg Prod.snd (hG F)).subset ⟨hw, x, mem_range_self _, hF⟩)⟩
  · exact .inl (exists_coupon_of_mem_figure
      ((congrArg Prod.snd hG').subset ⟨hw, x, mem_range_self _, hx⟩).1)

end DefectTQFT.SphereDual
