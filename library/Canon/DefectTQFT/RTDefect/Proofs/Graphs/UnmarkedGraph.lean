/-
Graphs in bordisms between surfaces without marked points.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Graphs between surfaces without marked points

In a bordism between surfaces without marked points a graph has the points of its figure and
none on the ends.  So composites along such surfaces are recognised by their figures alone, and
graphs of bordisms between them have no free ends in the faces of the cube.

## Main results

* `FieldTheoryResults.RTDefect.figure_eq_of_isGluing`: the figure of a composite is the union.
* `FieldTheoryResults.RTDefect.isGluing_of_figure_eq`: a graph with that figure makes a composite.
* `FieldTheoryResults.RTDefect.map_eq_of_figure_eq`: a theory sees only the figure.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- Nothing ends on the bottom face above an unmarked surface. -/
theorem bottom_pts_eq_empty {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) (hS : S.marks = ∅) : G.bottom.pts = ∅ :=
  eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := G.bottom_end a ha
    exact notMem_empty p (hS ▸ hp)

/-- Nothing ends on the top face below an unmarked surface. -/
theorem top_pts_eq_empty {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) (hT : T.marks = ∅) : G.top.pts = ∅ :=
  eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := G.top_end a ha
    exact notMem_empty p (hT ▸ hp)

/-- The points of a graph between unmarked surfaces are those of its figure. -/
theorem support_eq_of_unmarked {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) (hS : S.marks = ∅) (hT : T.marks = ∅) :
    G.support = Sigma.fst '' G.figure.1 ∪ ⋃ w ∈ G.figure.2, range w.1 := by
  simp only [CobordismGraph.support, hS, hT, image_empty, union_empty,
    G.iUnion_chart_image_support_eq]

/-- No point of a composite is on an unmarked seam. -/
theorem notMem_seam_of_support_eq {W₁ : BordismB R.surface S.surface}
    {W₂ : BordismB S.surface T.surface} {W : BordismB R.surface T.surface}
    {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
    (hg : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (G₁ : CobordismGraph (S := R) (S' := S) W₁) (G₂ : CobordismGraph (S := S) (S' := T) W₂)
    (hS : S.marks = ∅) {x : W.carrier} (hx : x ∈ j₁ '' G₁.support ∪ j₂ '' G₂.support) :
    x ∉ range (j₁ ∘ W₁.outEnd) := by
  rintro ⟨y, rfl⟩
  have hno : y ∉ MarkedPoint.pt '' S.marks := by simp [hS]
  rcases hx with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · exact hno ((G₁.outEnd_mem_support_iff y).1 (hg.injective_left he ▸ ha))
  · obtain ⟨y', hy₁, hy₂⟩ := (hg.eq_iff (W₁.outEnd y) b).1 he.symm
    obtain rfl : y' = y := (Prod.ext_iff.1 (W₁.injective_outCollar hy₁.symm)).2
    subst hy₂
    exact hno ((G₂.inEnd_mem_support_iff y').1 hb)

/-- **The figure of a composite along an unmarked surface is the union of the two figures.** -/
theorem figure_eq_of_isGluing {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (h : M₁.IsGluing M₂ X) (hS : S.marks = ∅) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      X.graph.figure = (M₁.graph.figure.map j₁ ⊔ M₂.graph.figure.map j₂) ∧
      ∃ β : LinearMap.BilinForm ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1),
        S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
        X.weight = M₁.weight + M₂.weight -
          β.maslovIndexB (M₁.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
            (M₂.toBordismB.pullLagrangian T.lagrangian) := by
  obtain ⟨j₁, j₂, hg, hsup, h1, h2, hw⟩ := h
  refine ⟨j₁, j₂, hg, Prod.ext (Eq.trans ?_ h1) h2, hw⟩
  refine Set.ext fun z => ⟨fun hz => ⟨hz, ?_⟩, fun hz => hz.1⟩
  exact notMem_seam_of_support_eq hg _ _ hS (hsup ▸ (X.graph.fst_mem_of_mem_figure hz).1)

/-- **A graph with the united figure makes a composite**, the surfaces being unmarked. -/
theorem isGluing_of_figure_eq {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (hR : R.marks = ∅) (hS : S.marks = ∅) (hT : T.marks = ∅)
    {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}
    (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂)
    (hfig : X.graph.figure = (M₁.graph.figure.map j₁ ⊔ M₂.graph.figure.map j₂))
    (hw : ∃ β : LinearMap.BilinForm ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1),
        S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
        X.weight = M₁.weight + M₂.weight -
          β.maslovIndexB (M₁.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
            (M₂.toBordismB.pullLagrangian T.lagrangian)) :
    M₁.IsGluing M₂ X := by
  have h1 := congrArg Prod.fst hfig
  have h2 := congrArg Prod.snd hfig
  have hsup : X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support := by
    rw [support_eq_of_unmarked _ hR hT, support_eq_of_unmarked _ hR hS,
      support_eq_of_unmarked _ hS hT, h1, h2, Prod.fst_sup, Prod.snd_sup]
    simp only [BordismFigure.map, sup_eq_union, image_union, image_image, image_iUnion₂,
      biUnion_union, biUnion_image, ← range_comp]
    exact union_union_union_comm _ _ _ _
  refine ⟨j₁, j₂, hg, hsup, Eq.trans (Set.ext fun z => ?_) h1, h2, hw⟩
  exact ⟨fun hz => hz.1, fun hz => ⟨hz, notMem_seam_of_support_eq hg _ _ hS
    (hsup ▸ (X.graph.fst_mem_of_mem_figure hz).1)⟩⟩

/-- A theory sees only the figure of a graph. -/
theorem map_eq_of_figure_eq {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphFunctor obj map μ ε) {W : BordismB S.surface T.surface}
    {G G' : CobordismGraph (S := S) (S' := T) W} (h : G.figure = G'.figure) (n : ℤ) :
    map ⟨W, G, n⟩ = map ⟨W, G', n⟩ :=
  hZ.map_congr _ _ ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
    (BordismFigure.map_id_eq _).trans h, rfl⟩

end FieldTheoryResults.RTDefect

end
