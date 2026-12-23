/-
Gluings of decorated cobordisms coloured by a category are unique up to diffeomorphism.
-/
import Canon.Lemmas.DGGPR.LawsHold.FigureSeam
import Canon.Lemmas.DGGPR.Universal.Laws
import Canon.Lemmas.CGP.GluingDiffeomorphic

/-!
# Gluings are unique up to diffeomorphism

Gluings of diffeomorphic decorated cobordisms are diffeomorphic: the comparison of the two glued
bordisms carries the pieces to the pieces, the graph is determined at the seam by continuity and
the weights agree because a surface has one cup pairing.

## Main results

* `DGGPR.DecoratedCobordism.joined_graph_map`.
* `DGGPR.DecoratedCobordism.IsGluing.isDiffeomorphic_congr`.
* `DGGPR.DecoratedCobordism.IsGluing.isDiffeomorphic`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under a composite is the image of the image, for maps differentiable at
its points. -/
theorem BordismFigure.map_map_of_mem {X Y Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (f : X → Y) (g : Y → Z)
    (T : BordismFigure C X)
    (hf : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z.1)
    (hg : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (f z.1)) :
    (T.map f).map g = T.map (g ∘ f) := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' ((fun z => _) '' T.1) = (fun z => _) '' T.1
    rw [Set.image_image]
    refine Set.image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (hg z hz) (hf z hz)]
    rfl
  · change (fun w => _) '' ((fun w => _) '' T.2) = (fun w => _) '' T.2
    rw [Set.image_image]
    rfl

namespace DecoratedCobordism

variable {S S' S'' : DecoratedSurface C} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : BordismB S.surface S''.surface}
  {j₁ : M₁.toBordismB.carrier → X.carrier} {j₂ : M₂.toBordismB.carrier → X.carrier}

/-- The first piece meets the union of the images of the two graphs in its own graph. -/
theorem apply_left_mem_iff (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (w : M₁.toBordismB.carrier) :
    j₁ w ∈ j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ↔ w ∈ M₁.graph.support := by
  refine ⟨?_, fun h => Or.inl ⟨w, h, rfl⟩⟩
  rintro (⟨w', hw', he⟩ | ⟨z, hz, he⟩)
  · rwa [← hg.injective_left he]
  · obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff _ _).1 he.symm
    exact (M₁.graph.outEnd_mem_support_iff y).2 ((M₂.graph.inEnd_mem_support_iff y).1 hz)

/-- A point of the figure of a joined graph on the seam is over a marked point. -/
theorem fst_mem_of_mem_range_seam (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (T : CobordismGraph (S := S) (S' := S'') X)
    (hT : T.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    {z : Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ T.figure.1) (hs : z.1 ∈ range (j₁ ∘ M₁.toBordismB.outEnd)) :
    z.1 ∈ (j₁ ∘ M₁.toBordismB.outEnd) '' (MarkedPoint.pt '' S'.marks) := by
  obtain ⟨y, hy⟩ := hs
  have h1 := (T.fst_mem_of_mem_figure hz).1
  rw [hT, ← hy, Function.comp_apply, apply_left_mem_iff hg,
    M₁.graph.outEnd_mem_support_iff] at h1
  exact ⟨y, h1, hy⟩

/-- A graph in a glued bordism with the points of the pieces is determined by its figure off the
seam. -/
theorem figure_fst_eq_of_seam (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (T T' : CobordismGraph (S := S) (S' := S'') X)
    (hT : T.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    (hT' : T'.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    (h : {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
      {z ∈ T'.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)}) :
    T.figure.1 = T'.figure.1 := by
  refine T.figure_fst_eq_of_finite T' ((S'.finite_marks.image MarkedPoint.pt).image
    (j₁ ∘ M₁.toBordismB.outEnd)) (hT.trans hT'.symm) ?_
  have hoff : ∀ G : CobordismGraph (S := S) (S' := S'') X,
      G.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support →
      {z ∈ G.figure.1 | z.1 ∉ (j₁ ∘ M₁.toBordismB.outEnd) '' (MarkedPoint.pt '' S'.marks)} =
        {z ∈ G.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} := fun G hG => by
    ext z
    exact ⟨fun ⟨hz, hzF⟩ => ⟨hz, fun h0 => hzF (fst_mem_of_mem_range_seam hg G hG hz h0)⟩,
      fun ⟨hz, hzs⟩ => ⟨hz, fun hzF => hzs (image_subset_range _ _ hzF)⟩⟩
  rw [hoff T hT, hoff T' hT', h]

/-- An identification of two glued bordisms which carries the pieces to the pieces carries a
joined graph to a joined graph. -/
theorem joined_graph_map (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (G : CobordismGraph (S := S) (S' := S'') X)
    (hsupp : G.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    (hfig₁ : {z ∈ G.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
      (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1)
    (hfig₂ : G.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2)
    {X' : BordismB S.surface S''.surface} {j₁' : M₁.toBordismB.carrier → X'.carrier}
    {j₂' : M₂.toBordismB.carrier → X'.carrier}
    (ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.carrier) (hψ : CGP.IsBordismEquiv X X' ψ)
    (hψ₁ : ∀ w, ψ (j₁ w) = j₁' w) (hψ₂ : ∀ w, ψ (j₂ w) = j₂' w) :
    (G.map ψ hψ).support = j₁' '' M₁.graph.support ∪ j₂' '' M₂.graph.support ∧
      {z ∈ (G.map ψ hψ).figure.1 | z.1 ∉ range (j₁' ∘ M₁.toBordismB.outEnd)} =
        (M₁.graph.figure.map j₁').1 ∪ (M₂.graph.figure.map j₂').1 ∧
      (G.map ψ hψ).figure.2 =
        (M₁.graph.figure.map j₁').2 ∪ (M₂.graph.figure.map j₂').2 := by
  have hseamψ : ∀ y, ψ (j₁ (M₁.toBordismB.outEnd y)) = j₁' (M₁.toBordismB.outEnd y) :=
    fun y => hψ₁ _
  have hd₁ : ∀ z ∈ M₁.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 := fun z hz =>
    (hg.isLocalDiffeomorphAt_left _ (M₁.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt
      (by simp)
  have hd₂ : ∀ z ∈ M₂.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 := fun z hz =>
    (hg.isLocalDiffeomorphAt_right _ (M₂.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt
      (by simp)
  have hmap₁ : (M₁.graph.figure.map j₁).map ψ = M₁.graph.figure.map j₁' := by
    rw [BordismFigure.map_map_of_mem _ _ _ hd₁ fun z _ => ψ.mdifferentiable (by simp) _,
      show ψ ∘ j₁ = j₁' from funext hψ₁]
  have hmap₂ : (M₂.graph.figure.map j₂).map ψ = M₂.graph.figure.map j₂' := by
    rw [BordismFigure.map_map_of_mem _ _ _ hd₂ fun z _ => ψ.mdifferentiable (by simp) _,
      show ψ ∘ j₂ = j₂' from funext hψ₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [G.support_map ψ hψ, hsupp, image_union, image_image, image_image]
    simp only [hψ₁, hψ₂]
  · rw [← hmap₁, ← hmap₂, G.figure_map ψ hψ]
    change _ = (fun z => _) '' (M₁.graph.figure.map j₁).1 ∪
      (fun z => _) '' (M₂.graph.figure.map j₂).1
    rw [← image_union, ← hfig₁]
    ext z
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hzs⟩
      refine ⟨z₀, ⟨hz₀, ?_⟩, rfl⟩
      rintro ⟨y, hy⟩
      exact hzs ⟨y, (hseamψ y).symm.trans (congrArg ψ hy)⟩
    · rintro ⟨z₀, ⟨hz₀, hzs⟩, rfl⟩
      refine ⟨⟨z₀, hz₀, rfl⟩, ?_⟩
      rintro ⟨y, hy⟩
      exact hzs ⟨y, ψ.injective ((hseamψ y).trans hy)⟩
  · rw [G.figure_map ψ hψ]
    change (fun w => (ψ ∘ w.1, w.2)) '' G.figure.2 = _
    rw [hfig₂, image_union, ← hmap₁, ← hmap₂]
    rfl

/-- **Gluings of diffeomorphic decorated cobordisms are diffeomorphic.** -/
theorem IsGluing.isDiffeomorphic_congr {M₁' : DecoratedCobordism S S'}
    {M₂' : DecoratedCobordism S' S''} {X X' : DecoratedCobordism S S''}
    (h : M₁.IsGluing M₂ X) (h₁ : M₁.IsDiffeomorphic M₁') (h₂ : M₂.IsDiffeomorphic M₂')
    (h' : M₁'.IsGluing M₂' X') : X.IsDiffeomorphic X' := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := h
  obtain ⟨k₁, k₂, hk, hsupp', hfig₁', hfig₂', β', hβ', hw'⟩ := h'
  obtain ⟨θ₁, he₁, hS₁, hn₁⟩ := h₁
  obtain ⟨θ₂, he₂, hS₂, hn₂⟩ := h₂
  have hg' : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X'.toBordismB (k₁ ∘ θ₁) (k₂ ∘ θ₂) :=
    (hk.congr_left he₁).congr_right he₂
  rw [← image_support_eq he₁ hS₁, ← image_support_eq he₂ hS₂, image_image, image_image] at hsupp'
  change X'.graph.support = (k₁ ∘ θ₁) '' M₁.graph.support ∪ (k₂ ∘ θ₂) '' M₂.graph.support
    at hsupp'
  have hnear₁ : ∀ z ∈ M₁.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ (θ₁ z.1) := fun z hz =>
    (hk.isLocalDiffeomorphAt_left _ (M₁'.graph.fst_mem_of_mem_figure
      ((congrArg Prod.fst hS₁).subset ⟨z, hz, rfl⟩)).2.2).mdifferentiableAt (by simp)
  have hnear₂ : ∀ z ∈ M₂.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ (θ₂ z.1) := fun z hz =>
    (hk.isLocalDiffeomorphAt_right _ (M₂'.graph.fst_mem_of_mem_figure
      ((congrArg Prod.fst hS₂).subset ⟨z, hz, rfl⟩)).2.1).mdifferentiableAt (by simp)
  have hk₁ : M₁'.graph.figure.map k₁ = M₁.graph.figure.map (k₁ ∘ θ₁) := by
    rw [← hS₁, BordismFigure.map_map_of_mem θ₁ k₁ _ (fun z _ => θ₁.mdifferentiable (by simp) _)
      hnear₁]
  have hk₂ : M₂'.graph.figure.map k₂ = M₂.graph.figure.map (k₂ ∘ θ₂) := by
    rw [← hS₂, BordismFigure.map_map_of_mem θ₂ k₂ _ (fun z _ => θ₂.mdifferentiable (by simp) _)
      hnear₂]
  rw [hk₁, hk₂, show range (k₁ ∘ M₁'.toBordismB.outEnd) =
      range ((k₁ ∘ θ₁) ∘ M₁.toBordismB.outEnd) from
    congrArg range (funext fun y => (congrArg k₁ (he₁.apply_outEnd y)).symm)] at hfig₁'
  rw [hk₁, hk₂] at hfig₂'
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hg.exists_isBordismEquiv hg'
  obtain ⟨hTs, hT1, hT2⟩ := joined_graph_map hg X.graph hsupp hfig₁ hfig₂ ψ hψ hψ₁ hψ₂
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [← X.graph.figure_map ψ hψ]
    exact Prod.ext (figure_fst_eq_of_seam hg' _ X'.graph hTs hsupp' (hT1.trans hfig₁'.symm))
      (hT2.trans hfig₂'.symm)
  · rw [hw, hw', hβ.eq (k := 1) hβ', hn₁, hn₂, he₁.pushLagrangian_eq, he₂.pullLagrangian_eq]

/-- **Two gluings of the same decorated cobordisms are diffeomorphic.** -/
theorem IsGluing.isDiffeomorphic {X X' : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X)
    (h' : M₁.IsGluing M₂ X') : X.IsDiffeomorphic X' :=
  h.isDiffeomorphic_congr (isDiffeomorphic_refl M₁) (isDiffeomorphic_refl M₂) h'

end DecoratedCobordism

end DGGPR

end
