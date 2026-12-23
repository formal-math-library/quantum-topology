/-
A filling and a closing read in space, glued to a closed cobordism on the three-sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureModel
import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel
import Canon.Lemmas.Manifold.ImplantOn
import Canon.DGGPR.Proofs.LawsHold.GluingCongr
import Canon.Homfly.GraphBasis.Proofs.Closing.Outside
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# Graphs read in space, glued on the three-sphere

Let the manifolds of a filling and of a closing of one surface glue to the three-sphere, the
first read in space, the second through the inversion.  If their two graphs read in space are a
graph of space, cut along the surface, then on the three-sphere their gluing is this graph.

## Main results

* `SkeinStructure.GraphBasis.map_figure_eq`: the figure of a graph drawn through a map of space.
* `SkeinStructure.GraphBasis.exists_isGluing_of_reading`: the gluing of a given graph of space.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function DGGPR
open DGGPR.StateSpace.SphereGluing (near far turnInv)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The inversion is smooth away from the origin. -/
theorem contDiffAt_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ turnInv p := by
  have hs : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≠ 0 :=
    (DGGPR.StateSpace.SphereGluing.sq_sum_pos hp).ne'
  unfold turnInv
  fun_prop (disch := exact hs)

variable {C : Type u} [Category.{v} C]

/-- The image of a figure under a composite map. -/
theorem map_figure_comp {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [TopologicalSpace Z] [ChartedSpace H'' Z] {f : X → Y} {g : Y → Z}
    (F : ManifoldFigure C I X) (hf : ∀ z ∈ F.1, MDifferentiableAt I I' f z.1)
    (hg : ∀ z ∈ F.1, MDifferentiableAt I' I'' g (f z.1)) :
    (F.map I' f).map I'' g = F.map I'' (g ∘ f) := by
  refine Prod.ext ?_ ?_
  · show (fun z => _) '' ((fun z => _) '' F.1) = (fun z => _) '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (hg z hz) (hf z hz)]
    rfl
  · exact image_image _ _ _

/-- Maps equal near the points of a figure and on its coupons give it one image. -/
theorem map_figure_congr {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
    [ChartedSpace H' Y] {f g : X → Y} (F : ManifoldFigure C I X)
    (h₁ : ∀ z ∈ F.1, f =ᶠ[𝓝 z.1] g) (h₂ : ∀ w ∈ F.2, ∀ q, f (w.1 q) = g (w.1 q)) :
    F.map I' f = F.map I' g := by
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · exact Sigma.ext (h₁ z hz).self_of_nhds (by rw [(h₁ z hz).mfderiv_eq]; exact HEq.rfl)
  · exact Prod.ext (funext (h₂ w hw)) rfl

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The figure of a graph drawn through a map of space.**  If a map of a bordism to space
carries the embedding of a graph to `α`, it carries the figure of the graph to the image of the
drawing under `α`. -/
theorem map_figure_eq {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    {ι : W.carrier → ℝ × ℝ × ℝ} {α : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hι : ∀ p ∈ T.nhd, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι (T.chart h p))
    (hα : EqOn (ι ∘ T.chart h) α T.nhd) :
    ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) ι T.figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) α
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) := by
  have hfig : T.figure = Figure.image (𝓡∂ (2 + 1)) (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
    le_antisymm (iSup_le fun _ => le_rfl)
      (le_iSup (fun h' : T.nhd.Nonempty => Figure.image (𝓡∂ (2 + 1)) (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h)
  have hmem : ∀ z ∈ T.diagram.figure.1, z.1 ∈ openCube → z.1 ∈ T.nhd := fun z hz hc =>
    T.support_subset_nhd ⟨T.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩), hc⟩
  have hcomp := Figure.image_comp (I := 𝓡∂ (2 + 1)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (T.chart h) ι
    ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)
    (fun z hz => T.mdifferentiableAt_chart h (hmem z hz.1 hz.2))
    (fun z hz => hι _ (hmem z hz.1 hz.2))
  rw [hfig]
  refine Eq.trans hcomp.symm (Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_))
  · have hev : ι ∘ T.chart h =ᶠ[𝓝 z.1] α :=
      hα.eventuallyEq_of_mem (T.isOpen_nhd.mem_nhds (hmem z hz.1 hz.2))
    exact Sigma.ext hev.self_of_nhds (by rw [hev.mfderiv_eq]; exact HEq.rfl)
  · refine exists_congr fun w₀ => and_congr_right fun hw₀ => and_congr_right fun _ => ?_
    obtain ⟨c, rfl⟩ := hw₀
    rw [show ((ι ∘ T.chart h) ∘ unitSquare.domRestrict (T.diagram.plaque c)) =
      α ∘ unitSquare.domRestrict (T.diagram.plaque c) from funext fun q => hα
        (T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩),
          T.diagram.plaque_mem_openCube c q.1 q.2⟩)]

/-- The reading of space in the three-sphere carries a graph of space to a graph. -/
theorem exists_nearGraph
    (T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) :
    ∃ T' : InManifold C (BordismB.sphere 2).orientation,
      T'.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near T.figure := by
  open DGGPR.StateSpace.SphereGluing in
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨InManifold.void _, by
      simp [InManifold.void, InManifold.figure, ManifoldFigure.map]⟩
  · have hd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) near p := fun p =>
      (isLocalDiffeomorph_near p).mdifferentiableAt (by simp)
    have hP : ∀ p ∈ P.nhd,
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) P.chart p := fun p hp =>
      (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)
    refine ⟨(InManifold.Drawing.mk P.diagram P.nhd (near ∘ P.chart) P.isOpen_nhd
      P.support_subset_nhd (isLocalDiffeomorph_near.contMDiff.comp_contMDiffOn P.contMDiffOn_chart)
      (injective_near.comp_injOn P.injOn_chart)
      fun p hp => (preservesAt_near _).comp (P.preservesAt_chart p hp) (hd _) (hP p hp)).graph,
      ?_⟩
    exact Figure.image_comp P.chart near P.diagram.figure (fun z hz => hP _
      (P.support_subset_nhd (P.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩))))
      fun z _ => hd _

section Gluing

open DGGPR.StateSpace.SphereGluing

variable {S : DecoratedSurface C} {A : DecoratedCobordism DecoratedSurface.empty S}
  {B : DecoratedCobordism S DecoratedSurface.empty}
  {ι₁ : A.toBordismB.carrier → ℝ × ℝ × ℝ} {ι₂ : B.toBordismB.carrier → ℝ × ℝ × ℝ}

/-- A filling read in space, on the sphere. -/
theorem map_figure_left (hι₁ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι₁) :
    A.graph.figure.map (near ∘ ι₁) = ManifoldFigure.map (𝓡∂ (2 + 1)) near
      (ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) ι₁ A.graph.figure) :=
  (map_figure_comp _ (fun _ _ => hι₁.mdifferentiableAt (by simp))
    fun _ _ => (isLocalDiffeomorph_near _).mdifferentiableAt (by simp)).symm

/-- A closing read through the inversion, away from infinity, on the sphere. -/
theorem map_figure_right (hι₂ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι₂)
    (h0 : ∀ w ∈ B.graph.support, ι₂ w ≠ 0) :
    B.graph.figure.map (far ∘ ι₂) = ManifoldFigure.map (𝓡∂ (2 + 1)) near
      (ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) (turnInv ∘ ι₂) B.graph.figure) := by
  have hcoupon : ∀ w ∈ B.graph.figure.2, ∀ q, w.1 q ∈ B.graph.support := fun w hw q => by
    refine Or.inl (Or.inl ?_)
    rw [B.graph.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
  rw [map_figure_comp _ (fun z hz => ((contDiffAt_turnInv
      (h0 _ (B.graph.fst_mem_of_mem_figure hz).1)).contMDiffAt.comp z.1
        (hι₂ z.1)).mdifferentiableAt (by simp))
    fun _ _ => (isLocalDiffeomorph_near _).mdifferentiableAt (by simp)]
  refine map_figure_congr _ (fun z hz => ?_) fun w hw q => far_eq_near (h0 _ (hcoupon w hw q))
  filter_upwards [hι₂.continuous.continuousAt.eventually_ne
    (h0 _ (B.graph.fst_mem_of_mem_figure hz).1)] with y hy using far_eq_near hy

/-- The points of a graph of space and of its copy on the sphere. -/
theorem support_eq_near_image
    {T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}
    {X : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2)}
    (h : X.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near T.figure) :
    X.support = near '' T.support := by
  have hmarks : X.support = Sigma.fst '' X.figure.1 ∪ ⋃ w ∈ X.figure.2, range w.1 := by
    unfold CobordismGraph.support
    rw [X.iUnion_chart_image_support_eq,
      show (DecoratedSurface.empty : DecoratedSurface C).marks = ∅ from rfl]
    simp
  rw [hmarks, h, InManifold.support_eq_figure]
  simp only [ManifoldFigure.map, InManifold.figure, image_union, image_iUnion, image_image,
    biUnion_image, ← range_comp, Function.comp_def]

/-- **Gluing on the three-sphere.**  Let the manifolds of `A` and `B` glue to the three-sphere,
that of `A` read in space by `ι₁` and that of `B` through the inversion by `ι₂`, with the graph
of `B` away from the point at infinity.  If a graph `T` of space has the points of the two
graphs and, off the surface, their figures, then `A` and `B` glue to a closed cobordism on the
three-sphere with the graph `T`. -/
theorem exists_isGluing_of_reading
    (hg : BordismB.IsGluing A.toBordismB B.toBordismB (BordismB.sphere 2) (near ∘ ι₁) (far ∘ ι₂))
    (hι₁ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι₁)
    (hι₂ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι₂)
    (h0 : ∀ w ∈ B.graph.support, ι₂ w ≠ 0)
    (T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
    (hsupp : T.support = ι₁ '' A.graph.support ∪ (turnInv ∘ ι₂) '' B.graph.support)
    (hfst : {z ∈ T.strands | z.1 ∉ range (ι₁ ∘ A.toBordismB.outEnd)} =
      (ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) ι₁ A.graph.figure).1 ∪
        (ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) (turnInv ∘ ι₂) B.graph.figure).1)
    (hsnd : T.coupons = (ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) ι₁ A.graph.figure).2 ∪
        (ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) (turnInv ∘ ι₂) B.graph.figure).2) :
    ∃ (T' : InManifold C (BordismB.sphere 2).orientation)
      (X : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2)) (n : ℤ),
      A.IsGluing B ⟨BordismB.sphere 2, X, n⟩ ∧
      DecoratedCobordism.HasClosedGraph (⟨BordismB.sphere 2, X, n⟩ :
        DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty) T' ∧
      T'.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near T.figure := by
  obtain ⟨T', hT'⟩ := exists_nearGraph T
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_graph_of_inManifold (BordismB.sphere 2) T'
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  have hfig : X.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near T.figure := hX.trans hT'
  refine ⟨T', X, _, ⟨near ∘ ι₁, far ∘ ι₂, hg, ?_, ?_, ?_, β, hβ, rfl⟩, hX.symm, hT'⟩
  · show X.support = _
    rw [support_eq_near_image hfig, hsupp, image_union, ← image_comp, ← image_comp]
    exact congrArg _ (image_congr fun w hw => (far_eq_near (h0 w hw)).symm)
  · show {z ∈ X.figure.1 | z.1 ∉ range ((near ∘ ι₁) ∘ A.toBordismB.outEnd)} = _
    rw [map_figure_left hι₁, map_figure_right hι₂ h0, hfig]
    show {z ∈ (fun z => _) '' T.strands | _} = (fun z => _) '' _ ∪ (fun z => _) '' _
    rw [← image_union, ← hfst]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hn⟩
      exact ⟨y, ⟨hy, fun ⟨x, hx⟩ => hn ⟨x, congrArg near hx⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun ⟨x, hx⟩ => hn ⟨x, injective_near hx⟩⟩
  · show X.figure.2 = _
    rw [map_figure_left hι₁, map_figure_right hι₂ h0, hfig]
    show (fun w => _) '' T.coupons = (fun w => _) '' _ ∪ (fun w => _) '' _
    rw [← image_union, ← hsnd]

end Gluing

end SkeinStructure.GraphBasis

end
