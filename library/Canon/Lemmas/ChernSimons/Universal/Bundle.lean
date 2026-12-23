/-
The smooth principal bundle of frames over its orbit space.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.ChernSimons.Universal.Base

/-!
# The bundle of universal frames

The projection of the frames to their orbit space is a smooth principal bundle: over the image of
a slice domain the group coordinate is a smooth equivariant second component of a trivialisation.

## Main definitions and results

* `frameTrivialization F₀`: the trivialisation over the chart at `F₀`.
* `frameBundle R K`: the principal bundle, and `frameBundle_isSmooth`.
-/

open Bundle ContinuousLinearMap MulOpposite Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {R : FrameRep I G} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The section of the projection over the chart at `F₀`, translated by a group element. -/
def frameSection (F₀ : FrameSpace R K) (x : frameBase R K × G) : FrameSpace R K :=
  op x.2 • F₀.slicePoint (frameChart F₀ x.1)

/-- The translated section is smooth over the chart. -/
theorem contMDiffOn_frameSection (F₀ : FrameSpace R K) :
    ContMDiffOn (𝓘(ℝ, frameModel R K).prod I) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞
      (frameSection F₀) ((frameChart F₀).source ×ˢ univ) := by
  have hc : ContMDiffOn (𝓘(ℝ, frameModel R K).prod I) 𝓘(ℝ, frameModel R K) ∞
      (fun x : frameBase R K × G => frameChart F₀ x.1) ((frameChart F₀).source ×ˢ univ) :=
    (contMDiffOn_of_mem_maximalAtlas (frameChart_mem_maximalAtlas F₀)).comp contMDiffOn_fst
      fun x hx => hx.1
  exact FrameSpace.contMDiff_smul.comp_contMDiffOn
    (((FrameSpace.contMDiffOn_slicePoint F₀).comp hc
      fun x hx => (frameChart F₀).map_source hx.1).prodMk contMDiffOn_snd)

/-- The trivialisation of the frames over the chart at `F₀`, by the group coordinate. -/
def frameTrivialization (F₀ : FrameSpace R K) : Trivialization G (frameProj R K) where
  toFun F := (frameProj R K F, F₀.coord F)
  invFun := frameSection F₀
  source := F₀.sliceDomain
  target := (frameChart F₀).source ×ˢ univ
  map_source' F hF := ⟨frameProj_mem_frameChart_source.2 hF, mem_univ _⟩
  map_target' x hx :=
    (FrameSpace.smul_mem_sliceDomain_iff x.2).2
      (FrameSpace.slicePoint_mem ((frameChart F₀).map_source hx.1)).1
  left_inv' F hF := by
    rw [frameSection, frameChart_frameProj hF, FrameSpace.slicePoint_chartFun hF,
      FrameSpace.smul_sliceRep]
  right_inv' x hx := by
    obtain ⟨hd, hc⟩ := FrameSpace.slicePoint_mem ((frameChart F₀).map_source hx.1)
    refine Prod.ext ?_ ?_
    · rw [frameSection, frameProj_smul, ← frameChart_symm_apply, (frameChart F₀).left_inv hx.1]
    · show F₀.coord (frameSection F₀ x) = x.2
      rw [frameSection, FrameSpace.coord_smul hd, hc, one_mul]
  open_source := FrameSpace.isOpen_sliceDomain F₀
  open_target := (frameChart F₀).open_source.prod isOpen_univ
  continuousOn_toFun :=
    (continuous_frameProj R K).continuousOn.prodMk (FrameSpace.contMDiffOn_coord F₀).continuousOn
  continuousOn_invFun := (contMDiffOn_frameSection F₀).continuousOn
  baseSet := (frameChart F₀).source
  open_baseSet := (frameChart F₀).open_source
  source_eq := Set.ext fun _ => frameProj_mem_frameChart_source.symm
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The trivialisation turns the action into right multiplication. -/
theorem frameTrivialization_smul (F₀ : FrameSpace R K) {F : FrameSpace R K}
    (hF : F ∈ (frameTrivialization F₀).source) (g : G) :
    (frameTrivialization F₀ (op g • F)).2 = (frameTrivialization F₀ F).2 * g :=
  FrameSpace.coord_smul hF g

variable (R K)

/-- The principal bundle of frames over their orbit space. -/
abbrev frameBundle : PrincipalBundle.{0} G (frameBase R K) where
  E := FrameSpace R K
  proj := frameProj R K
  proj_smul := frameProj_smul
  exists_trivialization b :=
    ⟨frameTrivialization (Quotient.out b), FrameSpace.mem_sliceDomain_self _,
      fun _ hF g => frameTrivialization_smul _ hF g⟩

/-- The bundle of frames is smooth. -/
theorem frameBundle_isSmooth :
    (frameBundle R K).IsSmooth 𝓘(ℝ, frameModel R K) I
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) where
  contMDiff_proj := contMDiff_frameProj
  exists_trivialization b :=
    ⟨frameTrivialization (Quotient.out b), FrameSpace.mem_sliceDomain_self _,
      fun _ hF g => frameTrivialization_smul _ hF g,
      contMDiff_frameProj.contMDiffOn.prodMk (FrameSpace.contMDiffOn_coord _),
      contMDiffOn_frameSection _⟩
  contMDiff_smul := FrameSpace.contMDiff_smul

end ChernSimons.Universal
