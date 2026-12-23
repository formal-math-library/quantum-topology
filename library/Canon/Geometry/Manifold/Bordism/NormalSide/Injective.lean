import Canon.Geometry.Manifold.Bordism.NormalSide.Header
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section

namespace NormalSide

open Set Topology Filter
open scoped Manifold ContDiff
open IsManifold OpenPartialHomeomorph

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {e : OpenPartialHomeomorph X H} {x : X}

/-- A smooth chart of the maximal atlas is differentiable, as is its inverse. -/
theorem mdifferentiable_of_mem_maximalAtlas' (he : e ∈ maximalAtlas I ∞ X) :
    e.MDifferentiable I I := by
  have he1 : e ∈ maximalAtlas I 1 X := maximalAtlas_subset_of_le (by exact_mod_cast le_top) he
  exact ⟨fun z hz => (mdifferentiableAt_of_mem_maximalAtlas he1 hz).mdifferentiableWithinAt,
    fun z hz => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hz).mdifferentiableWithinAt⟩

/-- An extended smooth chart of the maximal atlas is differentiable on its source, as a map into
the model space. -/
theorem mdifferentiableAt_extend (he : e ∈ maximalAtlas I ∞ X) (hx : x ∈ e.source) :
    MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) x := by
  rw [e.extend_coe]
  exact I.mdifferentiableAt.comp x ((mdifferentiable_of_mem_maximalAtlas' he).mdifferentiableAt hx)

/-- An extended smooth chart of the maximal atlas has injective derivative on its source. -/
theorem mfderiv_extend_injective (he : e ∈ maximalAtlas I ∞ X) (hx : x ∈ e.source) :
    Function.Injective (mfderiv I 𝓘(ℝ, E) (e.extend I) x) := by
  have hmd := mdifferentiable_of_mem_maximalAtlas' he
  rw [e.extend_coe, mfderiv_comp x I.mdifferentiableAt (hmd.mdifferentiableAt hx),
    I.hasMFDerivAt.mfderiv]
  exact fun a b hab => hmd.mfderiv_injective hx hab

end Chart

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

omit [IsManifold (𝓑 n) ∞ M] [IsManifold (𝓡 n) ∞ Y] in
/-- A smooth embedding from a boundaryless manifold into a manifold on the half-space model has
injective derivative at every point. -/
theorem mfderivInjective : MfderivInjective n M Y := by
  intro ι hι y
  obtain ⟨F, _, _, ⟨p⟩⟩ := hι.isImmersion.isImmersionAt y
  obtain ⟨A, hA⟩ := p.property
  set L : ModelE n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ F).comp (A.symm : ModelE n →L[ℝ] _)
  set g : M → EuclideanSpace ℝ (Fin n) := L ∘ p.codChart.extend (𝓑 n)
  have hL : ContMDiff 𝓘(ℝ, ModelE n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 L := L.contMDiff
  have hg : MDifferentiableAt (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (ι y) :=
    (hL.mdifferentiableAt one_ne_zero).comp (ι y)
      (mdifferentiableAt_extend p.codChart_mem_maximalAtlas p.mem_codChart_source)
  have hιd : MDifferentiableAt (𝓡 n) (𝓑 n) ι y :=
    hι.contMDiff.mdifferentiableAt (by simp)
  have heq : g ∘ ι =ᶠ[𝓝 y] p.domChart.extend (𝓡 n) := by
    filter_upwards [p.domChart.open_source.mem_nhds p.mem_domChart_source] with z hz
    have hmem : p.domChart.extend (𝓡 n) z ∈ (p.domChart.extend (𝓡 n)).target :=
      (p.domChart.extend (𝓡 n)).map_source (by simpa using hz)
    have := hA hmem
    simp only [Function.comp_apply] at this
    rw [(p.domChart.extend (𝓡 n)).left_inv (by simpa using hz)] at this
    simp only [g, L, Function.comp_apply, this, ContinuousLinearMap.comp_apply]
    simp
  have hd : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (g ∘ ι) y =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (p.domChart.extend (𝓡 n)) y :=
    heq.mfderiv_eq
  rw [mfderiv_comp y hg hιd] at hd
  intro v v' hvv
  apply mfderiv_extend_injective p.domChart_mem_maximalAtlas p.mem_domChart_source
  exact (DFunLike.congr_fun hd v).symm.trans
    ((congrArg (mfderiv (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (ι y)) hvv).trans
      (DFunLike.congr_fun hd v'))

end NormalSide
