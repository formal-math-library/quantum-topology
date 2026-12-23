/-
Coordinates of a manifold around a submanifold, from the normal form of an immersion.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.NormalChart
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Coordinates around a submanifold

An immersion of manifolds without boundary is, in suitable charts, the inclusion of a linear
subspace.  So there are coordinates of the manifold around the submanifold.

## Main result

* `Manifold.exists_isNormalAt`: the submanifold is their zero section.
-/

open Set Filter ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  [K.Boundaryless] {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {d : ℕ} {ι : Y → X} {y : Y}

/-- A chart, with values in the vector space. -/
def vectorChart (I : ModelWithCorners ℝ E H) [I.Boundaryless] (e : OpenPartialHomeomorph X H) :
    OpenPartialHomeomorph X E :=
  e ≫ₕ I.toHomeomorph.toOpenPartialHomeomorph

theorem contMDiffOn_vectorChart {e : OpenPartialHomeomorph X H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ X) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (vectorChart I e) (vectorChart I e).source :=
  I.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)

theorem contMDiffOn_vectorChart_symm {e : OpenPartialHomeomorph X H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ X) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (vectorChart I e).symm (vectorChart I e).target :=
  (contMDiffOn_symm_of_mem_maximalAtlas he).comp (I.contMDiffOn_symm.mono fun x _ =>
    I.range_eq_univ ▸ mem_univ x) fun _ hx => hx.2

/-- **Coordinates around a submanifold** exist. -/
theorem exists_isNormalAt_of_complement (h : IsImmersionAtOfComplement (𝔼 d) K I ∞ ι y) :
    ∃ Φ : Y × 𝔼 d → X, IsNormalAt I K ι Φ y := by
  let c := vectorChart I h.codChart
  let b := vectorChart K h.domChart
  let σ : OpenPartialHomeomorph (Y × 𝔼 d) X :=
    b.prod (.refl (𝔼 d)) ≫ₕ h.equiv.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c.symm
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source :=
    contMDiffOn_vectorChart h.codChart_mem_maximalAtlas
  have hc' := contMDiffOn_vectorChart_symm h.codChart_mem_maximalAtlas
  have hb := contMDiffOn_vectorChart h.domChart_mem_maximalAtlas
  have hb' := contMDiffOn_vectorChart_symm h.domChart_mem_maximalAtlas
  have hσ : ContMDiffOn (normalModel K d) I ∞ σ σ.source := by
    refine hc'.comp (h.equiv.contDiff.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk_space
      (hb.comp contMDiffOn_fst ?_) contMDiffOn_snd)) ?_
    · exact fun p hp => hp.1.1
    · exact fun p hp => hp.2.2
  have hσ' : ContMDiffOn I (normalModel K d) ∞ σ.symm σ.target := by
    have h1 : ContMDiffOn I 𝓘(ℝ, F × 𝔼 d) ∞ (fun x => h.equiv.symm (c x)) c.source :=
      h.equiv.symm.contDiff.contMDiff.comp_contMDiffOn hc
    have h2 : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x => (h.equiv.symm (c x)).1) σ.target :=
      contDiff_fst.contMDiff.comp_contMDiffOn (h1.mono fun x hx => hx.1.1)
    have h3 : ContMDiffOn I 𝓘(ℝ, 𝔼 d) ∞ (fun x => (h.equiv.symm (c x)).2) σ.target :=
      contDiff_snd.contMDiff.comp_contMDiffOn (h1.mono fun x hx => hx.1.1)
    exact (hb'.comp h2 fun x hx => hx.2.1).prodMk h3
  have h0 : ∀ z ∈ h.domChart.source, h.equiv (b z, 0) = c (ι z) := fun z hz => by
    have hz' : z ∈ (h.domChart.extend K).source := by rwa [h.domChart.extend_source]
    have h1 := h.writtenInCharts ((h.domChart.extend K).map_source hz')
    simp only [Function.comp_apply, (h.domChart.extend K).left_inv hz'] at h1
    exact h1.symm
  have hs : ∀ z ∈ h.domChart.source, ι z ∈ c.source := fun z hz =>
    ⟨h.source_subset_preimage_source hz, mem_univ _⟩
  have hσ₀ : ∀ z, σ (z, 0) = c.symm (h.equiv (b z, 0)) := fun _ => rfl
  refine ⟨σ, isLocalDiffeomorphAt_of_symm_contMDiffOn σ hσ hσ' ?_, ?_⟩
  · have h1 : h.equiv (b y, 0) ∈ c.target :=
      h0 y h.mem_domChart_source ▸ c.map_source (hs y h.mem_domChart_source)
    exact ⟨⟨⟨h.mem_domChart_source, mem_univ _⟩, mem_univ _⟩, mem_univ _, h1⟩
  · filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with z hz
    rw [hσ₀, h0 z hz, c.left_inv (hs z hz)]

/-- **Coordinates around a submanifold** of codimension `d` exist. -/
theorem exists_isNormalAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : IsImmersionAt K I ∞ ι y) (hd : Module.finrank ℝ E = Module.finrank ℝ F + d) :
    ∃ Φ : Y × 𝔼 d → X, IsNormalAt I K ι Φ y := by
  have hc := h.isImmersionAtOfComplement_complement
  have h1 : FiniteDimensional ℝ (F × h.complement) := hc.equiv.symm.toLinearEquiv.finiteDimensional
  have h2 : FiniteDimensional ℝ h.complement :=
    .of_injective (LinearMap.inr ℝ F h.complement) LinearMap.inr_injective
  have h3 := hc.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, hd, Nat.add_left_cancel_iff] at h3
  exact exists_isNormalAt_of_complement (hc.trans_F (.ofFinrankEq (by simpa using h3)))

end Manifold

end
