/-
Charts in which an embedded threefold is a linear subspace.
-/
import Canon.Lemmas.BareCurves.Persistence.FlatCharts
import Canon.Lemmas.BareCurves.Position.Charts

/-!
# Charts in which an embedded threefold is a linear subspace

## Main definition

* `BareCurves.IsSliceChart`: such charts.

## Main result

* `BareCurves.exists_isSliceChart`: they exist at each point of the threefold.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X}

/-- In the chart `c`, followed by the linear map `L`, the threefold `i` is part of `ℝ³ × 0`. -/
structure IsSliceChart (i : M → X) (c : OpenPartialHomeomorph X E)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop where
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X
  snd_eq_zero : ∀ m, i m ∈ c.source → (L (c (i m))).2 = 0
  snd_threefoldDeriv : ∀ m, i m ∈ c.source → ∀ a,
    (L (coordinatesDeriv (E := E) c (i m) (threefoldDeriv i m a))).2 = 0
  exists_eq : ∀ m, i m ∈ c.source → ∀ e, (L e).2 = 0 →
    ∃ a, chartField c e (i m) = threefoldDeriv i m a

/-- An embedded threefold is a linear subspace in charts. -/
theorem exists_isSliceChart (hE : Module.finrank ℝ E = 6)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (m₀ : M) :
    ∃ c L, i m₀ ∈ c.source ∧ IsSliceChart (E := E) i c L := by
  let h := hi.isImmersion.isImmersionAt m₀
  obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3) × h.complement) :=
    h.equiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ h.complement :=
    .of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) h.complement) Prod.snd_surjective
  have h1 : Module.finrank ℝ h.complement = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h2 := h.equiv.toLinearEquiv.finrank_eq
    rw [hE, Module.finrank_prod, finrank_euclideanSpace_fin] at h2
    rw [finrank_euclideanSpace_fin]
    omega
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    h.equiv.symm.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr (.ofFinrankEq h1))
  have hL (e : E) : (L e).2 = 0 ↔ (h.equiv.symm e).2 = 0 :=
    (ContinuousLinearEquiv.ofFinrankEq h1).map_eq_zero_iff
  have hc := h.codChart_mem_maximalAtlas
  have hs (m) (hm : i m ∈ (h.codChart.restr O).source) : m ∈ h.domChart.source ∧
      i m ∈ h.codChart.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hO] at hm
    exact ⟨hOφ.le hm.2, hm.1⟩
  refine ⟨h.codChart.restr O, L, ?_, restr_mem_maximalAtlas _ hc hO, fun m hm => (hL _).2 ?_,
    fun m hm a => (hL _).2 ?_, fun m hm e he => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hO]
    exact ⟨h.mem_codChart_source, hOφ.ge h.mem_domChart_source⟩
  · rw [OpenPartialHomeomorph.restr_apply, codChart_apply h (hs m hm).1, h.equiv.symm_apply_apply]
  · rw [threefoldDeriv_eq_chartField h (hs m hm).1]
    have h2 := mfderiv_chartField hc (hs m hm).2 (h.equiv (mfderiv (𝓡 3) (𝓡 3) h.domChart m a, 0))
    exact (congrArg (fun e => (h.equiv.symm e).2) h2).trans (by rw [h.equiv.symm_apply_apply])
  · obtain ⟨a, ha⟩ := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
      h.domChart_mem_maximalAtlas).mfderiv_surjective (hs m hm).1 (h.equiv.symm e).1
    have h2 : h.equiv (mfderiv (𝓡 3) (𝓡 3) h.domChart m a, 0) = e :=
      h.equiv.symm.injective ((h.equiv.symm_apply_apply _).trans (Prod.ext ha ((hL e).1 he).symm))
    refine ⟨a, Eq.trans ?_ ((congrArg (chartField h.codChart · (i m)) h2.symm).trans
      (threefoldDeriv_eq_chartField h (hs m hm).1 a).symm)⟩
    have h3 {c : OpenPartialHomeomorph X E} (hx : i m ∈ c.source) :
        chartField (E := E) c e (i m) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (i m)) e :=
      congrArg (fun T : E →L[ℝ] E => T e)
        (mfderivWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source hx)))
    exact (h3 hm).trans (h3 (hs m hm).2).symm

end BareCurves
