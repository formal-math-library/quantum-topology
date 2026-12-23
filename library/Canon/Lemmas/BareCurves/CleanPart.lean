/-
Lemmas only: surfaces near a holomorphic curve are clean where the curve is.
-/
import Canon.Lemmas.BareCurves.AlongCharts
import Canon.Lemmas.BareCurves.HolomorphicCoordinate
import Canon.Lemmas.BareCurves.NearClean
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainHits

/-!
# Surfaces near a holomorphic curve

A holomorphic curve with boundary on a Lagrangian threefold leaves it at the boundary.  So the
surfaces near the curve are embedded and meet the threefold at their boundary only, in each closed
set where the curve does so.

## Main results

* `BareCurves.ne_edge_of_isLagrangianEmbedding`: the direction of the curve at the boundary.
* `BareCurves.eventually_injOn_and_mem_boundary`: the surfaces near the curve.
-/

open EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {u : BareMap (range i)}

/-- A holomorphic curve leaves the Lagrangian threefold at its boundary. -/
theorem ne_edge_of_isLagrangianEmbedding (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {p : u.carrier}
    (huJ : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))))
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier)
    (hui : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {m : M} (hm : i m = u.toFun p)
    (η : EuclideanSpace ℝ (Fin 3)) : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m η) ≠
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))) := by
  intro h0
  have hE : Module.finrank ℝ E = 6 := by rw [hi.2.1, finrank_euclideanSpace_fin]
  obtain ⟨e, hpe, he, -, heu, heJ, hei⟩ := exists_adapted_chart hE (hJ.comp_self _)
    ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
      hi.1.isEmbedding⟩ hc (fun m _ v w h => hi.1.injective_mfderiv m (by
        rw [h, eq_zero_of_isLagrangianEmbedding hσ hi m w v h.symm, map_zero, map_zero]))
      hu huJ hui u.mapsTo_boundary fun _ => hp
  have hed := ((he.contMDiffAt (e.open_source.mem_nhds hpe)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  set D := (show E →L[ℝ] ℂ × (Fin 2 → ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) e (u.toFun p))
  -- the derivative of the curve in the coordinates
  obtain ⟨T, hT, hT'⟩ := exists_hasMFDerivAt_toComplex p
  let ℓ : ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (.fst ℝ ℂ (Fin 2 → ℂ))
  have h1 : D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) = (1, 0) := by
    have h2 := hed.comp p (hu.mdifferentiable (by simp) p).hasMFDerivAt
    set c := toComplex (chartAt (EuclideanHalfSpace 2) p p)
    have h3 : HasFDerivAt (fun z : ℂ => (z - c, (0 : Fin 2 → ℂ)))
        ((ContinuousLinearMap.id ℝ ℂ).prod 0) c :=
      ((hasFDerivAt_id c).sub_const c).prodMk (hasFDerivAt_const _ _)
    have h4 := (HasMFDerivAt.comp (g := fun z : ℂ => (z - c, (0 : Fin 2 → ℂ))) p h3.hasMFDerivAt
      hT').congr_of_eventuallyEq (f₁ := e ∘ u.toFun) heu
    have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × (Fin 2 → ℂ) =>
      L (EuclideanSpace.single 1 (1 : ℝ))) (hasMFDerivAt_unique h2 h4)
    exact h5.trans (Prod.ext hT rfl)
  have h2 : ℓ (D (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)))) = 1 := by
    have h3 := (congrArg D huJ).trans (heJ _)
    refine (congrArg ℓ (h3.trans (congrArg (Complex.I • ·) h1))).trans ?_
    simp [ℓ]
  have h3 : ℓ (D (mfderiv (𝓡 3) 𝓘(ℝ, E) i m η)) = 0 := by
    have h4 : (fun m' => ℓ (e (i m'))) =ᶠ[𝓝 m] fun _ => 0 := by
      filter_upwards [hi.1.contMDiff.continuous.continuousAt.eventually_mem
        (e.open_source.mem_nhds (hm ▸ hpe))] with m' hm'
      have h5 := congrArg (fun z : ℂ × (Fin 2 → ℂ) => z.1) ((hei _ hm').1 ⟨m', rfl⟩).2
      exact Complex.conj_eq_iff_im.1 h5
    have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) e (i m) D := by
      rw [hm]
      exact hed
    have h6 := ℓ.hasMFDerivAt.comp m (h5.comp m
      (hi.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L η)
      (hasMFDerivAt_unique h6 ((hasMFDerivAt_const 0 m).congr_of_eventuallyEq h4))
  exact zero_ne_one (h3.symm.trans ((congrArg (fun v => ℓ (D v)) h0).trans h2))

/-- Surfaces near an immersed surface that is holomorphic at the boundary are immersed, and they are
clean in a closed set where this surface is. -/
theorem eventually_injOn_and_mem_boundary [T2Space X] (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (huJ : ∀ p ∈ (𝓡∂ 2).boundary u.carrier,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)) =
        J (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))))
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {K : Set u.carrier}
    (hK : IsClosed K) (h1 : InjOn u.toFun K)
    (h2 : ∀ p ∈ K, u.toFun p ∈ range i → p ∈ (𝓡∂ 2).boundary u.carrier) :
    ∀ᶠ w in nearTangent E u.toFun, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w →
      MapsTo w ((𝓡∂ 2).boundary u.carrier) (range i) → InjOn w K ∧
        (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w p)) ∧
          ∀ p ∈ K, w p ∈ range i → p ∈ (𝓡∂ 2).boundary u.carrier := by
  have h3 := eventually_injOn_and_forall_mem_boundary (l := nearTangent E u.toFun ⊓
      𝓟 {w | ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧ MapsTo w ((𝓡∂ 2).boundary u.carrier) (range i)})
    (f' := id) ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
      hi.1.isEmbedding⟩ hc ((tendsto_nearTangent_iff hu).1 inf_le_left)
    (eventually_inf_principal.2 (.of_forall fun w hw => hw)) hu u.mapsTo_boundary hu'
    (fun p hp m hm η => ne_edge_of_isLagrangianEmbedding hi hc hJ hσ hu (huJ p hp) hp (hu' p) hm η)
    hK (fun p hp q hq hpq he => absurd (h1 hp hq he) hpq) fun p hp hpi he => ?_
  · exact (eventually_inf_principal.1 h3).mono fun w hw hws hwb => hw ⟨hws, hwb⟩
  · rw [← (𝓡∂ 2).compl_boundary] at hpi
    exact absurd (h2 p hp he) hpi

end BareCurves
