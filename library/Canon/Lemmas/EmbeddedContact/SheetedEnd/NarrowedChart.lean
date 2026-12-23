/-
Fibred charts on smaller neighbourhoods of a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartExistence

/-!
# Smaller fibred charts

A fibred chart near a closed orbit is one on each smaller tube about the orbit, after a change of
the scale across it.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.narrowed`: the smaller chart.
* `EmbeddedContact.Ends.IsFibredChart.exists_narrowed`: charts in a neighbourhood of the orbit.
-/

open Filter Function Metric Set Topology
open FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {c : ℝ} {n : ℕ}

/-- The covers of the orbit are nondegenerate in smaller charts. -/
theorem IsNondegenerateTube.narrowed (h : IsNondegenerateTube n K) (hK : IsFibredTube K)
    (hc : c ≠ 0) : IsNondegenerateTube n (narrowed c K) := fun m hm hmn => by
  have h1 : normalTerm (pulledBack m (Ends.narrowed c K)) = normalTerm (pulledBack m K) := by
    funext θ
    rw [normalTerm_pulledBack (hK.narrowed hc).toIsTubeStructure, normalTerm_narrowed
      hK.contDiff hc, normalTerm_pulledBack hK.toIsTubeStructure]
  rw [h1]
  exact h m hm hmn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {C : Set M} {σ : ℤˣ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- **Smaller fibred charts.** -/
theorem IsFibredChart.narrowed (hΦ : IsFibredChart α X σ C K Φ) (hc : 0 < c) (hc1 : c ≤ 1) :
    IsFibredChart α X σ C (narrowed c K) (Φ ∘ narrow c) := by
  have hn {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) : ‖(narrow c p).2.2‖ < 1 := by
    rw [narrow_apply, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans_lt hp
  have hni : Injective (narrow c) := fun p q h => by
    rw [narrow_apply, narrow_apply, Prod.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (smul_right_injective ℂ hc.ne' h.2.2))
  have hd (p : ℝ × ℝ × ℂ) : chartDeriv (Φ ∘ narrow c) p =
      (chartDeriv Φ (narrow c p)).comp (narrow c) := by
    have h1 := hΦ.contMDiff.mdifferentiable (by simp) (narrow c p)
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · exact DFunLike.congr_fun (h1.fst.differentiableAt.hasFDerivAt.comp p
        (narrow c).hasFDerivAt).fderiv v
    · exact DFunLike.congr_fun (h1.snd.hasMFDerivAt.comp p (narrow c).hasMFDerivAt).mfderiv v
  refine ⟨hΦ.toIsFibredTube.narrowed hc.ne', hΦ.contMDiff.comp (narrow c).contDiff.contMDiff,
    fun p => ?_, ?_, fun p p' hp hp' h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := hΦ.map_add_one (narrow c p)
    simpa [narrow_apply] using h1
  · obtain ⟨γ, T, hγ, hC, h1, h2⟩ := hΦ.exists_isReebOrbit
    refine ⟨γ, T, hγ, hC, fun s t => ?_, fun a p => ?_⟩
    · simpa [narrow_apply] using h1 s t
    · simpa [narrow_apply] using h2 a (narrow c p)
  · obtain ⟨k, hk⟩ := hΦ.exists_eq_add _ _ (hn hp) (hn hp') h
    exact ⟨k, hni (hk.trans (by simp [narrow_apply]))⟩
  · rw [hd]
    exact (hΦ.injective_chartDeriv _ (hn hp)).comp hni
  · refine ContinuousLinearMap.ext fun v => ?_
    have h1 := DFunLike.congr_fun (hΦ.chartDeriv_comp _ (hn hp)) (narrow c v)
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [narrowed_apply, narrow_narrow_inv hc.ne']
    exact h1

/-- **Charts in a neighbourhood** of the orbit. -/
theorem IsFibredChart.exists_narrowed (hΦ : IsFibredChart α X σ C K Φ)
    (hn : ∀ n, IsNondegenerateTube n K) {U : Set M} (hU : U ∈ 𝓝ˢ C) :
    ∃ K' Φ', IsFibredChart α X σ C K' Φ' ∧ (∀ n, IsNondegenerateTube n K') ∧
      ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Φ' p).2 ∈ U := by
  obtain ⟨γ, T, hγ, rfl, h1, h2⟩ := hΦ.exists_isReebOrbit
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ θ : ℝ, (Φ (0, θ, z)).2 ∈ U := by
    refine eventually_forall_of_periodic (fun θ => ?_) fun z θ => ?_
    · have h4 : Continuous fun q : ℂ × ℝ => (Φ (0, q.2, q.1)).2 :=
        continuous_snd.comp (hΦ.contMDiff.continuous.comp (by fun_prop))
      refine h4.continuousAt.eventually_mem (mem_nhdsSet_iff_forall.1 hU _ ?_)
      simp only [h1]
      exact mem_range_self _
    · have h4 := hΦ.map_add_one (0, θ, z)
      simp only [Prod.mk_add_mk, add_zero] at h4
      exact congrArg (fun y => y.2 ∈ U) h4
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have hc : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨_, _, hΦ.narrowed hc (min_le_right _ _), fun n => (hn n).narrowed hΦ.toIsFibredTube
    hc.ne', fun p hp => ?_⟩
  have h5 : (Φ (narrow (min ε 1) p)).2 = (Φ (0, p.2.1, min ε 1 • p.2.2)).2 := by
    simpa [narrow_apply, raise] using congrArg Prod.snd (h2 p.1 (0, p.2.1, min ε 1 • p.2.2))
  rw [comp_apply, h5]
  refine h4 _ (mem_ball_zero_iff.2 ?_) _
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact (mul_lt_of_lt_one_right hc hp).trans_le (min_le_left _ _)

end EmbeddedContact.Ends
