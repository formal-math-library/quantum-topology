/-
Isolated solutions of equations in which the almost complex structure depends on the curve.
-/
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.Regluing.Maps

/-!
# Isolated solutions

The solutions near a curve, for structures with finitely many parameters, are in its chart.  So a
curve is the only solution near itself if it is the only one in the chart, also for equations in
which the parameter is a function of the curve.

## Main results

* `BareCurves.IsChart.eventually_exists_eq`: the solutions near a curve are in its chart.
* `BareCurves.IsChart.eventually_isIsomorphic`: isolated curves of the chart are isolated solutions.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {P V F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {u : BareMap (range i)}
  {J' : P → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} {w : X → F} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {Q : Finset u.carrier} (h : IsChart i u (fun e _ => J' e) r y v θ)
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w) (hJ : IsAlmostComplexStructure J)
  (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))

include h hw hJ hσ hi hc

/-- **The solutions near a curve are in its chart**, up to isomorphism. -/
theorem IsChart.eventually_exists_eq {O : Set V} (hO : O ∈ 𝓝 0) : ∀ᶠ q in 𝓝 0 ×ˢ nearly σ J u Q,
    eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
      q.2.1.IsHolomorphic (fun _ => J' q.1) → ∃ z ∈ O, y z = q.1 ∧ (v z).IsIsomorphic q.2.1 := by
  obtain ⟨hy, he, heu⟩ := h.apply_zero
  obtain ⟨D, hD, h'⟩ := h.exists_unique
  have h1 := ((hy ▸ tendsto_id (x := 𝓝 (0 : P))).prodMap
    (BareMap.tendsto_exactApproach he heu Q)).eventually
      (h' D hD 0 (mem_ball_self h.pos) O hO (Q.map (θ 0).toEquiv.toEmbedding))
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_prod_iff.1 h1
  rw [hy] at hN
  filter_upwards [prod_mem_prod hN (eventually_nearly_exists_diffeomorph hw hJ hσ hi hc u Q
    isOpen_univ (subset_univ _) hB)] with q hq hχ hqJ
  obtain ⟨ψ, -, hψ⟩ := hq.2 hχ
  obtain ⟨z, hz, ⟨hyz, e, he, hez, -⟩, -⟩ := hNB (a := (q.1, ⟨q.2.1, ψ⟩)) ⟨hq.1, hψ⟩
    ((θ 0).symm.trans ψ) rfl hqJ
  exact ⟨z, hz, hyz, e, he, hez⟩

/-- **Isolated solutions.** If `u` is the only curve of the chart that solves an equation in which
the parameter is a function `Y` of the curve, then `u` is the only solution near `u`. -/
theorem IsChart.eventually_isIsomorphic {T : Type*} {l : Filter T} {Y : T → BareMap (range i) → P}
    (hY : Tendsto (fun q => Y q.1 q.2.1) (l ×ˢ nearly σ J u Q) (𝓝 0))
    (hY' : ∀ t v v', IsNearlyHolomorphic σ J v → v.IsIsomorphic v' → Y t v = Y t v')
    (hy : ∀ᶠ x in l ×ˢ 𝓝 (0 : V), y x.2 = Y x.1 (v x.2) → u.IsIsomorphic (v x.2)) :
    ∀ᶠ q in l ×ˢ nearly σ J u Q,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
        q.2.1.IsHolomorphic (fun _ => J' (Y q.1 q.2.1)) → u.IsIsomorphic q.2.1 := by
  obtain ⟨N, hN, O, hO, hNO⟩ := mem_prod_iff.1 hy
  filter_upwards [(hY.prodMk tendsto_snd).eventually (h.eventually_exists_eq hw hJ hσ hi hc hO),
    prod_mem_prod hN (mem_inf_of_right (mem_principal_self _))] with q hq hqN hχ hqJ
  obtain ⟨z, hz, hyz, e, he, hez⟩ := hq hχ hqJ
  have h1 : q.2.1.IsIsomorphic (v z) := ⟨e.symm, he.symm, by
    rw [← hez]
    exact funext fun p => congrArg q.2.1.toFun (e.apply_symm_apply p)⟩
  obtain ⟨e', he', hez'⟩ := hNO (a := (q.1, z)) ⟨hqN.1, hz⟩ (hyz.trans (hY' _ _ _ hqN.2 h1))
  exact ⟨e'.trans e, he'.trans he, by
    rw [← hez', ← hez]
    rfl⟩

end BareCurves
