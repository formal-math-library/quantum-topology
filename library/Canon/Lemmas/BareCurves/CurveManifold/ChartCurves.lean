/-
The curves of a chart near one of them.
-/
import Canon.Lemmas.BareCurves.ChartTopology
import Canon.Lemmas.BareCurves.CurveCount.Near
import Canon.Lemmas.BareCurves.Regluing.Maps
import Canon.Lemmas.BareCurves.Value.SplitValue

/-!
# Charts and nearby curves

Let the almost complex structure depend on parameters.  The holomorphic curves near a clean curve of
a chart belong to the chart, and a small chart at an embedded curve contains no curve twice.

## Main results

* `BareCurves.IsChart.of_le`: smaller charts.
* `BareCurves.IsChart.eventually_exists_of_approach`: the curves near a clean curve of a chart.
* `BareCurves.IsChart.eventually_eq`: charts at embedded curves are injective.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- The holomorphic maps near a given one are nearly holomorphic. -/
theorem IsSmoothFamily.eventually_isNearlyHolomorphic [FiniteDimensional ℝ E]
    {J' : P → EndoField E X} {c : P} (hJ : IsSmoothFamily J' c) (hσ : σ.IsTamed (J' c)) {L : Set X}
    (u : BareMap L) (A : Finset u.carrier) :
    ∀ᶠ q in 𝓝 c ×ˢ u.exactApproach A, q.2.1.IsHolomorphic (fun _ => J' q.1) →
      IsNearlyHolomorphic σ (J' c) q.2.1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K, hK, huK⟩ := exists_compact_superset (isCompact_range u.continuous_toFun)
  obtain ⟨ε, hε, h1⟩ := exists_isNearlyHolomorphic_of_isWithin hJ.isAlmostComplexStructure hσ L hK
  have h2 : ∀ᶠ q in 𝓝 c ×ˢ u.exactApproach A, ∀ y, q.2.1.toFun y ∈ K :=
    eventually_forall_approach (R := fun q : P × X => q.2 ∈ K) (fun p => continuous_snd.continuousAt
      (mem_interior_iff_mem_nhds.1 (huK (mem_range_self p)))) A
  filter_upwards [tendsto_fst.eventually (hJ.eventually_isWithin hσ hK hε), h2] with q h3 h4 hq
  exact h1 q.2.1 _ (fun p => h3 _ (h4 p)) hq h4

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : BareMap (range i)} {r : ℝ} {y : V → P}
  {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- A smaller chart. -/
theorem IsChart.of_le {J' : P → u.carrier → EndoField E X} (h : IsChart i u J' r y v θ) {r' : ℝ}
    (hr' : 0 < r') (hr : r' ≤ r) : IsChart i u J' r' y v θ := by
  have hb : ball (0 : V) r' ⊆ ball 0 r := ball_subset_ball hr
  obtain ⟨j, hj, hj'⟩ := h.exists_surface
  obtain ⟨D, hD, h1⟩ := h.exists_unique
  obtain ⟨D₂, hD₂, h2⟩ := h.comp_eq
  exact ⟨hr', h.apply_zero, h.contDiffOn.mono hb, h.contMDiffOn.mono (prod_mono_left hb),
    ⟨j, hj.mono (prod_mono_left hb), fun z hz => hj' z (hb hz)⟩, fun z hz =>
      h.isSheetFamily z (hb hz), fun z hz => h.isHolomorphic z (hb hz), fun z hz =>
      h.isOntoFor z (hb hz), fun z hz => h.existsUnique_tangent z (hb hz), ⟨D, hD,
      fun D' hD' z hz O hO A => (h1 D' hD' z (hb hz) O hO A).mono fun q hq θ' hθ hq' =>
        let ⟨z', hz', hzR, hu⟩ := hq θ' hθ hq'
        ⟨z', hz', hzR, fun w hw => hu w (hb hw)⟩⟩,
    ⟨D₂, hD₂, fun z hz z' hz' => h2 z (hb hz) z' (hb hz')⟩⟩

variable [T2Space X] {J' : P → EndoField E X} (h : IsChart i u (fun e _ => J' e) r y v θ)
include h

/-- **The holomorphic curves near a clean curve of a chart** are in the chart. -/
theorem IsChart.eventually_exists_of_approach [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {w : X → F}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w) (hc : IsClosed (range i)) {z : V}
    (hz : z ∈ ball 0 r) (hJ : IsSmoothFamily J' (y z)) (hσ : σ.IsTamed (J' (y z)))
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hv : IsClean E (v z)) {O : Set V} (hO : O ∈ 𝓝 z)
    (A : Finset (v z).carrier) : ∀ᶠ q in 𝓝 (y z) ×ˢ (v z).exactApproach A,
      q.2.1.IsHolomorphic (fun _ => J' q.1) → ∃ z' ∈ O, y z' = q.1 ∧ q.2.1.IsIsomorphic (v z') := by
  obtain ⟨D, hD, h1⟩ := h.exists_unique
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_prod_iff.1 (h1 D hD z hz O hO A)
  have h2 := eventually_inf_principal.1 (eventually_nearly_exists_diffeomorph hw
    hJ.isAlmostComplexStructure hσ hi hc (v z) A isOpen_univ (subset_univ _) hB)
  filter_upwards [prod_mem_prod hN h2, hJ.eventually_isNearlyHolomorphic hσ (v z) A,
    eventually_nonempty_diffeomorph hi hJ hσ A hc (h.isHolomorphic z hz) hv] with q hq h3 h4 hol
  obtain ⟨e⟩ := h4 hol
  obtain ⟨ψ, -, hψ⟩ := hq.2 (h3 hol) (eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).le
  obtain ⟨z', hz', ⟨hyz, e', he', hez, -⟩, -⟩ := hNB (a := (q.1, ⟨q.2.1, ψ⟩)) ⟨hq.1, hψ⟩ ψ rfl hol
  exact ⟨z', hz', hyz, .symm ⟨e', he', hez⟩⟩

/-- **Charts at embedded curves are injective** near the curve. -/
theorem IsChart.eventually_eq [CompleteSpace V] (hu : Injective u.toFun) :
    ∀ᶠ x in 𝓝 (0 : V) ×ˢ 𝓝 (0 : V), y x.1 = y x.2 → (v x.1).IsIsomorphic (v x.2) → x.1 = x.2 := by
  have h0 := mem_ball_self (x := (0 : V)) h.pos
  obtain ⟨D, hD, h1⟩ := h.exists_unique
  obtain ⟨A, hA⟩ := h.exists_forall_eventually_exists_diffeomorph h0
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_prod_iff.1 (h1 D hD 0 h0 univ univ_mem A)
  obtain ⟨D', hD', hDD⟩ : ∃ D' ∈ 𝓝ˢ (diagonal u.carrier), ∀ p q s, (p, q) ∈ D' → (q, s) ∈ D' →
      (p, s) ∈ D := by
    let := uniformSpaceOfCompactR1 (γ := u.carrier)
    obtain ⟨t, ht, hc⟩ := comp_mem_uniformity_sets (show D ∈ uniformity u.carrier from hD)
    exact ⟨t, ht, fun p q s h h' => hc ⟨q, h, h'⟩⟩
  -- isomorphic curves have nearly the same parametrisation
  have h2 : ∀ᶠ x in 𝓝 (0 : V) ×ˢ 𝓝 (0 : V), ∀ p q, (v x.1).toFun (θ x.1 p) =
      (v x.2).toFun (θ x.2 q) → (p, q) ∈ D' := by
    have h2 : ∀ᶠ x in (𝓝 (0 : V) ×ˢ 𝓝 (0 : V)) ×ˢ 𝓟 (interior D')ᶜ,
        (v x.1.1).toFun (θ x.1.1 x.2.1) ≠ (v x.1.2).toFun (θ x.1.2 x.2.2) := by
      refine (Filter.prod_mono le_rfl principal_le_nhdsSet) <|
        isOpen_interior.isClosed_compl.isCompact.mem_prod_nhdsSet_of_forall fun q hq => ?_
      let F (x : V × u.carrier) : X := (v x.1).toFun (θ x.1 x.2)
      have h3 (p) : ContinuousAt F (0, p) :=
        (h.contMDiffOn.contMDiffAt (prod_mem_nhds (ball_mem_nhds 0 h.pos) univ_mem)).continuousAt
      have h4 : ContinuousAt (fun x : (V × V) × u.carrier × u.carrier => F (x.1.1, x.2.1))
          ((0, 0), q) := ContinuousAt.comp (g := F) (h3 q.1) (by fun_prop)
      have h5 : ContinuousAt (fun x : (V × V) × u.carrier × u.carrier => F (x.1.2, x.2.2))
          ((0, 0), q) := ContinuousAt.comp (g := F) (h3 q.2) (by fun_prop)
      rw [← nhds_prod_eq, ← nhds_prod_eq]
      refine (h4.prodMk h5).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
        fun h6 => hq (subset_interior_iff_mem_nhdsSet.2 hD' (hu ?_)))
      rw [← h.apply_zero.2.2]
      exact h6
    exact (eventually_prod_principal_iff.1 h2).mono fun x hx p q hpq =>
      interior_subset (not_not.1 fun h => hx (p, q) h hpq)
  have h3 : {x : (v 0).carrier × (v 0).carrier | ((θ 0).symm x.2, (θ 0).symm x.1) ∈ D'} ∈
      𝓝ˢ (diagonal (v 0).carrier) :=
    Continuous.tendsto_nhdsSet (f := fun x : (v 0).carrier × (v 0).carrier =>
      ((θ 0).symm x.2, (θ 0).symm x.1)) (((θ 0).symm.continuous.comp continuous_snd).prodMk
        ((θ 0).symm.continuous.comp continuous_fst)) (fun x hx => congrArg (θ 0).symm hx.symm) hD'
  filter_upwards [h2, tendsto_snd.eventually (hA B hB _ h3), tendsto_snd.eventually
    ((h.contDiffOn.contDiffAt (ball_mem_nhds 0 h.pos)).continuousAt.preimage_mem_nhds hN),
    prod_mem_prod (ball_mem_nhds (0 : V) h.pos) (ball_mem_nhds (0 : V) h.pos)]
    with x h4 ⟨ψ, hψ, h5⟩ h6 h7 h8 ⟨e, he, hev⟩
  obtain ⟨z, -, -, hz⟩ := hNB (a := (y x.2, ⟨v x.2, ψ⟩)) ⟨h6, hψ⟩ ψ rfl (h.isHolomorphic x.2 h7.2)
  have h9 (q : u.carrier) : (q, (θ 0).symm (ψ.symm (θ x.2 q))) ∈ D' := by
    have h10 := h5 (ψ.symm (θ x.2 q))
    simp only [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply] at h10
    exact h10
  refine (hz x.1 h7.1 ⟨h8, e, he, hev, fun p => hDD _ _ _ (h4 p ((θ x.2).symm (e (θ x.1 p))) ?_)
    ?_⟩).trans (hz x.2 h7.2 ⟨rfl, .refl _ _ _, ?_, rfl, fun p => hDD _ _ _ (subset_of_mem_nhdsSet
      hD' (mem_diagonal p)) (h9 p)⟩).symm
  · rw [(θ x.2).apply_symm_apply, ← hev]
    rfl
  · have h10 := h9 ((θ x.2).symm (e (θ x.1 p)))
    rwa [(θ x.2).apply_symm_apply] at h10
  · exact BorderedRiemannSurface.isBiholomorphism_refl

end BareCurves
