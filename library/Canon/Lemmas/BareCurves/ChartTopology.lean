/-
The curves of a chart depend continuously on the parameters in the topology of bare maps.
-/
import Canon.Lemmas.BareCurves.Slice.Moved
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.NearCurves

/-!
# Charts and the topology of maps

The complex structures of the domains of the curves of a chart depend smoothly on the parameters.
Small changes of them can be moved into small discs, so that nearby curves are near as bare maps.

## Main results

* `BareCurves.IsChart.exists_forall_eventually_exists_diffeomorph`
* `BareCurves.IsChart.exists_tendsto`
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {T : Type}
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

private theorem surfaceDeriv_trans {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanHalfSpace 2) U] (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T)
    (e' : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U) (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    surfaceDeriv (e.trans e') p b = surfaceDeriv e' (e p) (surfaceDeriv e p b) :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => L b)
    (mfderiv_comp p (e'.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) p))

end Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : BareMap (range i)}
  {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} (h : IsChart i u J' r y v θ) {z : V}
  (hz : z ∈ ball 0 r)

include h hz

/-- The complex structures of the domains of the curves of a chart, on one of these domains. -/
theorem IsChart.exists_isSurfaceFamily :
    ∃ j : V → (v z).carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSurfaceFamily j ∧ ∀ᶠ f in 𝓝 0, ∀ q b,
        surfaceDeriv ((θ z).symm.trans (θ (z + f))) q (j f q b) =
          turn (surfaceDeriv ((θ z).symm.trans (θ (z + f))) q b) := by
  obtain ⟨j, hj, hjθ⟩ := h.exists_surface
  have hO : (z + ·) ⁻¹' ball (0 : V) r ∈ 𝓝 (0 : V) :=
    (by fun_prop : Continuous fun f : V => z + f).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_ball.mem_nhds hz)
  have hD (q) (b : EuclideanSpace ℝ (Fin 2)) : surfaceDeriv (θ z).symm q
      (surfaceDeriv (θ z) ((θ z).symm q) b) = b := by
    have h1 := surfaceDeriv_symm_apply (θ z) ((θ z).symm q) b
    rwa [(θ z).apply_symm_apply] at h1
  refine ⟨fun f q => (surfaceDeriv (θ z) ((θ z).symm q)).comp
    ((j (z + f) ((θ z).symm q)).comp (surfaceDeriv (θ z).symm q)), ⟨fun q => ?_, _, hO,
      fun f hf q b => ?_, ?_⟩, ?_⟩
  · ext1 b
    simp only [add_zero, ContinuousLinearMap.comp_apply]
    exact (hjθ z hz _ _).trans (congrArg turn (surfaceDeriv_apply_symm (θ z) q b))
  · simp only [ContinuousLinearMap.comp_apply, hD]
    have h1 (b) : j (z + f) ((θ z).symm q) (j (z + f) ((θ z).symm q) b) = -b := by
      refine ((θ (z + f)).mfderivToContinuousLinearEquiv (by simp) ((θ z).symm q)).injective ?_
      exact (hjθ _ hf _ _).trans ((congrArg turn (hjθ _ hf _ b)).trans
        ((turn_turn _).trans (map_neg _ _).symm))
    rw [h1, map_neg, surfaceDeriv_apply_symm]
  · have h1 : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) ∞
        (fun x : V × TangentBundle (𝓡∂ 2) (v z).carrier =>
          (z + x.1, tangentMap (𝓡∂ 2) (𝓡∂ 2) (θ z).symm x.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk
        (((θ z).symm.contMDiff.contMDiff_tangentMap le_rfl).comp contMDiff_snd)
    refine (((θ z).contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn (hj.comp h1.contMDiffOn
      fun x hx => ⟨hx.1, mem_univ _⟩)).congr fun x _ => ?_
    exact congrArg (fun q => (⟨q, surfaceDeriv (θ z) ((θ z).symm x.2.1) (j (z + x.1)
      ((θ z).symm x.2.1) (surfaceDeriv (θ z).symm x.2.1 x.2.2))⟩ :
        TangentBundle (𝓡∂ 2) (v z).carrier)) ((θ z).apply_symm_apply x.2.1).symm
  · filter_upwards [hO] with f hf q b
    rw [surfaceDeriv_trans, surfaceDeriv_trans, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hD]
    exact hjθ _ hf _ _

/-- **The curves of a chart are near each other**: their domains differ in small discs only, up to
diffeomorphisms near the identity. -/
theorem IsChart.exists_forall_eventually_exists_diffeomorph [CompleteSpace V] :
    ∃ A : Finset (v z).carrier, ∀ B ∈ (v z).exactApproach A, ∀ D ∈ 𝓝ˢ (diagonal (v z).carrier),
      ∀ᶠ z' in 𝓝 z, ∃ ψ : (v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z').carrier, ⟨v z', ψ⟩ ∈ B ∧
        ∀ p, (p, θ z ((θ z').symm (ψ p))) ∈ D := by
  obtain ⟨j, hj, hjv⟩ := h.exists_isSurfaceFamily hz
  obtain ⟨A, hA⟩ := exists_finset_forall_eventually_exists_diffeomorph hj
  refine ⟨A, fun B hB D₀ hD₀ => ?_⟩
  obtain ⟨⟨W, Γ⟩, ⟨⟨hW, hAW⟩, hΓ, huΓ⟩, hWB⟩ := (hasBasis_approach (v z) A).mem_iff.1 hB
  obtain ⟨W', hW', hAW', hWW', -⟩ := exists_open_between_and_isCompact_closure
    A.finite_toSet.isCompact hW hAW
  let e (f : V) := (θ z).symm.trans (θ (z + f))
  -- the graphs of the curves are close to that of `v z`
  have h1 : ∀ᶠ x : V × (v z).carrier × (v z).carrier in 𝓝 0 ×ˢ 𝓝ˢ (diagonal (v z).carrier),
      (x.2.1, (v (z + x.1)).toFun (e x.1 x.2.2)) ∈ Γ := by
    refine isClosed_diagonal.isCompact.mem_prod_nhdsSet_of_forall ?_
    rintro ⟨p, q⟩ (rfl : p = q)
    rw [← nhds_prod_eq]
    let G (x : V × u.carrier) : X := (v x.1).toFun (θ x.1 x.2)
    have h2 : G (z + 0, (θ z).symm p) = (v z).toFun p := by
      rw [add_zero]
      exact congrArg (v z).toFun ((θ z).apply_symm_apply p)
    have h3 : ContinuousAt G (z + 0, (θ z).symm p) := by
      rw [add_zero]
      exact (h.contMDiffOn.contMDiffAt
        (prod_mem_nhds (isOpen_ball.mem_nhds hz) univ_mem)).continuousAt
    have h4 : ContinuousAt (fun x : V × (v z).carrier × (v z).carrier =>
        (z + x.1, (θ z).symm x.2.2)) (0, p, p) :=
      (continuousAt_const.add continuousAt_fst).prodMk
        ((θ z).symm.continuous.comp (continuous_snd.comp continuous_snd)).continuousAt
    have h5 : ContinuousAt (fun x : V × (v z).carrier × (v z).carrier =>
        (x.2.1, G (z + x.1, (θ z).symm x.2.2))) (0, p, p) :=
      (continuousAt_fst.comp continuousAt_snd).prodMk (ContinuousAt.comp (g := G) h3 h4)
    exact h5.preimage_mem_nhds (hΓ.mem_nhds (h2 ▸ huΓ p))
  obtain ⟨N, hN, D, hD, hND⟩ := mem_prod_iff.1 h1
  rw [← map_add_left_nhds_zero z, eventually_map]
  filter_upwards [hA W' hW' hAW' _ (inter_mem hD₀ hD), hjv, hN] with f ⟨g, hg, hg'⟩ h4 h5
  let ψ := g.trans (e f)
  have h7 (p) : (p, (v (z + f)).toFun (ψ p)) ∈ Γ := hND (mk_mem_prod h5 (hg p).2)
  refine ⟨ψ, hWB ⟨⟨⟨(closure W')ᶜ, isClosed_closure.isOpen_compl⟩,
    compl_subset_compl.2 hWW', ψ.toHomeomorph.isOpenEmbedding.comp
      isClosed_closure.isOpen_compl.isOpenEmbedding_subtypeVal,
    isHolomorphic_coe (ψ.continuous.comp continuous_subtype_val) fun p hp hpi =>
      ⟨(BorderedRiemannSurface.apply_mem_interior_iff ψ p).2 hpi,
        ψ.mdifferentiable (by simp) p, fun a => ?_⟩⟩, fun p _ => h7 p, fun p hp => ?_⟩, fun p => ?_⟩
  · exact (surfaceDeriv_trans g (e f) p (turn a)).trans
      ((congrArg _ (hg' p (fun h => hp (subset_closure h)) a)).trans ((h4 _ _).trans
        (congrArg turn (surfaceDeriv_trans g (e f) p a).symm)))
  · refine ⟨ψ.symm p, by_contra fun h => hp ⟨_, h, ψ.apply_symm_apply p⟩, ?_⟩
    have h8 := h7 (ψ.symm p)
    rwa [ψ.apply_symm_apply] at h8
  · have h8 := (hg p).1
    rw [← (θ z).apply_symm_apply (g p), ← (θ (z + f)).symm_apply_apply ((θ z).symm (g p))] at h8
    exact h8

/-- **The curves of a chart** depend continuously on the parameters, as bare maps. -/
theorem IsChart.exists_tendsto [CompleteSpace V] {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : EndoField E X} (hv : ∀ᶠ z' in 𝓝 z, IsNearlyHolomorphic σ J (v z')) :
    ∃ Q : Finset (v z).carrier, Tendsto v (𝓝 z) ((nearly σ J (v z) Q).map Sigma.fst) := by
  obtain ⟨A, hA⟩ := h.exists_forall_eventually_exists_diffeomorph hz
  refine ⟨A, fun T hT => ?_⟩
  show ∀ᶠ z' in 𝓝 z, v z' ∈ T
  filter_upwards [hA _ (mem_inf_principal.1 (mem_map.1 hT)) univ univ_mem, hv]
    with z' ⟨ψ, hψ, _⟩ h'
  exact hψ h'

end BareCurves
