/-
Maps that converge with their first derivatives, in charts.
-/
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.Unique.Limits
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Maps that converge with their differentials, in charts

Maps of a bordered surface that converge with their differentials converge in charts with their
first derivatives, and conversely.

## Main results

* `BareCurves.fderivWithin_inCharts`: the derivative of a map in charts.
* `BareCurves.tendstoDeriv_inCharts`: maps that converge with their differentials, in charts.
* `BareCurves.tendsto_tangentMap`: maps that converge in charts converge with their differentials.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BareCurves

/-- Linear maps of a space of finite dimension converge if their values do. -/
theorem tendsto_clm_of_forall_apply {T V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter T}
    {L : T → V →L[ℝ] W} {L₀ : V →L[ℝ] W} (h : ∀ v, Tendsto (fun t => L t v) l (𝓝 (L₀ v))) :
    Tendsto L l (𝓝 L₀) := by
  let e : (V →L[ℝ] W) ≃L[ℝ] Fin (Module.finrank ℝ V) → W :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (1 : W ≃L[ℝ] W)).trans (ContinuousLinearEquiv.piRing _)
  exact e.toHomeomorph.isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => h _)

/-- Limits of tangent vectors. -/
theorem tendsto_field_iff {G H N Q : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold K ∞ N] {𝓕 : Filter Q} {y : Q → N} {x : Q → G} {y₀ : N} {x₀ : G} :
    Tendsto (fun q => (⟨y q, x q⟩ : TangentBundle K N)) 𝓕 (𝓝 ⟨y₀, x₀⟩) ↔ Tendsto y 𝓕 (𝓝 y₀) ∧
      Tendsto (fun q => tangentCoordChange K (y q) y₀ (y q) (x q)) 𝓕 (𝓝 x₀) := by
  have h := (trivializationAt G (TangentSpace K) y₀).tendsto_nhds_iff (f := fun q =>
    (⟨y q, x q⟩ : TangentBundle K N)) (l := 𝓕) (FiberBundle.mem_trivializationAt_proj_source
      (x := (⟨y₀, x₀⟩ : TangentBundle K N)))
  rwa [show (trivializationAt G (TangentSpace K) y₀ (⟨y₀, x₀⟩ : TangentBundle K N)).2 = x₀ from
    tangentCoordChange_self (mem_extChartAt_source y₀)] at h

section Charts

variable {V H N V' H' N' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ V' H'}
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']

omit [IsManifold I' ∞ N'] in
/-- The derivative of a function in a chart. -/
theorem fderivWithin_comp_symm {f : N → V'} {p₀ p : N} {y : V} (hy : y ∈ (extChartAt I p₀).target)
    (hp : (extChartAt I p₀).symm y = p) (hf : MDifferentiableAt I 𝓘(ℝ, V') f p) :
    fderivWithin ℝ (fun y => f ((extChartAt I p₀).symm y)) (range I) y =
      (show V →L[ℝ] V' from mfderiv I 𝓘(ℝ, V') f p).comp (tangentCoordChange I p₀ p p) := by
  subst hp
  have hp : (extChartAt I p₀).symm y ∈ (chartAt H p₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p₀).map_target hy
  have h1 := mdifferentiableWithinAt_extChartAt_symm (I := I) hy
  have h2 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hp
  rw [(extChartAt I p₀).right_inv hy] at h2
  refine mfderivWithin_eq_fderivWithin.symm.trans ((mfderiv_comp_mfderivWithin y hf h1
    (I.uniqueMDiffOn y (extChartAt_target_subset_range p₀ hy))).trans ?_)
  rw [h2]
  rfl

/-- The derivative of a map in charts. -/
theorem fderivWithin_inCharts {f : N → N'} {p₀ p : N} {x₀ : N'} {y : V}
    (hy : y ∈ (extChartAt I p₀).target) (hp : (extChartAt I p₀).symm y = p)
    (hf : MDifferentiableAt I I' f p) (hfp : f p ∈ (extChartAt I' x₀).source) :
    fderivWithin ℝ (fun y => extChartAt I' x₀ (f ((extChartAt I p₀).symm y))) (range I) y =
      (tangentCoordChange I' (f p) x₀ (f p)).comp ((show V →L[ℝ] V' from mfderiv I I' f p).comp
        (tangentCoordChange I p₀ p p)) := by
  rw [extChartAt_source] at hfp
  have h1 := mdifferentiableAt_extChartAt (I := I') hfp
  refine (fderivWithin_comp_symm hy hp (h1.comp p hf)).trans ?_
  rw [mfderiv_comp p h1 hf]
  exact congrArg (fun L : V' →L[ℝ] V' => L.comp ((show V →L[ℝ] V' from mfderiv I I' f _).comp
    (tangentCoordChange I p₀ _ _))) (mfderiv_extChartAt_eq_tangentCoordChange (I := I') hfp)

/-- Smooth maps are smooth in charts. -/
theorem contDiffWithinAt_inCharts {f : N → N'} {p₀ : N} {x₀ : N'} {y : V}
    (hy : y ∈ (extChartAt I p₀).target) (hf : ContMDiffAt I I' ∞ f ((extChartAt I p₀).symm y))
    (hfy : f ((extChartAt I p₀).symm y) ∈ (extChartAt I' x₀).source) :
    ContDiffWithinAt ℝ ∞ (fun y => extChartAt I' x₀ (f ((extChartAt I p₀).symm y))) (range I)
      y := by
  rw [extChartAt_source] at hfy
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 (((contMDiffAt_extChartAt' hfy).comp _
    hf).comp_contMDiffWithinAt _ (contMDiffWithinAt_extChartAt_symm_range p₀ hy))

/-- Maps that converge in charts with their derivatives converge with their differentials. -/
theorem tendsto_tangentMap {T : Type*} {l : Filter T} {f : T → N → N'} {f₀ : N → N'}
    (hf : ∀ᶠ t in l, MDifferentiable I I' (f t)) {p : N}
    (hp : Tendsto (fun q : T × N => f q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 (f₀ p)))
    (hfp : TendstoDeriv l (range I) (extChartAt I p p)
      (fun t y => extChartAt I' (f₀ p) (f t ((extChartAt I p).symm y)))
        (extChartAt I' (f₀ p) (f₀ p)) (show V →L[ℝ] V' from mfderiv I I' f₀ p)) (v : V) :
    Tendsto (fun q : T × TangentBundle I N => tangentMap I I' (f q.1) q.2) (l ×ˢ 𝓝 ⟨p, v⟩)
      (𝓝 (tangentMap I I' f₀ ⟨p, v⟩)) := by
  have h1 := ((trivializationAt V (TangentSpace I) p).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source (x := (⟨p, v⟩ : TangentBundle I N)))).1 tendsto_id
  have h2 : Tendsto (fun q : T × TangentBundle I N => (q.1, q.2.1)) (l ×ˢ 𝓝 ⟨p, v⟩) (l ×ˢ 𝓝 p) :=
    tendsto_fst.prodMk (h1.1.comp tendsto_snd)
  refine ((trivializationAt V' (TangentSpace I') (f₀ p)).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source
      (x := tangentMap I I' f₀ ⟨p, v⟩))).2 ⟨hp.comp h2, ?_⟩
  have h3 : Tendsto (fun q : T × TangentBundle I N => (q.1, extChartAt I p q.2.1)) (l ×ˢ 𝓝 ⟨p, v⟩)
      (l ×ˢ 𝓝[range I] extChartAt I p p) :=
    tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt p).tendsto.comp
      (h1.1.comp tendsto_snd), .of_forall fun q => mem_range_self _⟩)
  have h4 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    ((hfp.tendsto_fderivWithin.comp h3).prodMk_nhds (h1.2.comp tendsto_snd))
  have h5 : (trivializationAt V' (TangentSpace I') (f₀ p) (tangentMap I I' f₀ ⟨p, v⟩)).2 =
      (show V →L[ℝ] V' from mfderiv I I' f₀ p)
        (trivializationAt V (TangentSpace I) p ⟨p, v⟩).2 :=
    (tangentCoordChange_self (mem_extChartAt_source (f₀ p))).trans (congrArg
      (show V →L[ℝ] V' from mfderiv I I' f₀ p)
        (tangentCoordChange_self (mem_extChartAt_source p)).symm)
  rw [h5]
  refine h4.congr' ?_
  filter_upwards [hf.prod_inl _, (h1.1.comp tendsto_snd).eventually
    (extChartAt_source_mem_nhds (I := I) p), (hp.comp h2).eventually
      (extChartAt_source_mem_nhds (I := I') (f₀ p))] with q h6 h7 h8
  have h9 := mem_extChartAt_source (I := I) q.2.1
  have h10 := fderivWithin_inCharts ((extChartAt I p).map_source h7) ((extChartAt I p).left_inv h7)
    (h6 _) h8
  refine (congrArg (fun L : V →L[ℝ] V' => L (tangentCoordChange I q.2.1 p q.2.1 q.2.2))
    h10).trans ?_
  refine congrArg (fun e => tangentCoordChange I' _ _ _ ((show V →L[ℝ] V' from
    mfderiv I I' (f q.1) q.2.1) e)) ?_
  exact (tangentCoordChange_comp ⟨⟨h9, h7⟩, h9⟩).trans (tangentCoordChange_self h9)

end Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X} {T : Type*}
  {l : Filter T} {v : T → S → X}

/-- **Maps that converge in `C¹`** converge in charts. -/
theorem tendstoDeriv_inCharts (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hv : Tendsto v l (nearTangent E u)) (hvs : ∀ᶠ t in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v t))
    (p : S) :
    TendstoDeriv l (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p)
      (fun t y => extChartAt 𝓘(ℝ, E) (u p) (v t ((extChartAt (𝓡∂ 2) p).symm y)))
      (extChartAt 𝓘(ℝ, E) (u p) (u p)) (curveDeriv (E := E) u p) := by
  set φ := extChartAt (𝓡∂ 2) p
  have hφ : Tendsto φ.symm (𝓝[range (𝓡∂ 2)] (φ p)) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto
    rw [extChartAt_to_inv] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ht : ∀ᶠ y in 𝓝[range (𝓡∂ 2)] (φ p), y ∈ φ.target := extChartAt_target_mem_nhdsWithin p
  let ξ (e : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : TangentBundle (𝓡∂ 2) S :=
    ⟨φ.symm y, tangentCoordChange (𝓡∂ 2) p (φ.symm y) (φ.symm y) e⟩
  have hξ (e) : Tendsto (ξ e) (𝓝[range (𝓡∂ 2)] (φ p)) (𝓝 ⟨p, e⟩) := by
    refine ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p).tendsto_nhds_iff
      (FiberBundle.mem_trivializationAt_proj_source (x := (⟨p, e⟩ : TangentBundle (𝓡∂ 2) S)))).2
        ⟨hφ, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [ht] with y hy
    have h1 := φ.map_target hy
    have h2 := mem_extChartAt_source (I := 𝓡∂ 2) (φ.symm y)
    have h3 := mem_extChartAt_source (I := 𝓡∂ 2) p
    exact (tangentCoordChange_self h3).trans ((tangentCoordChange_comp ⟨⟨h1, h2⟩, h1⟩).trans
      (tangentCoordChange_self h1)).symm
  have h1 (e) := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (u p)).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source
      (x := tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u ⟨p, e⟩))).1 (((tendsto_nearTangent_iff hu).1 hv ⟨p, e⟩
        (mem_univ p)).comp (tendsto_fst.prodMk ((hξ e).comp tendsto_snd)))
  have h2 : Tendsto (fun q : T × EuclideanSpace ℝ (Fin 2) => v q.1 (φ.symm q.2))
    (l ×ˢ 𝓝[range (𝓡∂ 2)] (φ p)) (𝓝 (u p)) := (h1 0).1
  have h3 := h2.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (u p)).mem_nhds
    (mem_extChartAt_source (u p)))
  refine ⟨?_, (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (u p)).tendsto.comp h2,
    tendsto_clm_of_forall_apply fun e => ?_⟩
  · filter_upwards [h3, hvs.prod_inl _, ht.prod_inr _] with q h3 hvs ht
    exact contDiffWithinAt_inCharts ht hvs.contMDiffAt h3
  · have h4 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (u p)
        (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u ⟨p, e⟩)).2 = curveDeriv (E := E) u p e :=
      tangentCoordChange_self (mem_extChartAt_source (u p))
    refine (h4 ▸ (h1 e).2).congr' ?_
    filter_upwards [h3, hvs.prod_inl _, ht.prod_inr _] with q h3 hvs ht
    rw [fderivWithin_inCharts ht rfl (hvs.mdifferentiableAt (by simp)) h3]
    rfl

end BareCurves
