/-
Perturbation terms of a family of structures that depends on the point of the polygon.
-/
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePerturbation

/-!
# Perturbation terms for structures depending on the point

In a chart family along a map `u` of the open strip, a field `Y` of endomorphisms changes the
equation of a family `J p`, depending on the point `p`, in the direction `chartPerturbation`.  At
any point where `∂u/∂t` does not vanish these directions take every value, with `Y` zero on a
closed set not containing the value of `u`; a cut off function of the point localises them, so no
injective point is needed.

## Main results

* `FloerAnalysis.exists_familyPerturbationValue`: the directions at a point.
* `FloerAnalysis.exists_localisedPerturbationValue`: the same, cut off in any neighbourhood.
* `FloerAnalysis.chartPerturbation_smul`: a cut off multiplies the direction.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.GLUB (fibreDeriv flatPath flatDeriv)

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The perturbation term is linear in the field. -/
theorem chartPerturbation_smul {Φ : (ℝ × ℝ) × E → X} {J Y : EndomorphismPath 𝓘(ℝ, E) X}
    {u : ℝ × ℝ → X} {ξ₀ : ℝ × ℝ → E} {p : ℝ × ℝ} (r : ℝ) :
    chartPerturbation Φ J (fun s x => r • Y s x) u ξ₀ p =
      r • chartPerturbation Φ J Y u ξ₀ p := by
  have h : flatPath (fun s x => r • Y s x) p.1 (u p) = r • flatPath Y p.1 (u p) := rfl
  simp [chartPerturbation, h, smul_sub]

/-- A map of the open strip smooth at `p` is smooth in the chart at a point whose chart contains
the value. -/
theorem contDiffAt_chart_comp [IsManifold 𝓘(ℝ, E) ∞ X] {u : ℝ × ℝ → X} {p : ℝ × ℝ} {x₀ : X}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u p) (hx : u p ∈ (chartAt E x₀).source) :
    ContDiffAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, E) x₀ (u q)) p :=
  ((contMDiffAt_extChartAt' hx).comp p hu).contDiffAt

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [T2Space X]

/-- At a point where `∂u/∂t` does not vanish, a smooth field of endomorphisms, zero on the closed
set `C`, gives a perturbation term that is continuous near the point and takes a prescribed value
there. -/
theorem exists_familyPerturbationValue
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {u : ℝ × ℝ → X} {Φ : (ℝ × ℝ) × E → X} {ξ₀ : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hJ : ∀ x₀ : X, ContinuousOn
      (fun q : (ℝ × ℝ) × E => coefficients (fun _ => J q.1) x₀ (0, q.2))
      (S ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hsq : ∀ p ∈ S, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J p x (J p x v) = -v)
    (husm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u S)
    (hΦ : ∀ p ∈ S, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ (p, ξ₀ p))
    (hf : ∀ p ∈ S, (fibreDeriv Φ (p, ξ₀ p)).IsInvertible)
    (hu : ∀ p ∈ S, Φ (p, ξ₀ p) = u p) (hξ : ContinuousOn ξ₀ S) {C : Set X}
    (hC : IsClosed C) {z : ℝ × ℝ} (hz : z ∈ S) (hzC : u z ∉ C)
    (ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u z (0, 1) ≠ 0) (v : E) :
    ∃ (Y : EndomorphismPath 𝓘(ℝ, E) X) (N : Set (ℝ × ℝ)), N ∈ 𝓝 z ∧ N ⊆ S ∧
      (∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
      (∀ q ∈ C, Y 0 q = 0) ∧
      ContinuousOn
        (fun p => chartPerturbation Φ (fun _ => J p) (fun _ x => Y 0 x) u ξ₀ p) N ∧
      chartPerturbation Φ (fun _ => J z) (fun _ x => Y 0 x) u ξ₀ z = v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set x₀ := u z with hx₀
  set c := extChartAt 𝓘(ℝ, E) x₀ with hc
  have hum : ∀ p ∈ S, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u p := fun p hp =>
    husm.contMDiffAt (hS.mem_nhds hp)
  have hev : ∀ᶠ p in 𝓝 z, p ∈ S ∧ u p ∈ (chartAt E x₀).source :=
    (hS.eventually_mem hz).and
      ((hum z hz).continuousAt.eventually
        ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)))
  obtain ⟨N, hNe, hNo, hzN⟩ := eventually_nhds_iff.1 hev
  set G : ℝ × ℝ → E →L[ℝ] E := fun p =>
    (fderiv ℝ (c ∘ Φ) (p, ξ₀ p)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E) with hG
  have hGinv : ∀ p ∈ N, (G p).IsInvertible := fun p hp =>
    (GLUB.chart_coefficients_eq (J := fun _ => J p) ((hΦ p (hNe p hp).1).mdifferentiableAt
      (by simp)) (by rw [hu p (hNe p hp).1]; exact (hNe p hp).2) (hf p (hNe p hp).1)).1
  -- the direction
  set a : E := fderiv ℝ (fun p => c (u p)) z (0, 1) with ha
  have ha0 : a ≠ 0 := by
    intro h0
    have h := mfderiv_comp (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) z
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x₀))
      ((hum z hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact ht ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source x₀)).injective
      ((DFunLike.congr_fun h ((0, 1) : ℝ × ℝ)).symm.trans (h0.trans (map_zero _).symm)))
  obtain ⟨ψ, Y, -, -, -, hψz, hYs, hY0, hYv⟩ := exists_family_direction (z₀ := z) (x := x₀)
    (hsq z hz x₀) (prod_mem_nhds univ_mem (hC.isOpen_compl.mem_nhds hzC)) ha0 (G z v)
  have heq : ∀ p ∈ N, chartPerturbation Φ (fun _ => J p) (fun _ x => Y 0 x) u ξ₀ p =
      (G p).inverse (((coefficients Y x₀ (0, c (u p))).comp
          (coefficients (fun _ => J p) x₀ (0, c (u p))) -
        (coefficients (fun _ => J p) x₀ (0, c (u p))).comp
          (coefficients Y x₀ (0, c (u p)))) (fderiv ℝ (fun p => c (u p)) p (0, 1))) := fun p hp =>
    chartPerturbation_eq (hu p (hNe p hp).1) ((hum p (hNe p hp).1).mdifferentiableAt (by simp))
      ((hΦ p (hNe p hp).1).mdifferentiableAt (by simp)) (hf p (hNe p hp).1) (hNe p hp).2
  refine ⟨Y, N, hNo.mem_nhds hzN, fun p hp => (hNe p hp).1, hYs, fun q hq => ?_, ?_, ?_⟩
  · by_contra hne
    exact (hY0 z q (subset_tsupport ψ (by simp [hψz])) hne).2 hq
  · refine ContinuousOn.congr (fun p hp => ContinuousAt.continuousWithinAt ?_) heq
    obtain ⟨hpS, hps⟩ := hNe p hp
    have hcu : ContDiffAt ℝ ∞ (fun q => c (u q)) p := contDiffAt_chart_comp (hum p hpS) hps
    have hmem : c (u p) ∈ c.target := c.map_source (by rw [hc, extChartAt_source]; exact hps)
    have hg : ContDiffAt ℝ ∞ (c ∘ Φ) (p, ξ₀ p) :=
      ((contMDiffAt_extChartAt' (by rw [hu p hpS]; exact hps)).comp _ (hΦ p hpS)).contDiffAt
    have hGc : ContinuousAt G p :=
      (((hg.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt.comp (f := fun q => (q, ξ₀ q)) (continuousAt_id.prodMk
          (hξ.continuousAt (hS.mem_nhds hpS)))).clm_comp continuousAt_const
    have hGi : ContinuousAt (fun q => (G q).inverse) p :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        ((hGinv p hp).contDiffAt_map_inverse (n := (0 : WithTop ℕ∞))).continuousAt hGc
    have hY' : ContinuousAt (fun q : ℝ × ℝ => coefficients Y x₀ (0, c (u q))) p :=
      (((hYs x₀).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
        ⟨left_mem_Icc.2 zero_le_one, hy⟩).continuousAt
          ((isOpen_extChartAt_target x₀).mem_nhds hmem)).comp (f := fun q => c (u q))
        hcu.continuousAt
    have hJ' : ContinuousAt (fun q : ℝ × ℝ => coefficients (fun _ => J q) x₀ (0, c (u q))) p :=
      ((hJ x₀).continuousAt ((hS.prod (isOpen_extChartAt_target x₀)).mem_nhds
        ⟨hpS, hmem⟩)).comp (f := fun q => (q, c (u q))) (continuousAt_id.prodMk hcu.continuousAt)
    exact hGi.clm_apply (((hY'.clm_comp hJ').sub (hJ'.clm_comp hY')).clm_apply
      (((hcu.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt.clm_apply continuousAt_const))
  · rw [heq z hzN, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hYv]
    exact (hGinv z hzN).inverse_apply_self v

/-- At such a point a field and a smooth cut off function of the point, supported in any given
neighbourhood, give a continuous perturbation term with compact support there that is a positive
multiple of the prescribed value at the point. -/
theorem exists_localisedPerturbationValue
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {u : ℝ × ℝ → X} {Φ : (ℝ × ℝ) × E → X} {ξ₀ : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hJ : ∀ x₀ : X, ContinuousOn
      (fun q : (ℝ × ℝ) × E => coefficients (fun _ => J q.1) x₀ (0, q.2))
      (S ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hsq : ∀ p ∈ S, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J p x (J p x v) = -v)
    (husm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u S)
    (hΦ : ∀ p ∈ S, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ (p, ξ₀ p))
    (hf : ∀ p ∈ S, (fibreDeriv Φ (p, ξ₀ p)).IsInvertible)
    (hu : ∀ p ∈ S, Φ (p, ξ₀ p) = u p) (hξ : ContinuousOn ξ₀ S) {C : Set X}
    (hC : IsClosed C) {z : ℝ × ℝ} (hz : z ∈ S) (hzC : u z ∉ C)
    (ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u z (0, 1) ≠ 0) (v : E) {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 z) :
    ∃ (Y : EndomorphismPath 𝓘(ℝ, E) X) (ρ : ℝ × ℝ → ℝ) (w : ℝ × ℝ → E),
      (∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
      (∀ q ∈ C, Y 0 q = 0) ∧
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ W ∩ S ∧ (∀ p, ρ p ∈ Icc (0 : ℝ) 1) ∧
      0 < ρ z ∧ w z = v ∧ ContinuousAt w z ∧ Continuous (fun p => ρ p • w p) ∧
      HasCompactSupport (fun p => ρ p • w p) ∧ tsupport (fun p => ρ p • w p) ⊆ W ∧
      ∀ p, ρ p • w p =
        chartPerturbation Φ (fun _ => J p) (fun _ x => ρ p • Y 0 x) u ξ₀ p := by
  obtain ⟨Y, N, hN, hNS, hYs, hY0, hcont, hval⟩ :=
    exists_familyPerturbationValue hS hJ hsq husm hΦ hf hu hξ hC hz hzC ht v
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hW hN)
  let χ : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hts : tsupport (χ : ℝ × ℝ → ℝ) ⊆ Metric.ball z δ := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hδ)
  set w := fun p => chartPerturbation Φ (fun _ => J p) (fun _ x => Y 0 x) u ξ₀ p with hw
  have hat : ∀ p ∈ Metric.ball z δ, ContinuousAt w p := fun p hp =>
    (hcont.mono fun q hq => (hsub hq).2).continuousAt (Metric.isOpen_ball.mem_nhds hp)
  refine ⟨Y, χ, w, hYs, hY0, χ.contDiff, χ.hasCompactSupport,
    fun p hp => ⟨(hsub (hts hp)).1, hNS (hsub (hts hp)).2⟩,
    fun p => ⟨χ.nonneg, χ.le_one⟩,
    (χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)).symm ▸ one_pos,
    hval, hat z (Metric.mem_ball_self hδ), continuous_iff_continuousAt.2 fun p => ?_,
    χ.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left _ _).trans fun p hp => (hsub (hts hp)).1,
    fun p => (chartPerturbation_smul _).symm⟩
  by_cases hp : p ∈ Metric.ball z δ
  · exact χ.continuous.continuousAt.smul (hat p hp)
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hts h)] with q hq
    simp [hq]

end FloerAnalysis
