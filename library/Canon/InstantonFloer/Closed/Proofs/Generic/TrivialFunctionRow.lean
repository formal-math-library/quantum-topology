/-
A decaying pure gauge solution of the damped equation at the trivial connection is zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.TrivialKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.Solution
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum

/-!
# The function row at the trivial connection

Let frames move only during the times in `[0, 1]` and let a decaying solution of the equation at
the trivial connection with a damping be pure gauge, `ξ = ∂Ψ` and `b = dΨ`.  The mean of `ξ` in the
moving volume grows at the rate of the damping, so it is zero, and the pairing `J` of `Ψ` with `ξ`
has as derivative the damping times `J` plus the square means of `ξ` and `b`.  So `J` with the
exponential of the damping increases from zero, and by the inequality of Poincaré at the last
frame it tends to zero only if the solution vanishes.

## Main results

* `FarTopology.InstantonClosed.exists_l2_le_covDeriv_trivial`: the inequality of Poincaré.
* `FarTopology.InstantonClosed.exists_pureGauge_eq_zero`: pure gauge solutions vanish.
-/

open Set Module Filter MeasureTheory Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **The inequality of Poincaré** for imaginary functions of mean zero, from a non-degenerate
trivial connection. -/
theorem exists_l2_le_covDeriv_trivial {P : PerturbationFamily e} {π : P.Element}
    (hnd : IsNondegenerate P π 0) :
    ∃ C > 0, ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → (∀ x, (ψ x).re = 0) →
      ∫ x, ψ x ∂Manifold.frameVolume e.toFun = 0 →
      ∫ x, ⟪ψ x, ψ x⟫ ∂Manifold.frameVolume e.toFun ≤
        C * l2Inner e (covDeriv e 0 ψ) (covDeriv e 0 ψ) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set T := hessianEnd P π h0
  obtain ⟨m, hm, -, hb⟩ :=
    (solvableOperator_hessianEnd P π h0).toRegularOperator.exists_lt_norm_sub_of_orthogonal 0 0
  refine ⟨(m ^ 2)⁻¹, by positivity, fun ψ hψ hre hmean => ?_⟩
  have hu : IsSmoothPair (ψ, (0 : Form M)) := ⟨hψ, hre, isConnection_trivial⟩
  set v := ofPair e _ hu
  have hv : v ∈ (SpectralFlow.spectralSubspace (T.toPMap ⊤) (Icc (0 - 0 : ℝ) (0 + 0)))ᗮ := by
    rw [sub_zero, add_zero, SpectralFlow.spectralSubspace_Icc_self,
      SpectralFlow.eigenspace_toPMap, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c, rfl⟩ := (hessianEnd_trivial_eq_zero_iff hnd z).1 (by
      simpa using Module.End.mem_eigenspace_iff.1 hz)
    rw [inner_eq_integral_pairInner, toPair_ofPair, toPair_constantFields]
    simp only [pairInner, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]
    rw [integral_inner (hψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      hmean, inner_zero_right]
  have h := hb v hv
  rw [zero_smul, sub_zero] at h
  have hsq := pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg v)) h 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_pairInner, inner_eq_integral_pairInner, toPair_hessianEnd,
    toPair_ofPair] at hsq
  rw [le_inv_mul_iff₀ (by positivity)]
  have hz : ∀ a, e.deriv a (0 : M → ℍ[ℝ]) = 0 := fun a => funext fun x => deriv_const' e a 0 x
  have hg : P.gradientDeriv π 0 (0 : Form M) = 0 := by
    funext a x
    simp [PerturbationFamily.gradientDeriv]
  simpa [hessian, extendedHessian, pairInner, covAdjoint, starCovCurl, hz, hg, l2Inner,
    Ring.lie_def] using hsq

variable {F : ℝ → OrientedFrame o}

omit [ConnectedSpace M] [T2Space M] in
/-- The volume of a moving frame has the inverse determinant as density. -/
theorem integral_frameVolume_pathFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : ℝ) (f : M → V) : ∫ x, f x ∂Manifold.frameVolume (F t).toFun =
      ∫ x, (e.transition (F t) x).det⁻¹ • f x ∂Manifold.frameVolume e.toFun := by
  rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame (F t).isFrame]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [Manifold.frameRatio, ← transition_eq_frameMatrix,
    abs_of_pos (det_transition_pos e (F t) x)]

variable (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
include hF

omit [ConnectedSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The density of the moving volume changes at minus the trace of the velocity. -/
theorem hasDerivAt_inv_det_transition (t : ℝ) (x : M) :
    HasDerivAt (fun s => (e.transition (F s) x).det⁻¹)
      (-(pathVelocity e F t x).trace * (e.transition (F t) x).det⁻¹) t := by
  refine ((hasDerivAt_det_transition hF t x).fun_inv (det_transition_pos e _ x).ne').congr_deriv ?_
  have := (det_transition_pos e (F t) x).ne'
  field_simp

omit [ConnectedSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The density and its rate are continuous in time and point. -/
theorem continuous_inv_det_transition :
    (Continuous fun p : ℝ × M => (e.transition (F p.1) p.2).det⁻¹) ∧
      Continuous fun p : ℝ × M => (pathVelocity e F p.1 p.2).trace := by
  have hDs := contMDiff_det_transition hF
  refine ⟨hDs.continuous.inv₀ fun p => (det_transition_pos e (F p.1) p.2).ne',
    ((contMDiff_timeDeriv hDs).continuous.div₀ hDs.continuous fun p =>
      (det_transition_pos e (F p.1) p.2).ne').congr fun p => ?_⟩
  beta_reduce
  rw [(hasDerivAt_det_transition hF p.1 p.2).deriv,
    mul_div_cancel_right₀ _ (det_transition_pos e (F p.1) p.2).ne']

variable {d : ℝ → ℝ} {Ψ : ℝ → M → ℍ[ℝ]} {u : PairPath M} (hΨ : IsSmoothFamily Ψ)
  (hξ : IsSmoothFamily fun t => (u t).1) (hb : ∀ t, (u t).2 = covDeriv (F t) 0 (Ψ t))
  (hfun : ∀ t x, deriv (fun s => (u s).1 x) t = covAdjoint (F t) 0 (u t).2 x +
    ((pathVelocity e F t x).trace + d t) • (u t).1 x)
include hΨ hξ hb hfun

omit [ConnectedSpace M] hξ hfun hF in
/-- Green's formula for the form of a pure gauge solution. -/
theorem integral_mul_inner_covAdjoint_pureGauge (t : ℝ) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ∫ x, (e.transition (F t) x).det⁻¹ * ⟪covAdjoint (F t) 0 (u t).2 x, g x⟫
        ∂Manifold.frameVolume e.toFun = l2Inner (F t) (u t).2 (covDeriv (F t) 0 g) := by
  have h := integral_inner_covAdjoint_covDeriv (e := F t) (B := 0) isConnection_trivial
    (contMDiff_slice hΨ t) hg
  rw [integral_frameVolume_pathFrame (e := e)] at h
  simp only [hb t]
  simpa [l2Inner] using h

omit [ConnectedSpace M] in
/-- **The mean of the function part grows at the rate of the damping.** -/
theorem hasDerivAt_mean_pureGauge (t : ℝ) :
    HasDerivAt (fun s => ∫ x, (e.transition (F s) x).det⁻¹ • (u s).1 x
        ∂Manifold.frameVolume e.toFun)
      (d t • ∫ x, (e.transition (F t) x).det⁻¹ • (u t).1 x
        ∂Manifold.frameVolume e.toFun) t := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  obtain ⟨hρc, hVc⟩ := continuous_inv_det_transition hF
  have hξ'c : Continuous fun p : ℝ × M => deriv (fun s => (u s).1 p.2) p.1 :=
    (contMDiff_timeDeriv hξ).continuous
  have hin : Continuous fun x : M => ((t, x) : ℝ × M) := continuous_const.prodMk continuous_id
  have hca : Continuous fun x =>
      (e.transition (F t) x).det⁻¹ • covAdjoint (F t) 0 (u t).2 x := by
    have h1 : Continuous fun x => (e.transition (F t) x).det⁻¹ •
        (deriv (fun s => (u s).1 x) t -
          ((pathVelocity e F t x).trace + d t) • (u t).1 x) :=
      (hρc.comp hin).smul ((hξ'c.comp hin).sub
        (((hVc.comp hin).add continuous_const).smul (hξ.continuous.comp hin)))
    refine h1.congr fun x => ?_
    rw [hfun t x, add_sub_cancel_right]
  have hint : ∀ {f : M → ℍ[ℝ]}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_family e
    (f' := fun s x => (e.transition (F s) x).det⁻¹ • deriv (fun r => (u r).1 x) s +
      (-(pathVelocity e F s x).trace * (e.transition (F s) x).det⁻¹) • (u s).1 x)
    (fun s => (hρc.comp (continuous_const.prodMk continuous_id)).smul
      (hξ.continuous.comp (continuous_const.prodMk continuous_id)))
    ((hρc.smul hξ'c).add ((hVc.neg.mul hρc).smul hξ.continuous))
    (fun s x => (hasDerivAt_inv_det_transition hF s x).fun_smul
      ((contDiff_time hξ x).differentiable (by simp) s).hasDerivAt) t).congr_deriv ?_
  have hg : ∫ x, (e.transition (F t) x).det⁻¹ • covAdjoint (F t) 0 (u t).2 x ∂μ = 0 := by
    refine ext_inner_left ℝ fun c => ?_
    rw [inner_zero_right, ← integral_inner (hint hca) c]
    simp only [real_inner_smul_right, real_inner_comm (covAdjoint (F t) 0 (u t).2 _) c]
    rw [integral_mul_inner_covAdjoint_pureGauge hΨ hb t (g := fun _ => c) contMDiff_const]
    simp [l2Inner, covDeriv, deriv_const', Ring.lie_def]
  calc _ = ∫ x, ((e.transition (F t) x).det⁻¹ • covAdjoint (F t) 0 (u t).2 x +
        d t • ((e.transition (F t) x).det⁻¹ • (u t).1 x)) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by
        beta_reduce
        rw [hfun t x]
        module)
    _ = _ := by
      rw [integral_add (hint hca) (g := fun x => d t • ((e.transition (F t) x).det⁻¹ • (u t).1 x))
        (hint (((hρc.comp hin).smul (hξ.continuous.comp hin)).const_smul (d t))), hg,
        integral_smul, zero_add]

omit [ConnectedSpace M] in
/-- **The pairing of the primitive with the function part.** -/
theorem hasDerivAt_pairing_pureGauge (hdΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) ((u t).1 x) t)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ x, (e.transition (F s) x).det⁻¹ * ⟪Ψ s x, (u s).1 x⟫
        ∂Manifold.frameVolume e.toFun)
      (d t * (∫ x, (e.transition (F t) x).det⁻¹ * ⟪Ψ t x, (u t).1 x⟫
          ∂Manifold.frameVolume e.toFun) +
        ((∫ x, (e.transition (F t) x).det⁻¹ * ⟪(u t).1 x, (u t).1 x⟫
          ∂Manifold.frameVolume e.toFun) + l2Inner (F t) (u t).2 (u t).2)) t := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  obtain ⟨hρc, hVc⟩ := continuous_inv_det_transition hF
  have hξ'c : Continuous fun p : ℝ × M => deriv (fun s => (u s).1 p.2) p.1 :=
    (contMDiff_timeDeriv hξ).continuous
  have hin : Continuous fun x : M => ((t, x) : ℝ × M) := continuous_const.prodMk continuous_id
  have hca : Continuous fun x => (e.transition (F t) x).det⁻¹ *
      ⟪covAdjoint (F t) 0 (u t).2 x, Ψ t x⟫ := by
    have h1 : Continuous fun x => (e.transition (F t) x).det⁻¹ *
        ⟪deriv (fun s => (u s).1 x) t -
          ((pathVelocity e F t x).trace + d t) • (u t).1 x, Ψ t x⟫ :=
      (hρc.comp hin).mul (((hξ'c.comp hin).sub
        (((hVc.comp hin).add continuous_const).smul (hξ.continuous.comp hin))).inner
          (hΨ.continuous.comp hin))
    refine h1.congr fun x => ?_
    rw [hfun t x, add_sub_cancel_right]
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_family e
    (f' := fun s x => -(pathVelocity e F s x).trace * (e.transition (F s) x).det⁻¹ *
        ⟪Ψ s x, (u s).1 x⟫ + (e.transition (F s) x).det⁻¹ *
          (⟪Ψ s x, deriv (fun r => (u r).1 x) s⟫ + ⟪(u s).1 x, (u s).1 x⟫))
    (fun s => (hρc.comp (continuous_const.prodMk continuous_id)).mul
      ((hΨ.continuous.comp (continuous_const.prodMk continuous_id)).inner
        (hξ.continuous.comp (continuous_const.prodMk continuous_id))))
    (((hVc.neg.mul hρc).mul (hΨ.continuous.inner hξ.continuous)).add (hρc.mul
      ((hΨ.continuous.inner hξ'c).add (hξ.continuous.inner hξ.continuous))))
    (fun s x => (hasDerivAt_inv_det_transition hF s x).fun_mul ((hdΨ s x).inner ℝ
      ((contDiff_time hξ x).differentiable (by simp) s).hasDerivAt)) t).congr_deriv ?_
  have h1 : Continuous fun x => (e.transition (F t) x).det⁻¹ * ⟪Ψ t x, (u t).1 x⟫ :=
    (hρc.comp hin).mul ((hΨ.continuous.comp hin).inner (hξ.continuous.comp hin))
  have h2 : Continuous fun x => (e.transition (F t) x).det⁻¹ * ⟪(u t).1 x, (u t).1 x⟫ :=
    (hρc.comp hin).mul ((hξ.continuous.comp hin).inner (hξ.continuous.comp hin))
  calc _ = ∫ x, (d t * ((e.transition (F t) x).det⁻¹ * ⟪Ψ t x, (u t).1 x⟫) +
        ((e.transition (F t) x).det⁻¹ * ⟪(u t).1 x, (u t).1 x⟫ +
          (e.transition (F t) x).det⁻¹ * ⟪covAdjoint (F t) 0 (u t).2 x, Ψ t x⟫)) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by
        beta_reduce
        rw [hfun t x, inner_add_right, real_inner_smul_right,
          real_inner_comm (Ψ t x) (covAdjoint (F t) 0 (u t).2 x)]
        ring)
    _ = _ := by
      rw [integral_add ((hint h1).const_mul _) (g := fun x =>
          (e.transition (F t) x).det⁻¹ * ⟪(u t).1 x, (u t).1 x⟫ +
            (e.transition (F t) x).det⁻¹ * ⟪covAdjoint (F t) 0 (u t).2 x, Ψ t x⟫)
          ((hint h2).add (hint hca)),
        integral_add (hint h2) (hint hca), integral_const_mul,
        integral_mul_inner_covAdjoint_pureGauge hΨ hb t (contMDiff_slice hΨ t), hb t]

omit hF hΨ hξ hb hfun

variable {P' : PerturbationFamily e'} {π' : P'.Element} (hleft : ∀ t ≤ 0, F t = e)
  (hright : ∀ t, 1 ≤ t → F t = e')

include hF hleft hright

/-- **A decaying pure gauge solution is zero**, for dampings small and of negative sign late. -/
theorem exists_pureGauge_eq_zero (hnd' : IsNondegenerate P' π' 0) :
    ∃ δ > 0, ∀ (d : ℝ → ℝ) (dm dp : ℝ), Continuous d → (∀ t, t ≤ -2 → d t = dm) →
      (∀ t, 2 ≤ t → d t = dp) → dm ≤ 0 → -δ ≤ dp → dp ≤ 0 →
      ∀ (Ψ : ℝ → M → ℍ[ℝ]) (u : PairPath M), IsSmoothFamily Ψ → (∀ t x, (Ψ t x).re = 0) →
        u ∈ sections e → (∀ t x, HasDerivAt (fun s => Ψ s x) ((u t).1 x) t) →
        (∀ t, (u t).2 = covDeriv (F t) 0 (Ψ t)) →
        (∀ t x, deriv (fun s => (u s).1 x) t = covAdjoint (F t) 0 (u t).2 x +
          ((pathVelocity e F t x).trace + d t) • (u t).1 x) → u = 0 := by
  obtain ⟨C, hC, hpoinc⟩ := exists_l2_le_covDeriv_trivial hnd'
  set K := (C + 1) / 2
  have hK : 0 < K := by positivity
  refine ⟨1 / K, by positivity, fun d dm dp hdc hdm hdp hm0 hδp hp0 Ψ u hΨ hΨre hu hdΨ hb hfun =>
    ?_⟩
  obtain ⟨hξs, hbs, hure, δ₀, hδ₀, hbd⟩ := hu
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure μ := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set ξ : ℝ → M → ℍ[ℝ] := fun t => (u t).1
  replace hξs : IsSmoothFamily ξ := hξs
  have hint : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V},
      Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set ρ : ℝ → M → ℝ := fun t x => (e.transition (F t) x).det⁻¹
  have hρp : ∀ t x, 0 < ρ t x := fun t x => inv_pos.2 (det_transition_pos e (F t) x)
  obtain ⟨hρc, -⟩ := continuous_inv_det_transition hF
  have hρ0 : ∀ t ≤ 0, ∀ x, ρ t x = 1 := fun t ht x => by
    simp [ρ, hleft t ht, transition_self_eq_one]
  have hvol : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : ℝ) (f : M → V),
      ∫ x, f x ∂Manifold.frameVolume (F t).toFun = ∫ x, ρ t x • f x ∂μ :=
    fun t f => integral_frameVolume_pathFrame t f
  have hΨsl : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Ψ t) := contMDiff_slice hΨ
  -- decay
  obtain ⟨C₀, hC₀⟩ := hbd 0 []
  have hdec : ∀ t x, ‖ξ t x‖ ≤ |C₀| * Real.exp (-δ₀ * |t|) ∧
      ∀ a, ‖(u t).2 a x‖ ≤ |C₀| * Real.exp (-δ₀ * |t|) := fun t x =>
    ⟨(hC₀ t trivial x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le),
      fun a => ((hC₀ t trivial x).2 a).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)⟩
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (hΨsl 0).continuous.continuousOn
  set R := |B₀| + 2 * (|C₀| / δ₀)
  have hΨb : ∀ t x, ‖Ψ t x‖ ≤ R := fun t x => by
    have h := norm_sub_zero_time_le hδ₀ (fun s => hdΨ s x) (fun s => (hdec s x).1) t
    have h' := hB₀ x trivial
    have := norm_le_norm_add_norm_sub' (Ψ t x) (Ψ 0 x)
    have := le_abs_self B₀
    simp only [R]
    linarith [norm_sub_rev (Ψ t x) (Ψ 0 x)]
  -- the exponential of the damping
  set E : ℝ → ℝ := fun t => Real.exp (-∫ s in (0 : ℝ)..t, d s)
  have hE : ∀ t, HasDerivAt E (-(d t) * E t) t := fun t => by
    refine (((hdc.integral_hasStrictDerivAt 0 t).hasDerivAt).fun_neg.exp).congr_deriv ?_
    simp only [E]
    ring
  have hEb : ∀ t ≤ -2, E t ≤ E (-2) := fun t ht => by
    refine Real.exp_le_exp.2 ?_
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hdc.intervalIntegrable 0 (-2)) (hdc.intervalIntegrable (-2) t)
    have hleft' : ∫ s in (-2 : ℝ)..t, d s = (t - -2) * dm := by
      rw [intervalIntegral.integral_congr (g := fun _ => dm)
        fun s hs => hdm s (by rw [uIcc_of_ge ht] at hs; exact hs.2)]
      simp
    nlinarith
  have hexp0 : Tendsto (fun t => Real.exp (-δ₀ * |t|)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ₀))
  have hfinal : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} {c : ℝ},
      (∀ t ≤ 0, ‖f t‖ ≤ c * Real.exp (-δ₀ * |t|)) → Tendsto (fun t => E t • f t) atBot (𝓝 0) := by
    intro V _ _ f c hf
    refine squeeze_zero_norm' ?_ (by simpa using (hexp0.const_mul c).const_mul (E (-2)))
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hEb t ht) (by simpa using hf t (by linarith)) (norm_nonneg _)
      (Real.exp_pos _).le
  -- the mean of the function part is zero
  set m : ℝ → ℍ[ℝ] := fun t => ∫ x, ρ t x • ξ t x ∂μ
  have hm : ∀ t, HasDerivAt m (d t • m t) t := hasDerivAt_mean_pureGauge hF hΨ hξs hb hfun
  have hnorm : ∀ t ≤ 0, ‖m t‖ ≤ |C₀| * μ.real univ * Real.exp (-δ₀ * |t|) := fun t ht => by
    refine (norm_integral_le_of_norm_le_const (C := |C₀| * Real.exp (-δ₀ * |t|))
      (ae_of_all _ fun x => ?_)).trans_eq (by ring)
    rw [hρ0 t ht, one_smul]
    exact (hdec t x).1
  have hm0 : ∀ t, m t = 0 := fun t => by
    have hconst : ∀ s, HasDerivAt (fun r => E r • m r) 0 s := fun s =>
      ((hE s).fun_smul (hm s)).congr_deriv (by simp [smul_smul]; module)
    have := tendsto_nhds_unique (tendsto_const_nhds (x := E t • m t) (f := (atBot : Filter ℝ)))
      ((hfinal hnorm).congr fun s => is_const_of_deriv_eq_zero
        (fun r => (hconst r).differentiableAt) (fun r => (hconst r).deriv) s t)
    exact (smul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
  -- the pairing
  set J : ℝ → ℝ := fun t => ∫ x, ρ t x * ⟪Ψ t x, ξ t x⟫ ∂μ
  set G : ℝ → ℝ := fun t => (∫ x, ρ t x * ⟪ξ t x, ξ t x⟫ ∂μ) + l2Inner (F t) (u t).2 (u t).2
  have hG0 : ∀ t, 0 ≤ G t := fun t => add_nonneg
    (integral_nonneg fun x => mul_nonneg (hρp t x).le real_inner_self_nonneg)
    (l2Inner_self_nonneg _)
  have hJ : ∀ t, HasDerivAt J (d t * J t + G t) t :=
    hasDerivAt_pairing_pureGauge hF hΨ hξs hb hfun hdΨ
  have hJb : ∀ t ≤ 0, ‖J t‖ ≤ R * |C₀| * μ.real univ * Real.exp (-δ₀ * |t|) := fun t ht => by
    refine (norm_integral_le_of_norm_le_const (C := R * (|C₀| * Real.exp (-δ₀ * |t|)))
      (ae_of_all _ fun x => ?_)).trans_eq (by ring)
    rw [hρ0 t ht, one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hΨb t x) (hdec t x).1 (norm_nonneg _)
      ((norm_nonneg _).trans (hΨb t x)))
  have hEJ : ∀ t, HasDerivAt (fun s => E s * J s) (E t * G t) t := fun t =>
    ((hE t).fun_mul (hJ t)).congr_deriv (by ring)
  have hmono : Monotone fun s => E s * J s :=
    monotone_of_hasDerivAt_nonneg hEJ fun t => mul_nonneg (Real.exp_pos _).le (hG0 t)
  have hJ0 : ∀ t, 0 ≤ J t := fun t => nonneg_of_mul_nonneg_right
    (le_of_tendsto (by simpa using hfinal hJb)
      ((eventually_le_atBot t).mono fun s hs => hmono hs)) (Real.exp_pos _)
  -- late, by the inequality of Poincaré
  have hlate : ∀ t, 1 ≤ t → J t ≤ K * G t := fun t ht => by
    have hFt := hright t ht
    set ν := Manifold.frameVolume e'.toFun
    have := Manifold.isLocallyFiniteMeasure_frameVolume e'.isFrame
    have := Manifold.isOpenPosMeasure_frameVolume e'.isFrame
    have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
    have hν : ∀ {V : Type} [NormedAddCommGroup V] {f : M → V}, Continuous f → Integrable f ν :=
      fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hv : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V),
        ∫ x, ρ t x • f x ∂μ = ∫ x, f x ∂ν := fun f => by rw [← hvol t f, hFt]
    have hvr : ∀ f : M → ℝ, ∫ x, ρ t x * f x ∂μ = ∫ x, f x ∂ν := fun f => hv f
    have hξt := (contMDiff_slice hξs t).continuous
    have hmean : ∫ x, ξ t x ∂ν = 0 := (hv (ξ t)).symm.trans (hm0 t)
    have hvolp : 0 < ν.real univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero ν univ_nonempty) (measure_ne_top _ _)
    set q := (ν.real univ)⁻¹ • ∫ x, Ψ t x ∂ν
    set ψ : M → ℍ[ℝ] := fun x => Ψ t x - q
    have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := (hΨsl t).sub contMDiff_const
    have hre : ∀ x, (ψ x).re = 0 := fun x => by
      have hint' : (∫ y, Ψ t y ∂ν).re = 0 := by
        let L : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (1 : ℍ[ℝ])
        have hL : ∀ p : ℍ[ℝ], L p = p.re := fun p => by simp [L, Quaternion.inner_def]
        rw [← hL, ← L.integral_comp_comm (hν (hΨsl t).continuous)]
        simp [hL, hΨre t]
      simp [ψ, q, hΨre t x, hint']
    have hψ0 : ∫ x, ψ x ∂ν = 0 := by
      simp only [ψ]
      rw [integral_sub (hν (hΨsl t).continuous) (integrable_const _), integral_const]
      simp [q, smul_smul, mul_inv_cancel₀ hvolp.ne']
    have hdψ : covDeriv e' 0 ψ = (u t).2 := by
      rw [hb t, hFt]
      funext a x
      simp only [covDeriv, Ring.lie_def, Pi.zero_apply, zero_mul, mul_zero, sub_self, add_zero]
      have hd := (((hΨsl t).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℍ[ℝ])) q x)).mfderiv
      simp only [InstantonFloer.Closed.OrientedFrame.deriv, Manifold.frameDeriv]
      erw [hd, sub_zero]
      rfl
    have hP := hpoinc ψ hψs hre hψ0
    rw [hdψ] at hP
    have hJψ : J t = ∫ x, ⟪ψ x, ξ t x⟫ ∂ν := by
      simp only [J, hvr, ψ, inner_sub_left]
      rw [integral_sub (hν ((hΨsl t).continuous.inner hξt)) (hν (continuous_const.inner hξt)),
        integral_inner (hν hξt), hmean, inner_zero_right, sub_zero]
    have hle : ∫ x, ⟪ψ x, ξ t x⟫ ∂ν ≤
        (∫ x, ⟪ψ x, ψ x⟫ ∂ν) / 2 + (∫ x, ⟪ξ t x, ξ t x⟫ ∂ν) / 2 := by
      rw [← integral_div, ← integral_div, ← integral_add
        ((hν (hψs.continuous.inner hψs.continuous)).div_const 2)
        ((hν (hξt.inner hξt)).div_const 2)]
      refine integral_mono (hν (hψs.continuous.inner hξt))
        (((hν (hψs.continuous.inner hψs.continuous)).div_const 2).add
          ((hν (hξt.inner hξt)).div_const 2)) fun x => ?_
      have := real_inner_self_nonneg (x := ψ x - ξ t x)
      rw [inner_sub_sub_self] at this
      beta_reduce
      linarith [real_inner_comm (ψ x) (ξ t x)]
    have hGt : G t = ∫ x, ⟪ξ t x, ξ t x⟫ ∂ν + l2Inner e' (u t).2 (u t).2 := by
      simp only [G, hvr, hFt]
    have hb0 : 0 ≤ l2Inner e' (u t).2 (u t).2 := l2Inner_self_nonneg _
    have hx0 : 0 ≤ ∫ x, ⟪ξ t x, ξ t x⟫ ∂ν := integral_nonneg fun x => real_inner_self_nonneg
    rw [hJψ, hGt]
    simp only [K]
    nlinarith [mul_nonneg hC.le hx0]
  have hincr : MonotoneOn J (Ici 2) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2)
    (fun t _ => (hJ t).continuousAt.continuousWithinAt) (fun t _ => (hJ t).hasDerivWithinAt)
    fun t ht => by
      rw [interior_Ici, mem_Ioi] at ht
      rw [hdp t ht.le]
      have h1 : (1 / K) * J t ≤ G t := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
        linarith [hlate t (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hδp (hJ0 t)]
  have hJlate : ∀ t, 2 ≤ t → J t = 0 := fun t ht => le_antisymm (by
    -- the pairing tends to zero
    have hGlim : Tendsto (fun s => K * G s) atTop (𝓝 0) := by
      have hexp : Tendsto (fun s => Real.exp (-δ₀ * |s|)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp
          (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ₀))
      set ν := Manifold.frameVolume e'.toFun
      have := Manifold.isLocallyFiniteMeasure_frameVolume e'.isFrame
      have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
      refine squeeze_zero_norm' (a := fun s => K * (4 * C₀ ^ 2 * ν.real univ *
        Real.exp (-δ₀ * |s|))) ?_ (by simpa using (hexp.const_mul _).const_mul K)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg hK.le (hG0 s))]
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      have he1 : Real.exp (-δ₀ * |s|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
      have hsq : ∀ p : ℍ[ℝ], ‖p‖ ≤ |C₀| * Real.exp (-δ₀ * |s|) →
          ‖⟪p, p⟫‖ ≤ C₀ ^ 2 * Real.exp (-δ₀ * |s|) := fun p hp => by
        rw [real_inner_self_eq_norm_sq, norm_pow, norm_norm, ← sq_abs C₀]
        refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-δ₀ * |s|)]) (sq_nonneg _)
      have h1 : ∫ x, ρ s x * ⟪ξ s x, ξ s x⟫ ∂μ = ∫ x, ⟪ξ s x, ξ s x⟫ ∂ν := by
        simpa [hright s hs] using (hvol s fun x => ⟪ξ s x, ξ s x⟫).symm
      have h2 : ‖∫ x, ⟪ξ s x, ξ s x⟫ ∂ν‖ ≤ C₀ ^ 2 * Real.exp (-δ₀ * |s|) * ν.real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hsq _ (hdec s x).1)
      have h3 : ‖l2Inner e' (u s).2 (u s).2‖ ≤
          3 * (C₀ ^ 2 * Real.exp (-δ₀ * |s|)) * ν.real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
            hsq _ ((hdec s x).2 a)).trans_eq (by simp)))
      simp only [G, hright s hs, h1]
      linarith [le_abs_self (∫ x, ⟪ξ s x, ξ s x⟫ ∂ν), le_abs_self (l2Inner e' (u s).2 (u s).2),
        Real.norm_eq_abs (∫ x, ⟪ξ s x, ξ s x⟫ ∂ν), Real.norm_eq_abs (l2Inner e' (u s).2 (u s).2)]
    exact ge_of_tendsto hGlim <| by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact (hincr ht (ht.trans hs) hs).trans (hlate s (by linarith [ht.trans hs]))) (hJ0 t)
  have hzero : ∀ t, J t = 0 := fun t => by
    have h := hmono (le_max_left t 2)
    simp only [hJlate _ (le_max_right t 2), mul_zero] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) (hJ0 t)
  have hGz : ∀ t, G t = 0 := fun t => by
    have h := (hJ t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall hzero))
    simpa [hzero t] using h
  funext t
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
    (integral_nonneg fun x => mul_nonneg (hρp t x).le real_inner_self_nonneg)
    (l2Inner_self_nonneg _)).1 (hGz t)
  refine Prod.ext (funext fun x => ?_) ?_
  · have hf : Continuous fun x => ρ t x * ⟪ξ t x, ξ t x⟫ :=
      (hρc.comp (continuous_const.prodMk continuous_id)).mul
        ((contMDiff_slice hξs t).continuous.inner (contMDiff_slice hξs t).continuous)
    have h := congrFun ((hf.ae_eq_iff_eq μ continuous_const).1 ((integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hρp t x).le real_inner_self_nonneg) (hint hf)).1 h1)) x
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hρp t x).ne')
  · exact eq_zero_of_l2Inner_self_eq_zero
      (fun a => (hbs a).continuous.comp (continuous_const.prodMk continuous_id)) h2

end FarTopology.InstantonClosed

end
