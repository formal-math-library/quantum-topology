/-
The linearised Reeb flow along the axis of a contact tube.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Canon.Lemmas.EmbeddedContact.Flat.Hessian
import Canon.Lemmas.EmbeddedContact.Flat.ReebVector
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Flat.Linearised.Basic

/-!
# The linearised Reeb flow in a contact tube

In coordinates near a closed orbit in which the contact form is `(1 - H) dt + (x dy - y dx) / 2` the
linearised Reeb flow along the orbit is the linear flow of `i` times the gradient of the quadratic
part of `H`.

## Main results

* `EmbeddedContact.Flat.IsContactTube.isReebTrajectory`: the axis is a Reeb trajectory.
* `EmbeddedContact.Flat.IsContactTube.flowDifferential_eq`: the linearised Reeb flow.
* `EmbeddedContact.Flat.IsContactTube.eq_zero_of_isNondegenerateReeb`: if the Reeb dynamics are
  nondegenerate, then the linear flow has no periodic solutions.
-/

open Complex Filter Manifold3 Topology
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {H : ℝ × ℂ → ℝ}

/-- The derivative of the gradient along the axis. -/
theorem hasFDerivAt_gradient (hH : ContDiff ℝ ∞ H) (h0 : ∀ t, fderiv ℝ H (t, 0) = 0) (t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℂ => gradient (fun w => H (p.1, w)) p.2)
      ((hessian H t).comp (.snd ℝ ℝ ℂ)) (t, 0) := by
  have h1 (p : ℝ × ℂ) : gradient (fun w => H (p.1, w)) p.2 =
      fderiv ℝ H p (0, 1) • 1 + fderiv ℝ H p (0, I) • I := by
    have h2 (w : ℂ) : w = ⟪w, 1⟫ • 1 + ⟪w, I⟫ • I :=
      Complex.ext (by simp [Complex.inner]) (by simp [Complex.inner])
    rw [← inner_gradient hH, ← inner_gradient hH, ← h2]
  have h2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (t, 0)) (t, 0) :=
    ((hH.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _).hasFDerivAt
  have h3 (w : ℂ) := h2.clm_apply (hasFDerivAt_const ((0 : ℝ), w) (t, (0 : ℂ)))
  have h4 : fderiv ℝ (fderiv ℝ H) (t, 0) (1, 0) = 0 :=
    (h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall h0))
  rw [funext h1]
  refine (((h3 1).smul_const 1).add ((h3 I).smul_const I)).congr_fderiv
    (ContinuousLinearMap.ext fun q => ?_)
  have h5 : fderiv ℝ (fderiv ℝ H) (t, 0) q = fderiv ℝ (fderiv ℝ H) (t, 0) (0, q.2) := by
    have h6 : q = q.1 • (1, 0) + (0, q.2) := Prod.ext (by simp) (by simp)
    conv_lhs => rw [h6, map_add, map_smul, h4, smul_zero, zero_add]
  simp [h5, hessian]

theorem gradient_axis (hH : ContDiff ℝ ∞ H) {t : ℝ} (h0 : fderiv ℝ H (t, 0) = 0) :
    gradient (fun w => H (t, w)) 0 = 0 :=
  ext_inner_right ℝ fun v => by
    rw [inner_gradient hH (t, 0), h0, inner_zero_left]
    rfl

/-- The linearisation of the Reeb field along the axis. -/
theorem hasFDerivAt_reebField (hH : ContDiff ℝ ∞ H) (h0 : ∀ t, H (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) (t : ℝ) :
    HasFDerivAt (reebField H)
      ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp (I • (hessian H t).comp (.snd ℝ ℝ ℂ))) (t, 0) := by
  have hG := hasFDerivAt_gradient hH h1 t
  have hG0 := gradient_axis hH (h1 t)
  have hc : HasFDerivAt (𝕜 := ℝ)
      (fun p : ℝ × ℂ => 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2) 0 (t, 0) := by
    simp only [div_eq_mul_inv]
    refine (((hH.differentiable (by simp) _).hasFDerivAt.const_sub 1).fun_add
      ((hasFDerivAt_snd.inner ℝ hG).mul_const 2⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun q => ?_)
    simp [h1, hG0]
  have hi := (hasDerivAt_inv (x := 1 - H (t, 0) + ⟪(0 : ℂ), gradient (fun w => H (t, w)) 0⟫ / 2)
    (by simp [h0])).comp_hasFDerivAt (t, (0 : ℂ)) hc
  have hV := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (t, (0 : ℂ))).prodMk (hG.const_mul I)
  refine (hi.smul hV).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  simp [h0]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {φ : ℝ → M → M}

/-- The velocity of the trajectories that start on a curve, and their variation. -/
theorem modelDeriv_flow (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {σ : ℝ → M}
    (hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ σ) (z : ℝ × ℝ) :
    modelDeriv (fun z : ℝ × ℝ => φ z.1 (σ z.2)) z (1, 0) = Reeb.field hα (φ z.1 (σ z.2)) ∧
      modelDeriv (fun z : ℝ × ℝ => φ z.1 (σ z.2)) z (0, 1) =
        flowDifferential φ z.1 (σ z.2) (modelDeriv σ z.2 1) := by
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun z : ℝ × ℝ => φ z.1 (σ z.2) :=
    hφ.1.comp (contDiff_fst.contMDiff.prodMk (hσ.comp contDiff_snd.contMDiff))
  have hFd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun z : ℝ × ℝ => φ z.1 (σ z.2)) z _ :=
    ((hF z).mdifferentiableAt (by simp)).hasMFDerivAt
  constructor
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => φ t (σ z.2)) z.1 _ :=
      HasMFDerivAt.comp z.1 hFd (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).hasMFDerivAt
    have h2 := hφ.2.2 (σ z.2)
    exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 (h2.1 z.1).hasMFDerivAt) (1 : ℝ)).trans
      (Reeb.eq_field hα (h2.2 z.1))
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3)
        ((fun z : ℝ × ℝ => φ z.1 (σ z.2)) ∘ fun s => (z.1, s)) z.2 _ :=
      HasMFDerivAt.comp z.2 hFd (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (φ z.1) (σ z.2) _ :=
      ((hφ.1.comp (contMDiff_const.prodMk contMDiff_id) (σ z.2)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (φ z.1 ∘ σ) z.2 _ :=
      HasMFDerivAt.comp z.2 h2 ((hσ z.2).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) (1 : ℝ)

namespace IsContactTube

variable {T ρ : ℝ} {Ψ : ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiffAt (h : IsContactTube α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p :=
  h.contMDiffOn.contMDiffAt
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hp)

omit [IsManifold (𝓡 3) ∞ M] in
theorem norm_axis_lt (h : IsContactTube α T ρ Ψ H) (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < ρ := by
  simpa using h.radius_pos

/-- The axis is a Reeb trajectory. -/
theorem isReebTrajectory (h : IsContactTube α T ρ Ψ H) : IsReebTrajectory α fun t => Ψ (t, 0) := by
  have h1 (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (Ψ ∘ fun t => (t, (0 : ℂ))) t _ :=
    HasMFDerivAt.comp t
      ((h.contMDiffAt (h.norm_axis_lt t)).mdifferentiableAt (by simp)).hasMFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (0 : ℂ)).hasMFDerivAt
  refine ⟨fun t => (h1 t).mdifferentiableAt, fun t => ?_⟩
  have h2 : IsReebVector α (Ψ (t, 0)) (modelDeriv Ψ (t, 0)
      ((1 : ℝ)⁻¹ • (1, I * gradient (fun w => H (t, w)) 0))) :=
    h.isReebVector (h.norm_axis_lt t) (by simp [h.apply_zero]) one_ne_zero
  rw [gradient_axis h.contDiff (h.fderiv_zero t), mul_zero, inv_one, one_smul] at h2
  rwa [← show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Ψ (t, 0)) t (1 : ℝ) = modelDeriv Ψ (t, 0) (1, 0) from
    DFunLike.congr_fun (h1 t).mfderiv (1 : ℝ)] at h2

/-- The Reeb flow along the axis. -/
theorem flow_apply [T2Space M] (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α)
    (hφ : IsReebFlow α φ) (t : ℝ) : φ t (Ψ (0, 0)) = Ψ (t, 0) :=
  congrFun (Reeb.trajectory_eq hα hφ (hφ.2.2 (Ψ (0, 0))) h.isReebTrajectory (t₀ := 0) (hφ.2.1 _)) t

/-- The coordinates are a local diffeomorphism along the axis. -/
theorem bijective_modelDeriv (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α) (t : ℝ) :
    Function.Bijective (modelDeriv Ψ (t, 0)) :=
  h.bijective_mfderiv (h.norm_axis_lt t) (hα.1.differentiableWithinAt _) (by simp [h.apply_zero])

/-- The coordinates take the Reeb field of the tube to that of the manifold, near the axis. -/
theorem eventually_modelDeriv (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α) (t : ℝ) :
    ∀ᶠ p in 𝓝 (t, (0 : ℂ)), modelDeriv Ψ p (reebField H p) = Reeb.field hα (Ψ p) := by
  have h1 : ContinuousAt
      (fun p : ℝ × ℂ => 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2) (t, 0) :=
    (continuousAt_const.sub h.contDiff.continuous.continuousAt).add ((continuousAt_snd.inner
      (hasFDerivAt_gradient h.contDiff h.fderiv_zero t).continuousAt).div_const 2)
  have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), ‖p.2‖ < ρ :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (h.norm_axis_lt t)
  filter_upwards [h1.eventually_ne (y := 0) (by simp [h.apply_zero]), h2] with p hp hpρ
  exact Reeb.eq_field hα (h.isReebVector hpρ rfl hp)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the coordinates is periodic. -/
theorem modelDeriv_add_mul (h : IsContactTube α T ρ Ψ H) {t : ℝ} {z : ℂ} (hz : ‖z‖ < ρ) (k : ℤ) :
    modelDeriv Ψ (t + k * T, z) = modelDeriv Ψ (t, z) := by
  let τ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + k * T, p.2)
  have hτ : HasFDerivAt τ (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, z) :=
    ((hasFDerivAt_fst.add_const (k * T)).prodMk hasFDerivAt_snd).congr_fderiv rfl
  have h1 : Ψ ∘ τ =ᶠ[𝓝 (t, z)] Ψ := by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hz]
      with p hp
    exact ((h.eq_iff p (τ p) hp hp).2 ⟨rfl, k, rfl⟩).symm
  refine Eq.trans ?_ h1.mfderiv_eq
  exact (HasMFDerivAt.comp (t, z) ((h.contMDiffAt (p := τ (t, z)) hz).mdifferentiableAt
    (by simp)).hasMFDerivAt hτ.hasMFDerivAt).mfderiv.symm

/-- **The linearised Reeb flow in a contact tube.** -/
theorem flowDifferential_eq [T2Space M] (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α)
    (hφ : IsReebFlow α φ) (hT : T ≠ 0) {Φ : ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v)
      (I * gradient (fun w => quadraticPart H (t, w)) (Φ t v)) t) (t : ℝ) (v : ℂ) :
    flowDifferential φ t (Ψ (0, 0)) (modelDeriv Ψ (0, 0) (0, v)) =
      modelDeriv Ψ (t, 0) (0, Φ t v) := by
  wlog hv : ‖v‖ < ρ generalizing v
  · obtain ⟨c, hc, hcv⟩ := exists_pos_mul_lt h.radius_pos ‖v‖
    have h1 := this (c • v) (by rwa [norm_smul, Real.norm_of_nonneg hc.le, mul_comm])
    have h2 (w : ℂ) : ((0 : ℝ), c • w) = c • (0, w) := by simp
    rw [map_smul (Φ t), h2, h2, map_smul, map_smul, map_smul] at h1
    exact smul_right_injective _ hc.ne' h1
  let σ : ℝ → M := Ψ ∘ fun s => (0, Real.sin s • v)
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ σ := fun s =>
    (h.contMDiffAt ((norm_smul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg v)
      (Real.abs_sin_le_one s)).trans_lt hv))).comp s
      (ContDiff.contMDiff (contDiff_const.prodMk (Real.contDiff_sin.smul contDiff_const)) s)
  have hσ0 : σ 0 = Ψ (0, 0) := by simp [σ]
  have hσ1 : modelDeriv σ 0 1 = modelDeriv Ψ (0, 0) (0, v) := by
    have h0 : ((0 : ℝ), Real.sin 0 • v) = (0, 0) := by simp
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ ((0 : ℝ), Real.sin 0 • v)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (0, 0)) := by
      rw [h0]
      exact ((h.contMDiffAt (h.norm_axis_lt 0)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((Real.hasDerivAt_sin 0).smul_const v)
    refine (DFunLike.congr_fun (HasMFDerivAt.comp (0 : ℝ) h1 h2.hasFDerivAt.hasMFDerivAt).mfderiv
      (1 : ℝ)).trans (congrArg (modelDeriv Ψ (0, 0)) ?_)
    exact (one_smul ℝ _).trans (by simp)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun z : ℝ × ℝ => φ z.1 (σ z.2) :=
    hφ.1.comp (contDiff_fst.contMDiff.prodMk (hσ.comp contDiff_snd.contMDiff))
  choose q hq using fun t => (h.bijective_modelDeriv hα t).2
    (flowDifferential φ t (Ψ (0, 0)) (modelDeriv Ψ (0, 0) (0, v)))
  have hqd (t : ℝ) : HasDerivAt q (0, I * hessian H t (q t).2) t := by
    have hd := hasFDerivAt_reebField h.contDiff h.apply_zero h.fderiv_zero t
    have hΨ : ∀ᶠ p in 𝓝 (t, (0 : ℂ)), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p :=
      eventually_of_mem ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (h.norm_axis_lt t)) fun _ => h.contMDiffAt
    have h1 := Ends.hasDerivAt_variation (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
        (by simp) BoundarylessManifold.isInteriorPoint hΨ (h.bijective_modelDeriv hα t))
      hd.differentiableAt (h.eventually_modelDeriv hα t) hF
      (fun z => (modelDeriv_flow hα hφ hσ z).1) (c := fun t => (t, 0)) (by fun_prop) rfl
      (fun t => by rw [hσ0, h.flow_apply hα hφ]) fun t => by
        rw [hq, (modelDeriv_flow hα hφ hσ _).2, hσ1, hσ0]
    rwa [hd.fderiv] at h1
  obtain ⟨K, hK⟩ := ((periodic_hessian h.periodic).compact_of_continuous hT
    (contDiff_hessian h.contDiff).continuous).isBounded.exists_norm_le
  have hq0 : q 0 = (0, v) := by
    have h0 : φ 0 = id := funext hφ.2.1
    have h1 := hq 0
    rw [flowDifferential, h0, mfderiv_id] at h1
    exact (h.bijective_modelDeriv hα 0).1 h1
  have hd (t : ℝ) : HasDerivAt (fun t => q t - (0, Φ t v))
      (0, I * hessian H t (q t - (0, Φ t v)).2) t := by
    have h1 := (hqd t).sub ((hasDerivAt_const t (0 : ℝ)).prodMk (hΦ t v))
    rw [gradient_quadraticPart h.contDiff] at h1
    exact h1.congr_deriv (by simp [mul_sub])
  have h1 := BoundedLinearEquation.norm_le hd (M := K) (fun t => ?_) t
  · rw [hq0, hΦ0] at h1
    have h2 : q t = (0, Φ t v) := sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using h1))
    rw [← hq, h2]
  · have h2 := hK _ ⟨t, rfl⟩
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul, norm_I, one_mul]
    exact ((hessian H t).le_of_opNorm_le h2 _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le _) ((norm_nonneg _).trans h2))

/-- **Nondegenerate orbits in a contact tube.**  If the Reeb dynamics are nondegenerate, then no
multiple of the period is a period of a non-zero solution of the linear equation. -/
theorem eq_zero_of_isNondegenerateReeb [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hT : 0 < T) (h : IsContactTube α T ρ Ψ H) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v)
      (I * gradient (fun w => quadraticPart H (t, w)) (Φ t v)) t) {k : ℕ} (hk : 0 < k) {v : ℂ}
    (hv : Φ (k * T) v = v) : v = 0 := by
  obtain ⟨φ, hφ, hφn⟩ := hn
  have h1 : Ψ (k * T, 0) = Ψ (0, 0) :=
    ((h.eq_iff (0, 0) (k * T, 0) (h.norm_axis_lt 0) (h.norm_axis_lt _)).2 ⟨rfl, k, by simp⟩).symm
  have h2 : modelDeriv Ψ (k * T, 0) = modelDeriv Ψ (0, 0) := by
    simpa using h.modelDeriv_add_mul (t := 0) (h.norm_axis_lt 0) k
  have h3 := hφn (Ψ (0, 0)) (k * T) (by positivity) ((h.flow_apply hα hφ _).trans h1)
    (modelDeriv Ψ (0, 0) (0, v)) ((h.form_apply (0, 0) (0, v) (h.norm_axis_lt 0)).trans (by simp))
    (by rw [h.flowDifferential_eq hα hφ hT.ne' hΦ0 hΦ, hv, h2])
  exact congrArg Prod.snd ((h.bijective_modelDeriv hα 0).1 (h3.trans (map_zero _).symm))

end IsContactTube

end EmbeddedContact.Flat
