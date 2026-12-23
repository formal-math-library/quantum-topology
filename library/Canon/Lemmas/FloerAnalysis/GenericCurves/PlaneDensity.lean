/-
Functionals on test functions of the plane that annihilate the Cauchy-Riemann operator.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.EntireSquare
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Holomorphic densities

A functional on the continuous functions with compact support in an open subset of the plane, which
is bounded in `L^p` and kills the image of `∂_s + i ∂_t`, is the pairing with a holomorphic
function.  By the mean value property this function is bounded by the norm of the functional away
from the boundary.

## Main results

* `FloerAnalysis.GenericCurves.exists_linearMap_density`: continuous densities on closed parts.
* `FloerAnalysis.GenericCurves.eqOn_of_integral_eq`: continuous densities are unique.
* `FloerAnalysis.GenericCurves.exists_holomorphic_density`: the density.
* `FloerAnalysis.GenericCurves.exists_norm_density_le`: its bound.
-/

open Complex Filter MeasureTheory Metric Set Topology
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {O S : Set ℂ}

/-- A function that is continuous on a closed part of an open set, times a test function, is
integrable there. -/
theorem integrableOn_mul_test (hS : IsClosed S) {w : ℂ → ℂ} (hw : ContinuousOn w (O ∩ S))
    (f : continuousTests ℂ O) : IntegrableOn (fun z => w z * (f : ℂ → ℂ) z) S := by
  have h1 : IntegrableOn (fun z => w z * (f : ℂ → ℂ) z) (S ∩ tsupport (f : ℂ → ℂ)) := by
    refine ContinuousOn.integrableOn_compact (f.2.2.1.inter_left hS) ?_
    exact (hw.mono fun z hz => ⟨f.2.2.2 hz.2, hz.1⟩).mul f.2.1.continuousOn
  refine h1.of_forall_sdiff_eq_zero hS.measurableSet fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hz.2 ⟨hz.1, h⟩, mul_zero]

private theorem integrableOn_re_mul_test (hS : IsClosed S) {w : ℂ → ℂ}
    (hw : ContinuousOn w (O ∩ S)) (f : continuousTests ℂ O) :
    IntegrableOn (fun z => (w z * (f : ℂ → ℂ) z).re) S :=
  reCLM.integrable_comp (integrableOn_mul_test hS hw f)

/-- **The pairing with a density** on a closed part of an open set. -/
theorem exists_linearMap_density (hS : IsClosed S) {w : ℂ → ℂ} (hw : ContinuousOn w (O ∩ S)) :
    ∃ l : continuousTests ℂ O →ₗ[ℝ] ℝ, ∀ f : continuousTests ℂ O,
      l f = ∫ z in S, (w z * (f : ℂ → ℂ) z).re :=
  ⟨{  toFun f := ∫ z in S, (w z * (f : ℂ → ℂ) z).re
      map_add' f g := by
        rw [← integral_add (integrableOn_re_mul_test hS hw f) (integrableOn_re_mul_test hS hw g)]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp [mul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp [mul_left_comm, mul_sub] }, fun _ => rfl⟩

/-- **Continuous densities are unique.** -/
theorem eqOn_of_integral_eq (hO : IsOpen O) {η η' : ℂ → ℂ} (hη : ContinuousOn η O)
    (hη' : ContinuousOn η' O) (h : ∀ f : continuousTests ℂ O,
      ∫ z, (η z * (f : ℂ → ℂ) z).re = ∫ z, (η' z * (f : ℂ → ℂ) z).re) : EqOn η η' O := by
  intro z₀ hz₀
  by_contra hne
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  let β : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ : tsupport β ⊆ O := β.tsupport_eq.trans_subset hrO
  have hd : ContinuousOn (fun z => conj (η z - η' z)) O :=
    continuous_conj.comp_continuousOn (hη.sub hη')
  let g : continuousTests ℂ O := ⟨fun z => β z • conj (η z - η' z),
    (β.continuous.continuousOn.smul hd).continuous_of_tsupport_subset hO
      ((tsupport_smul_subset_left β _).trans hβ), β.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left β _).trans hβ⟩
  have h1 (z) : (η z * (g : ℂ → ℂ) z).re - (η' z * (g : ℂ → ℂ) z).re =
      β z * ‖η z - η' z‖ ^ 2 := by
    rw [← sub_re, ← sub_mul, ← normSq_eq_norm_sq]
    show ((η z - η' z) * (β z • conj (η z - η' z))).re = _
    rw [mul_smul_comm, mul_conj, real_smul, ← ofReal_mul, ofReal_re]
  have hi {η : ℂ → ℂ} (hη : ContinuousOn η O) : Integrable fun z => (η z * (g : ℂ → ℂ) z).re := by
    have h2 := integrableOn_re_mul_test isClosed_univ (hη.mono inter_subset_left) g
    rwa [integrableOn_univ] at h2
  have h2 : ∫ z, β z * ‖η z - η' z‖ ^ 2 = 0 := by
    simp only [← h1]
    rw [integral_sub (hi hη) (hi hη'), h g, sub_self]
  have h3 : Continuous fun z => β z * ‖η z - η' z‖ ^ 2 :=
    (β.continuous.continuousOn.mul ((hη.sub hη').norm.pow 2)).continuous_of_tsupport_subset hO
      ((tsupport_mul_subset_left).trans hβ)
  refine (h3.integral_pos_of_hasCompactSupport_nonneg_nonzero β.hasCompactSupport.mul_right
    (fun z => mul_nonneg β.nonneg (sq_nonneg _)) (x := z₀) ?_).ne' h2
  rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), one_mul]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))

variable {l : continuousTests ℂ O →ₗ[ℝ] ℝ}

/-- Near each point there is a holomorphic density. -/
private theorem exists_local_holomorphic_density (hO : IsOpen O) {p : ℝ≥0} (hp : 2 ≤ p) {C : ℝ}
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → ℂ) p volume).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ r > 0, closedBall z₀ r ⊆ O ∧ ∃ η : ℂ → ℂ, DifferentiableOn ℂ η (ball z₀ r) ∧
      ∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ closedBall z₀ r →
        l f = ∫ z, (η z * (f : ℂ → ℂ) z).re := by
  have hmem (f : continuousTests (Fin 1 → ℂ) O) :
      (fun z => (f : ℂ → Fin 1 → ℂ) z 0) ∈ continuousTests ℂ O :=
    ⟨(continuous_apply 0).comp f.2.1, f.2.2.1.comp_left (g := fun v : Fin 1 → ℂ => v 0) rfl,
      (tsupport_comp_subset (g := fun v : Fin 1 → ℂ => v 0) rfl _).trans f.2.2.2⟩
  let l' : continuousTests (Fin 1 → ℂ) O →ₗ[ℝ] ℝ :=
    { toFun f := l ⟨_, hmem f⟩
      map_add' f g := by rw [← map_add]; rfl
      map_smul' c f := by rw [RingHom.id_apply, ← map_smul]; rfl }
  have hl' (f) : |l' f| ≤ max C 0 * (eLpNorm (f : ℂ → Fin 1 → ℂ) p volume).toReal := by
    refine (hl _).trans (mul_le_mul (le_max_left C 0) (le_of_eq ?_) ENNReal.toReal_nonneg
      (le_max_right C 0))
    refine congrArg _ (eLpNorm_congr_norm_ae (.of_forall fun z => ?_))
    rw [Pi.norm_def]
    simp
  obtain ⟨r, hr, hrO, η', hη, h1⟩ := exists_continuous_density (B := 0) hO hp continuousOn_const
    (le_max_right C 0) hl' (fun ξ hξ hξc hξs f hf => by
      refine hker (fun z => ξ z 0) (contDiff_pi.1 hξ 0)
        (hξc.comp_left (g := fun v : Fin 1 → ℂ => v 0) rfl)
        ((tsupport_comp_subset (g := fun v : Fin 1 → ℂ => v 0) rfl _).trans hξs) _ fun z => ?_
      have h2 (v : ℂ) : fderiv ℝ (fun z => ξ z 0) z v = fderiv ℝ ξ z v 0 := by
        rw [fderiv_apply ((hξ.differentiable (by simp)) z)]
        rfl
      show (f : ℂ → Fin 1 → ℂ) z 0 = _
      rw [hf, h2, h2]
      simp) hz₀
  set η := η' 0
  have h2 (f : continuousTests ℂ O) (hf : tsupport (f : ℂ → ℂ) ⊆ closedBall z₀ r) :
      l f = ∫ z, (η z * (f : ℂ → ℂ) z).re := by
    have h3 : tsupport (fun z (_ : Fin 1) => (f : ℂ → ℂ) z) ⊆ tsupport (f : ℂ → ℂ) :=
      tsupport_comp_subset (g := fun (v : ℂ) (_ : Fin 1) => v) rfl _
    refine (h1 ⟨fun z _ => (f : ℂ → ℂ) z, continuous_pi fun _ => f.2.1,
      f.2.2.1.comp_left (g := fun (v : ℂ) (_ : Fin 1) => v) rfl, h3.trans f.2.2.2⟩
      (h3.trans hf)).trans ?_
    simp [η]
  have key (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ ball z₀ r) : Integrable (fun z => η z * wirtingerBar φ z) ∧
        (∫ z, η z * wirtingerBar φ z).re = 0 := by
    have hd := hφ.continuous_fderiv (by simp)
    have h3 : Continuous fun z => fderiv ℝ φ z 1 + I * fderiv ℝ φ z I :=
      (hd.clm_apply continuous_const).add (continuous_const.mul (hd.clm_apply continuous_const))
    have h4 : tsupport (fun z => fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) ⊆ tsupport φ :=
      closure_minimal (fun z hz => by_contra fun h => hz (by
        simp [fderiv_of_notMem_tsupport ℝ h])) (isClosed_tsupport φ)
    have h5 : HasCompactSupport fun z => fderiv ℝ φ z 1 + I * fderiv ℝ φ z I :=
      hφc.of_isClosed_subset (isClosed_tsupport _) h4
    have h6 := h2 ⟨_, h3, h5, h4.trans (hφs.trans (ball_subset_closedBall.trans hrO))⟩
      (h4.trans (hφs.trans ball_subset_closedBall))
    rw [hker φ hφ hφc (hφs.trans (ball_subset_closedBall.trans hrO)) _ fun _ => rfl] at h6
    have h7 : Integrable fun z => η z * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) :=
      ((hη 0).mul h3).integrable_of_hasCompactSupport h5.mul_left
    have h8 (z) : η z * wirtingerBar φ z =
        η z * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) / 2 := by
      rw [wirtingerBar, mul_div_assoc]
    simp only [h8]
    refine ⟨h7.div_const 2, ?_⟩
    rw [integral_div]
    have h9 : (∫ z, η z * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I)).re = 0 :=
      (reCLM.integral_comp_comm h7).symm.trans h6.symm
    simp [h9]
  obtain ⟨k, hk, hηk⟩ := exists_differentiableOn_ae_eq (f := η) isOpen_ball
    ((hη 0).locallyIntegrable.locallyIntegrableOn _) fun φ hφ hφc hφs => by
      have h3 (z) : η z * wirtingerBar (fun z => I * φ z) z = I * (η z * wirtingerBar φ z) := by
        have h4 := (hφ.differentiable (by simp) z).hasFDerivAt.const_mul I
        simp only [wirtingerBar, h4.fderiv]
        simp
        ring
      have h4 := (key (fun z => I * φ z) (contDiff_const.mul hφ) hφc.mul_left
        ((tsupport_mul_subset_right).trans hφs)).2
      simp only [h3] at h4
      rw [integral_const_mul] at h4
      exact Complex.ext (key φ hφ hφc hφs).2 (by simpa using h4)
  exact ⟨r, hr, hrO, η, hk.congr (Measure.eqOn_open_of_ae_eq hηk isOpen_ball
    (hη 0).continuousOn hk.continuousOn), h2⟩

/-- **A functional that kills the Cauchy-Riemann operator** has a holomorphic density. -/
theorem exists_holomorphic_density (hO : IsOpen O) {p : ℝ≥0} (hp : 2 ≤ p) {C : ℝ}
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → ℂ) p volume).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → l f = 0) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w O ∧
      ∀ f : continuousTests ℂ O, l f = ∫ z, (w z * (f : ℂ → ℂ) z).re := by
  choose! r hr hrO η hη h1 using fun z₀ (hz₀ : z₀ ∈ O) =>
    exists_local_holomorphic_density hO hp hl hker hz₀
  have key {z₀ : ℂ} (hz₀ : z₀ ∈ O) : EqOn (fun z => η z z) (η z₀) (ball z₀ (r z₀)) := by
    intro z hz
    have hzO := hrO z₀ hz₀ (ball_subset_closedBall hz)
    refine eqOn_of_integral_eq (isOpen_ball.inter isOpen_ball)
      ((hη z hzO).continuousOn.mono inter_subset_left)
      ((hη z₀ hz₀).continuousOn.mono inter_subset_right) (fun f => ?_)
      ⟨mem_ball_self (hr z hzO), hz⟩
    have h2 := f.2.2.2.trans (inter_subset_left.trans ball_subset_closedBall)
    have h3 := f.2.2.2.trans (inter_subset_right.trans ball_subset_closedBall)
    let g : continuousTests ℂ O := ⟨f, f.2.1, f.2.2.1, h2.trans (hrO z hzO)⟩
    exact (h1 z hzO g h2).symm.trans (h1 z₀ hz₀ g h3)
  have hw : DifferentiableOn ℂ (fun z => η z z) O := fun z₀ hz₀ =>
    (((hη z₀ hz₀).congr (key hz₀)).differentiableAt
      (ball_mem_nhds z₀ (hr z₀ hz₀))).differentiableWithinAt
  refine ⟨_, hw, fun f => ?_⟩
  obtain ⟨m, hm⟩ := exists_linearMap_density isClosed_univ (hw.continuousOn.mono inter_subset_left)
  have h2 : l - m = 0 := eq_zero_of_forall_vanishesNear fun z₀ hz₀ =>
    ⟨r z₀ / 2, half_pos (hr z₀ hz₀), fun f hf => ?_⟩
  · rw [sub_eq_zero.1 h2, hm, setIntegral_univ]
  · rw [LinearMap.sub_apply, hm, setIntegral_univ, sub_eq_zero, h1 z₀ hz₀ f
      (hf.trans (closedBall_subset_closedBall (half_le_self (hr z₀ hz₀).le)))]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (f : ℂ → ℂ)
    · exact congrArg (fun c => (c * (f : ℂ → ℂ) z).re) (key hz₀
        (closedBall_subset_ball (half_lt_self (hr z₀ hz₀)) (hf hz))).symm
    · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The mean value property on a disc. -/
private theorem setIntegral_ball_eq {w : ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : DifferentiableOn ℂ w (closedBall ζ r)) :
    ∫ z in ball ζ r, w z = (π * r ^ 2 : ℝ) • w ζ := by
  have h1 : (fun z => z + ζ) ⁻¹' ball ζ r = ball 0 r := by
    ext z
    simp [dist_eq_norm]
  have h2 := setIntegral_ball_eq_of_differentiableOn (f := fun z => w (z + ζ)) (R := r)
    (hw.comp (by fun_prop) fun z hz => by simpa [dist_eq_norm] using hz) hr
  rw [← h1, (measurePreserving_add_right volume ζ).setIntegral_preimage_emb
    (MeasurableEquiv.addRight ζ).measurableEmbedding, zero_add] at h2
  exact h2

/-- **The bound of a holomorphic density** by the norm of its functional. -/
theorem exists_norm_density_le (p : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, ∀ {O : Set ℂ} {C : ℝ} {l : continuousTests ℂ O →ₗ[ℝ] ℝ} {w : ℂ → ℂ}, 0 ≤ C →
      (∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → ℂ) p volume).toReal) → DifferentiableOn ℂ w O →
      (∀ f, l f = ∫ z, (w z * (f : ℂ → ℂ) z).re) → ∀ ζ, closedBall ζ r ⊆ O → ‖w ζ‖ ≤ C * K := by
  set M : ℝ≥0∞ := volume (closedBall (0 : ℂ) r) ^ (p : ℝ)⁻¹ with hM
  have hM0 : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  have hπ : 0 < π * r ^ 2 := by positivity
  refine ⟨M.toReal / (π * r ^ 2), fun {O C l w} hC hl hw hrep ζ hζ => ?_⟩
  let cut (n : ℕ) (z : ℂ) : ℝ := min 1 (max 0 (n * (r - dist z ζ)))
  have hcut (n) : Continuous (cut n) := by fun_prop
  have hcut0 (n z) : 0 ≤ cut n z := le_min zero_le_one (le_max_left _ _)
  have hcut1 (n z) : cut n z ≤ 1 := min_le_left _ _
  have hout (n) {z} (hz : z ∉ ball ζ r) : cut n z = 0 := by
    have : (n : ℝ) * (r - dist z ζ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 (not_lt.1 hz))
    simp [cut, max_eq_left this]
  have hs (n) (c : ℂ) : tsupport (fun z => cut n z • c) ⊆ closedBall ζ r :=
    closure_minimal (fun z hz => ball_subset_closedBall (by_contra fun h => hz (by
      simp [hout n h]))) isClosed_closedBall
  let f (n : ℕ) : continuousTests ℂ O := ⟨fun z => cut n z • conj (w ζ),
    (hcut n).smul continuous_const, (isCompact_closedBall ζ r).of_isClosed_subset
      (isClosed_tsupport _) (hs n _), (hs n _).trans hζ⟩
  have h1 (n) : l (f n) ≤ C * (‖w ζ‖ * M.toReal) := by
    refine (le_abs_self _).trans ((hl _).trans (mul_le_mul_of_nonneg_left ?_ hC))
    have h2 : eLpNorm (f n : ℂ → ℂ) p volume ≤ M * ENNReal.ofReal ‖w ζ‖ := by
      rw [← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport _).trans (hs n _))]
      refine (eLpNorm_le_of_ae_bound (C := ‖w ζ‖) (.of_forall fun z => ?_)).trans_eq ?_
      · show ‖cut n z • conj (w ζ)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (hcut0 n z), norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcut1 n z)
      · rw [Measure.restrict_apply_univ, Complex.volume_closedBall, hM, Complex.volume_closedBall]
        rfl
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hM0 ENNReal.ofReal_ne_top) h2).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm]
  have h2 : Tendsto (fun n => l (f n)) atTop (𝓝 (π * r ^ 2 * ‖w ζ‖ ^ 2)) := by
    have h3 : IntegrableOn (fun z => w z * conj (w ζ)) (closedBall ζ r) :=
      ((hw.continuousOn.mono hζ).mul continuousOn_const).integrableOn_compact
        (isCompact_closedBall ζ r)
    have h4 : ∫ z, (ball ζ r).indicator (fun z => (w z * conj (w ζ)).re) z =
        π * r ^ 2 * ‖w ζ‖ ^ 2 := by
      rw [integral_indicator measurableSet_ball]
      refine (reCLM.integral_comp_comm (h3.mono_set ball_subset_closedBall)).trans ?_
      rw [integral_mul_const, setIntegral_ball_eq hr (hw.mono hζ), smul_mul_assoc, mul_conj,
        normSq_eq_norm_sq, reCLM_apply, smul_re, ofReal_re, smul_eq_mul]
    rw [← h4]
    simp only [hrep]
    refine tendsto_integral_of_dominated_convergence
      ((closedBall ζ r).indicator fun z => ‖w z * conj (w ζ)‖) (fun n => ?_)
      ((integrable_indicator_iff measurableSet_closedBall).2 h3.norm)
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · have h5 := integrableOn_re_mul_test isClosed_univ
        (hw.continuousOn.mono inter_subset_left) (f n)
      rw [integrableOn_univ] at h5
      exact h5.aestronglyMeasurable
    · show ‖(w z * (cut n z • conj (w ζ))).re‖ ≤ _
      by_cases hz : z ∈ ball ζ r
      · rw [indicator_of_mem (ball_subset_closedBall hz), mul_smul_comm, smul_re, norm_smul,
          Real.norm_of_nonneg (hcut0 n z)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hcut1 n z)).trans (abs_re_le_norm _)
      · rw [hout n hz, zero_smul, mul_zero, zero_re, norm_zero]
        exact indicator_nonneg (fun _ _ => norm_nonneg _) z
    · show Tendsto (fun n => (w z * (cut n z • conj (w ζ))).re) _ _
      by_cases hz : z ∈ ball ζ r
      · rw [indicator_of_mem hz]
        refine tendsto_const_nhds.congr' ?_
        have h5 : 0 < r - dist z ζ := sub_pos.2 hz
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - dist z ζ))
        filter_upwards [eventually_ge_atTop N] with n hn
        have h6 : 1 ≤ (n : ℝ) * (r - dist z ζ) :=
          (div_le_iff₀ h5).1 (hN.le.trans (by exact_mod_cast hn))
        rw [show cut n z = 1 from min_eq_left (h6.trans (le_max_right _ _)), one_smul]
      · simp [hout _ hz, indicator_of_notMem hz]
  have h3 := le_of_tendsto' h2 h1
  rcases (norm_nonneg (w ζ)).eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  · rw [← mul_div_assoc, le_div_iff₀ hπ]
    refine le_of_mul_le_mul_right ?_ h4
    linarith

end FloerAnalysis.GenericCurves
