/-
A holomorphic map of `ℂⁿ` is open at an isolated zero.
-/
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Openness at an isolated zero

For a `C¹` map `f` of a Euclidean space the integral of `ρ (f x - c) det (Df x)` over a ball on
whose boundary `f` is large does not depend on the small vector `c`.  Hence a map with non-negative
Jacobian takes every small value as soon as its Jacobian is positive somewhere where its value is
small, and a holomorphic map with an isolated zero takes every small value near it
(`IsolatedZero.exists_preimage`).

The invariance comes from Milnor's computation of the volume of a deformed ball: a compactly
supported field has zero integral of the Jacobian determinant.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace IsolatedZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The Jacobian integral of a deformation `x + R g x` of the ball does not depend on `R`. -/
theorem integral_det_one_add_smul {g : E → E} (hg : ContDiff ℝ 1 g)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖x + g x‖ ≤ 1) (hsph : ∀ x, ‖x‖ = 1 → g x = 0) {R : ℝ} (hR : 0 < R) :
    ∫ x in ball (0 : E) 1, (1 + R • fderiv ℝ g x).det ∂μ = (μ (ball (0 : E) 1)).toReal := by
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ g x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (hg.continuous_fderiv one_ne_zero).continuousOn
    exact ⟨max B 1, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  set n := Module.finrank ℝ E
  let v : Fin (n + 1) → ℝ := fun i => (i : ℝ) / ((n + 1) * B) / R
  have hv : Function.Injective v := fun i j hij => by
    refine Fin.ext (Nat.cast_injective (R := ℝ) ?_)
    simpa [v, hR.ne', show ((n : ℝ) + 1) * B ≠ 0 by positivity] using hij
  obtain ⟨c, hc1, hc⟩ := Brouwer.exists_det_one_add_eq_sum (E := E) v hv
  have hvB : ∀ i, v i * R * B < 1 := fun i => by
    have : v i * R * B = (i : ℝ) / ((n : ℝ) + 1) := by simp only [v]; field_simp
    rw [this, div_lt_one (by positivity)]
    exact_mod_cast i.isLt
  have hv0 : ∀ i, 0 ≤ v i * R := fun i => by positivity
  have hfun : (fun x => (1 + R • fderiv ℝ g x).det) =
      fun x => ∑ i, c i * (1 + (v i * R) • fderiv ℝ g x).det := funext fun x =>
    (hc _).trans (Finset.sum_congr rfl fun i _ => by rw [smul_smul])
  rw [hfun, integral_finsetSum _ fun i _ =>
    (((Brouwer.continuous_det_one_add_smul_fderiv hg _).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall).const_mul (c i)]
  rw [Finset.sum_congr rfl fun i _ =>
    (integral_const_mul (c i) _).trans (congrArg (c i * ·)
      (Brouwer.integral_det_deformation μ hg hball hsph hB1 hB (hv0 i) (hvB i))),
    ← Finset.sum_mul, hc1, one_mul]

/-- The Jacobian determinant of a field supported in the half ball has integral zero. -/
theorem integral_det_fderiv_eq_zero (hn : 0 < Module.finrank ℝ E) {u : E → E}
    (hu : ContDiff ℝ 1 u) (hsupp : ∀ x, 1 / 2 ≤ ‖x‖ → u x = 0) :
    ∫ x in closedBall (0 : E) 1, (fderiv ℝ u x).det ∂μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  obtain ⟨r₀, hr₀, hball⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x, ‖x‖ ≤ 1 → ‖x + (r₀ • u) x‖ ≤ 1 := by
    refine ⟨1 / (2 * (|C| + 1)), by positivity, fun x hx => ?_⟩
    rw [Pi.smul_apply]
    by_cases h : 1 / 2 ≤ ‖x‖
    · simpa [hsupp x h] using hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul]
    have h1 : ‖u x‖ / (2 * (|C| + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hC x (mem_closedBall_zero_iff.2 hx), le_abs_self C]
    linarith
  have hg : ContDiff ℝ 1 (r₀ • u) := hu.const_smul r₀
  have hsph : ∀ x, ‖x‖ = 1 → (r₀ • u) x = 0 := fun x hx => by
    simp [hsupp x (by rw [hx]; norm_num)]
  set n := Module.finrank ℝ E
  set V := (μ (ball (0 : E) 1)).toReal
  let I : ℝ → ℝ := fun s => ∫ x in closedBall (0 : E) 1, (s • 1 + fderiv ℝ (r₀ • u) x).det ∂μ
  have hI : Continuous I := continuous_parametric_integral_of_continuous
    (f := fun (s : ℝ) (x : E) => (s • 1 + fderiv ℝ (r₀ • u) x).det)
    (ContinuousLinearMap.continuous_det.comp
      ((continuous_fst.smul continuous_const).add
        ((hg.continuous_fderiv one_ne_zero).comp continuous_snd))) (isCompact_closedBall _ _)
  have hscale : ∀ (a : ℝ) (A : E →L[ℝ] E), (a • A).det = a ^ n * A.det := fun a A => by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, n]
  have hae : closedBall (0 : E) 1 =ᵐ[μ] ball (0 : E) 1 :=
    (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball μ 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hIs : ∀ s, 0 < s → I s = s ^ n * V := fun s hs => by
    simp only [I, V]
    rw [← integral_det_one_add_smul (μ := μ) hg hball hsph (inv_pos.2 hs),
      ← setIntegral_congr_set hae, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    rw [← hscale, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hI0 : I 0 = 0 := by
    have h1 : Tendsto I (𝓝[>] 0) (𝓝 (I 0)) := hI.continuousWithinAt
    have h2 : Tendsto I (𝓝[>] 0) (𝓝 (0 ^ n * V)) :=
      ((((continuous_pow n).mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun s hs => (hIs s hs).symm)
    rw [tendsto_nhds_unique h1 h2, zero_pow hn.ne', zero_mul]
  have hg' : ∀ x, fderiv ℝ (r₀ • u) x = r₀ • fderiv ℝ u x := fun x =>
    fderiv_const_smul ((hu.differentiable one_ne_zero) x) r₀
  simp only [I, zero_smul, zero_add, hg', hscale, integral_const_mul] at hI0
  exact (mul_eq_zero.1 hI0).resolve_left (pow_ne_zero _ hr₀.ne')

variable {f : E → E} {δ : ℝ}

/-- The derivative of a translated weight in the direction of the translation integrates to zero
against the Jacobian of `f`. -/
theorem integral_fderiv_weight (hn : 0 < Module.finrank ℝ E) (hf : ContDiff ℝ 1 f) {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hlarge : ∀ y, δ ≤ ‖y‖ → ρ y = 0)
    (hfar : ∀ x, 1 / 16 ≤ ‖x‖ → ‖x‖ ≤ 1 / 2 → δ < ‖f x‖) (h : E) :
    ∫ x in closedBall (0 : E) 1,
      (closedBall (0 : E) (1 / 8)).indicator (fun x => fderiv ℝ ρ (f x) h * (fderiv ℝ f x).det) x
        ∂μ = 0 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  let l : E →L[ℝ] ℝ := (‖h‖ ^ 2)⁻¹ • innerSL ℝ h
  have hlh : l h = 1 := by
    simp [l, hh]
  let χ : ContDiffBump (0 : E) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let w : E → E := fun y => ρ y • h + (y - l y • h)
  let u : E → E := fun x => χ x • w (f x)
  have hw : ContDiff ℝ 1 w :=
    (hρ.smul contDiff_const).add (contDiff_id.sub (l.contDiff.smul contDiff_const))
  have hu : ContDiff ℝ 1 u := χ.contDiff.smul (hw.comp hf)
  have hzero := integral_det_fderiv_eq_zero (μ := μ) hn hu fun x hx => by
    simp [u, χ.zero_of_le_dist (show (3 : ℝ) / 8 ≤ dist x 0 by rw [dist_zero_right]; linarith)]
  rw [← hzero]
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  by_cases hx : ‖x‖ < 1 / 4
  · have hev : u =ᶠ[𝓝 x] w ∘ f := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      simp [u, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_of_lt hy))]
    have hd : HasFDerivAt w ((fderiv ℝ ρ (f x)).smulRight h +
        (ContinuousLinearMap.id ℝ E - l.smulRight h)) (f x) :=
      ((hρ.differentiable one_ne_zero (f x)).hasFDerivAt.smul_const h).add
        ((hasFDerivAt_id (f x)).sub (l.hasFDerivAt.smul_const h))
    have hdet : ((fderiv ℝ ρ (f x)).smulRight h +
        (ContinuousLinearMap.id ℝ E - l.smulRight h)).det = fderiv ℝ ρ (f x) h := by
      have e : (((fderiv ℝ ρ (f x)).smulRight h +
          (ContinuousLinearMap.id ℝ E - l.smulRight h) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          LinearMap.transvection (((fderiv ℝ ρ (f x) - l : E →L[ℝ] ℝ)) : E →ₗ[ℝ] ℝ) h := by
        refine LinearMap.ext fun v => ?_
        simp [LinearMap.transvection.apply, sub_smul]
        abel
      rw [ContinuousLinearMap.det, e, LinearMap.transvection.det]
      simp [hlh]
    rw [hev.fderiv_eq, (hd.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv,
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rw [← ContinuousLinearMap.det, ← ContinuousLinearMap.det, hdet]
    by_cases hx8 : x ∈ closedBall (0 : E) (1 / 8)
    · rw [indicator_of_mem hx8]
    · rw [indicator_of_notMem hx8]
      rw [mem_closedBall_zero_iff, not_le] at hx8
      have hρ0 : ρ =ᶠ[𝓝 (f x)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (hfar x (by linarith) (by linarith))] with y hy using hlarge y (le_of_lt hy)
      simp [hρ0.fderiv_eq]
  · rw [not_lt] at hx
    rw [indicator_of_notMem (by rw [mem_closedBall_zero_iff]; linarith)]
    have hlu : (fun y => l (u y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 : ℝ) / 16 < ‖x‖ by linarith)] with y hy
      by_cases hy2 : ‖y‖ ≤ 1 / 2
      · simp [u, w, hlarge _ (hfar y (le_of_lt hy) hy2).le, hlh]
      · simp [u, χ.zero_of_le_dist (show (3 : ℝ) / 8 ≤ dist y 0 by
          rw [dist_zero_right]; linarith)]
    have hd := (l.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [show (l ∘ u) = fun y => l (u y) from rfl, hlu.fderiv_eq] at hd
    symm
    by_contra hne
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero _ hne).surjective h
    have := congrArg (fun L : E →L[ℝ] ℝ => L v) hd
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
      ContinuousLinearMap.comp_apply] at this
    rw [show fderiv ℝ u x v = h from hv, hlh] at this
    exact zero_ne_one this

omit [MeasurableSpace E] [BorelSpace E] in
/-- A map with non-negative Jacobian takes every small value if its Jacobian is positive at a
point with small value. -/
theorem exists_preimage_of_det_nonneg (hn : 0 < Module.finrank ℝ E) (hf : ContDiff ℝ 1 f)
    (hδ : 0 < δ) (hfar : ∀ x, 1 / 16 ≤ ‖x‖ → ‖x‖ ≤ 1 / 2 → δ < ‖f x‖)
    (hnn : ∀ x ∈ closedBall (0 : E) (1 / 8), 0 ≤ (fderiv ℝ f x).det)
    {w : E} (hw : ‖w‖ < 1 / 8) (hfw : ‖f w‖ < δ / 3) (hpos : 0 < (fderiv ℝ f w).det)
    {c : E} (hc : ‖c‖ < δ / 3) : ∃ x, ‖x‖ ≤ 1 / 8 ∧ f x = c := by
  borelize E
  let μ : Measure E := volume
  by_contra! hne
  set S := closedBall (0 : E) (1 / 8)
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ x ∈ S, η ≤ ‖f x - c‖ := by
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn ⟨w, mem_closedBall_zero_iff.2 hw.le⟩
      (hf.continuous.sub continuous_const).norm.continuousOn
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hne x₀ (mem_closedBall_zero_iff.1 hx₀))),
      fun x hx => hmin hx⟩
  set σ := min η (δ / 3) with hσdef
  have hσ : 0 < σ := lt_min hη (by positivity)
  let φ : ContDiffBump (0 : E) := ⟨σ / 2, σ, half_pos hσ, half_lt_self hσ⟩
  have hφ : ContDiff ℝ 1 φ := φ.contDiff
  set J : E → ℝ := fun x => (fderiv ℝ f x).det
  have hJ : Continuous J :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  set h := f w - c
  let G : ℝ → E → ℝ := fun s x => fderiv ℝ φ (f x - (c + s • h)) h * J x
  have hG : Continuous (Function.uncurry G) := by
    refine Continuous.mul ?_ (hJ.comp continuous_snd)
    exact ((hφ.continuous_fderiv one_ne_zero).comp ((hf.continuous.comp continuous_snd).sub
      (continuous_const.add (continuous_fst.smul continuous_const)))).clm_apply continuous_const
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∫ x in S, G s x ∂μ = 0 := fun s hs => by
    set a := c + s • h
    have ha : ‖a‖ < δ / 3 := by
      have : a = (1 - s) • c + s • f w := by
        simp only [a, h, sub_smul, one_smul, smul_sub]; abel
      rw [this]
      refine mem_ball_zero_iff.1 (convex_ball (0 : E) (δ / 3) (mem_ball_zero_iff.2 hc)
        (mem_ball_zero_iff.2 hfw) (by linarith [hs.2]) hs.1 (by ring))
    have hρ : ContDiff ℝ 1 fun y => φ (y - a) := hφ.comp (contDiff_id.sub contDiff_const)
    have hlarge : ∀ y, δ ≤ ‖y‖ → φ (y - a) = 0 := fun y hy => φ.zero_of_le_dist <| by
      rw [dist_zero_right]
      show σ ≤ _
      linarith [norm_sub_norm_le y a, min_le_right η (δ / 3)]
    have h0 := integral_fderiv_weight (μ := μ) hn hf hρ hlarge hfar h
    rw [setIntegral_indicator measurableSet_closedBall,
      inter_eq_right.2 (closedBall_subset_closedBall (by norm_num))] at h0
    simpa only [G, J, a, S, fderiv_comp_sub] using h0
  have hFTC : ∀ x, ∫ s in (0 : ℝ)..1, G s x = (φ (f x - c) - φ (f x - f w)) * J x := fun x => by
    have hd : ∀ s, HasDerivAt (fun s : ℝ => -(φ (f x - (c + s • h)) * J x)) (G s x) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => f x - (c + s • h)) (-h) s := by
        simpa using (((hasDerivAt_id s).smul_const h).const_add c).const_sub (f x)
      refine (((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1).mul_const
        (J x)).neg.congr_deriv ?_
      simp [G]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simp [h]
    ring
  have hswap : ∫ x in S, (φ (f x - c) - φ (f x - f w)) * J x ∂μ = 0 := by
    simp only [← hFTC, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap (f := G) ?_]
    · exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => hzero s (Ioc_subset_Icc_self hs)
    · rw [Measure.prod_restrict]
      exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod hS)).mono_set
        (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hc0 : ∀ x ∈ S, φ (f x - c) = 0 := fun x hx => φ.zero_of_le_dist <| by
    rw [dist_zero_right]
    exact (min_le_left _ _).trans (hηle x hx)
  rw [setIntegral_congr_fun measurableSet_closedBall
    (show EqOn (fun x => (φ (f x - c) - φ (f x - f w)) * J x) (fun x => -(φ (f x - f w) * J x)) S
      from fun x hx => by simp [hc0 x hx]), integral_neg, neg_eq_zero] at hswap
  refine (ne_of_gt ?_) hswap
  have hcont : Continuous fun x => φ (f x - f w) * J x :=
    (φ.continuous.comp (hf.continuous.sub continuous_const)).mul hJ
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx => mul_nonneg φ.nonneg (hnn x hx))
    (hcont.continuousOn.integrableOn_compact hS)]
  refine lt_of_lt_of_le (IsOpen.measure_pos μ
    ((hcont.isOpen_preimage _ (isOpen_compl_singleton (x := (0 : ℝ)))).inter isOpen_ball)
    ⟨w, ?_, mem_ball_zero_iff.2 hw⟩) (measure_mono
        (inter_subset_inter_right _ ball_subset_closedBall))
  simp [φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hσ).le), J, hpos.ne']

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Openness at an isolated zero**, for a map holomorphic on an open set around the zero. -/
theorem exists_preimage_of_contDiffOn {f : F → F} {O : Set F} (hO : IsOpen O)
    (hf : ContDiffOn ℂ 1 f O) {a : F} (haO : a ∈ O) (ha : f a = 0)
    (hiso : ∀ᶠ x in 𝓝[≠] a, f x ≠ 0) {U : Set F} (hU : U ∈ 𝓝 a) : f '' U ∈ 𝓝 0 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · refine mem_of_superset univ_mem fun y _ => ⟨a, mem_of_mem_nhds hU, Subsingleton.elim _ _⟩
  let : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := inferInstance
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨R, hR, hRO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds haO)
  let χ : ContDiffBump a := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let F' : F → F := fun x => χ x • f x
  have hF' : ContDiff ℝ 1 F' := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ O
    · exact χ.contDiff.contDiffAt.smul
        ((hf.contDiffAt (hO.mem_nhds hx)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (fun h => hx (hRO h))] with y hy
      simp [F', χ.zero_of_le_dist (not_le.1 fun h => hy (mem_closedBall.2 h)).le]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hU
    (eventually_nhdsWithin_iff.1 hiso)) (ball_mem_nhds a (half_pos hR)))
  have hF'eq : ∀ x ∈ ball a r, F' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds (hball hx).2] with z hz
    simp [F', χ.one_of_mem_closedBall (mem_closedBall.2 (mem_ball.1 hz).le)]
  have hF'val : ∀ x ∈ ball a r, F' x = f x := fun x hx => (hF'eq x hx).eq_of_nhds
  have hdiff : ∀ x ∈ ball a r, DifferentiableAt ℂ f x := fun x hx =>
    (hf.contDiffAt (hO.mem_nhds (hRO (mem_closedBall.2
      ((mem_ball.1 (hball hx).2).trans (half_lt_self hR)).le)))).differentiableAt one_ne_zero
  obtain ⟨k, hk, hkin⟩ : ∃ k : ℝ, 0 < k ∧ ∀ y, ‖y‖ ≤ 1 / 2 → a + e.symm (k • y) ∈ ball a r := by
    refine ⟨r / (‖e.symm.toContinuousLinearMap‖ + 1), by positivity, fun y hy => ?_⟩
    rw [mem_ball, dist_self_add_left, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have := e.symm.toContinuousLinearMap.le_opNorm y
    rw [ContinuousLinearEquiv.coe_coe] at this
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    refine mul_lt_mul_of_pos_left ?_ hr
    nlinarith [norm_nonneg y, norm_nonneg e.symm.toContinuousLinearMap]
  let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → F := fun y => a + e.symm (k • y)
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] F :=
    k • (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] F)
  have hφd : ∀ y, HasFDerivAt φ L y := fun y => by
    simpa [φ, L, map_smul] using ((e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] F)
      |>.hasFDerivAt.const_smul k).const_add a
  have hφc : ContDiff ℝ 1 φ := contDiff_const.add (e.symm.contDiff.comp (contDiff_id.const_smul k))
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ y, 1 / 16 ≤ ‖y‖ → ‖y‖ ≤ 1 / 2 → 2 * δ ≤ ‖e (F' (φ y))‖ := by
    let C := closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (1 / 2) ∩
      {y | 1 / 16 ≤ ‖y‖}
    have hC : IsCompact C := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
    rcases C.eq_empty_or_nonempty with hem | hne
    · exact ⟨1, one_pos, fun y h1 h2 =>
        absurd (show y ∈ C from ⟨mem_closedBall_zero_iff.2 h2, h1⟩) (hem ▸ notMem_empty y)⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hC.exists_isMinOn hne
      (e.continuous.comp (hF'.continuous.comp hφc.continuous)).norm.continuousOn
    have hpos : 0 < ‖e (F' (φ y₀))‖ := by
      refine norm_pos_iff.2 fun h => ?_
      refine (hball (hkin y₀ (mem_closedBall_zero_iff.1 hy₀.1))).1.2 ?_
        (by rw [← hF'val _ (hkin y₀ (mem_closedBall_zero_iff.1 hy₀.1))]
            exact e.map_eq_zero_iff.1 h)
      intro h0
      have h16 : (1 : ℝ) / 16 ≤ ‖y₀‖ := hy₀.2
      rw [mem_singleton_iff, add_eq_left, e.symm.map_eq_zero_iff, smul_eq_zero_iff_right hk.ne']
        at h0
      rw [h0, norm_zero] at h16
      linarith
    refine ⟨_, half_pos hpos, fun y h1 h2 => ?_⟩
    have h3 : ‖e (F' (φ y₀))‖ ≤ ‖e (F' (φ y))‖ :=
      hmin (show y ∈ C from ⟨mem_closedBall_zero_iff.2 h2, h1⟩)
    linarith
  have hmem : ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (δ / 3) ∈ 𝓝 (e 0) := by
    rw [map_zero]
    exact ball_mem_nhds _ (by positivity)
  refine mem_of_superset (e.continuous.continuousAt hmem) fun c hc => ?_
  by_contra hne
  rw [mem_preimage, mem_ball_zero_iff] at hc
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ y, ‖y‖ ≤ 1 / 8 → η ≤ ‖e (F' (φ y)) - e c‖ := by
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (1 / 8)).exists_isMinOn
      (nonempty_closedBall.2 (by norm_num))
      ((e.continuous.comp (hF'.continuous.comp hφc.continuous)).sub
        continuous_const).norm.continuousOn
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => hne ⟨φ y₀, ?_, (hF'val _ (hkin y₀
      ((mem_closedBall_zero_iff.1 hy₀).trans (by norm_num)))).symm.trans (e.injective h)⟩),
      fun y hy => hmin (mem_closedBall_zero_iff.2 hy)⟩
    exact (hball (hkin y₀ ((mem_closedBall_zero_iff.1 hy₀).trans (by norm_num)))).1.1
  set D := fderiv ℂ f a
  set B := ‖(e : F →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))‖
  obtain ⟨ε, ⟨hε0, hε⟩, hεev⟩ : ∃ ε ∈ Ioo (0 : ℝ) (min δ η / (B * r + 1)),
      ¬ Module.End.HasEigenvalue (D : F →ₗ[ℂ] F) (-(ε : ℂ)) := by
    obtain ⟨ε, hε, hεn⟩ := ((Ioo_infinite (show (0 : ℝ) < min δ η / (B * r + 1) by
        positivity)).sdiff
      ((Module.End.finite_hasEigenvalue (D : F →ₗ[ℂ] F)).preimage
        (f := fun ε : ℝ => -(ε : ℂ)) (fun x _ y _ h => by simpa using h))).nonempty
    exact ⟨ε, hε, hεn⟩
  let fε : F → F := fun x => F' x + (ε : ℂ) • (x - a)
  have hfε : ∀ x ∈ ball a r,
      HasFDerivAt fε (fderiv ℂ f x + (ε : ℂ) • ContinuousLinearMap.id ℂ F) x := fun x hx =>
    ((hdiff x hx).hasFDerivAt.congr_of_eventuallyEq (hF'eq x hx)).add
      (((hasFDerivAt_id x).sub_const a).const_smul (ε : ℂ))
  have hclose : ∀ y, ‖y‖ ≤ 1 / 2 → ‖e (fε (φ y)) - e (F' (φ y))‖ < min δ η := fun y hy => by
    have h1 := mem_ball.1 (hkin y hy)
    rw [dist_eq_norm] at h1
    rw [← map_sub, add_sub_cancel_left]
    refine lt_of_le_of_lt (e.toContinuousLinearMap.le_opNorm _) ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le, lt_div_iff₀ (by positivity)] at *
    nlinarith [mul_le_mul_of_nonneg_left h1.le (mul_nonneg (norm_nonneg
      (e : F →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))) hε0.le)]
  let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun y => e (fε (φ y))
  have hgdet : ∀ y, ‖y‖ ≤ 1 / 2 → (fderiv ℝ g y).det = k ^ Module.finrank ℝ F * Complex.normSq
      (LinearMap.det ((fderiv ℂ f (φ y) + (ε : ℂ) • ContinuousLinearMap.id ℂ F : F →L[ℂ] F) :
        F →ₗ[ℂ] F)) := fun y hy => by
    have hd : HasFDerivAt g _ y :=
      e.toContinuousLinearMap.hasFDerivAt.comp y
        (((hfε (φ y) (hkin y hy)).restrictScalars ℝ).comp y (hφd y))
    rw [hd.fderiv]
    set T := (fderiv ℂ f (φ y) + (ε : ℂ) • ContinuousLinearMap.id ℂ F : F →L[ℂ] F)
    rw [show Complex.normSq (LinearMap.det (T : F →ₗ[ℂ] F)) =
        LinearMap.det ((T : F →ₗ[ℂ] F).restrictScalars ℝ) by
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]]
    have hcomp : (e.toContinuousLinearMap.comp ((T.restrictScalars ℝ).comp L)).toLinearMap =
        k • (e.toLinearEquiv.toLinearMap.comp
          (((T : F →ₗ[ℂ] F).restrictScalars ℝ).comp e.toLinearEquiv.symm.toLinearMap)) := by
      refine LinearMap.ext fun v => ?_
      simp [L]
    rw [ContinuousLinearMap.det, hcomp, LinearMap.det_smul, LinearMap.det_conj,
      finrank_euclideanSpace_fin]
  obtain ⟨y, hy, hgy⟩ := exists_preimage_of_det_nonneg (f := g) (δ := δ)
    (by rw [finrank_euclideanSpace_fin]; exact Module.finrank_pos)
    (e.contDiff.comp ((hF'.add (((contDiff_id.sub contDiff_const).const_smul (ε : ℂ) :
      ContDiff ℂ 1 fun x : F => (ε : ℂ) • (x - a)).restrict_scalars ℝ)).comp hφc)) hδ
    (fun y h1 h2 => by
      linarith [hfar y h1 h2, (hclose y h2).trans_le (min_le_left _ _),
        norm_le_norm_add_norm_sub' (e (F' (φ y))) (g y), norm_sub_rev (g y) (e (F' (φ y)))])
    (fun y hy => by
      rw [hgdet y ((mem_closedBall_zero_iff.1 hy).trans (by norm_num))]
      exact mul_nonneg (by positivity) (Complex.normSq_nonneg _))
    (w := 0) (by norm_num) (by simp [g, fε, φ, hF'val a (mem_ball_self hr), ha]; positivity)
    (by
      rw [hgdet 0 (by norm_num)]
      refine mul_pos (by positivity) (Complex.normSq_pos.2 fun h => hεev ?_)
      rw [show φ 0 = a by simp [φ]] at h
      obtain ⟨v, hv, hv0⟩ := (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
        |> Submodule.exists_mem_ne_zero_of_ne_bot
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hv0⟩
      have hv' : D v + (ε : ℂ) • v = 0 := hv
      rw [ContinuousLinearMap.coe_coe, neg_smul]
      exact eq_neg_of_add_eq_zero_left hv')
    (c := e c) hc
  linarith [hηle y hy, (hclose y (hy.trans (by norm_num))).trans_le (min_le_right _ _),
    norm_sub_rev (e (F' (φ y))) (g y),
    (show ‖e (F' (φ y)) - e c‖ = ‖e (F' (φ y)) - g y‖ by rw [hgy])]

/-- **Openness at an isolated zero.**  A holomorphic map of a finite-dimensional complex space to
itself takes all small values near an isolated zero. -/
theorem exists_preimage {f : F → F} (hf : ContDiff ℂ 1 f) {a : F} (ha : f a = 0)
    (hiso : ∀ᶠ x in 𝓝[≠] a, f x ≠ 0) {U : Set F} (hU : U ∈ 𝓝 a) : f '' U ∈ 𝓝 0 :=
  exists_preimage_of_contDiffOn isOpen_univ hf.contDiffOn (mem_univ a) ha hiso hU

end IsolatedZero

end
