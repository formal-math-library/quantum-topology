/-
The integral of the volume form of the three-sphere over the boundary of a simplex of four-space.
-/
import Canon.Lemmas.Gauge.EnergyQuantization.SphereMap
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Geometry.Manifold.SimplexCollapse
import Canon.Lemmas.Geometry.Manifold.SphericalPeriods

/-!
# The volume form of the sphere over the boundary of a simplex

The pull-back of the volume form of the unit sphere of `ℝ⁴` along the radial projection is
`|y|⁻⁴ ι_y det`.  Let the origin lie in the interior of a positively oriented affine simplex.  Off a
small ball the form is a multiple of the radial primitive of a bump, so by Stokes' formula its
integral over the boundary of the simplex is the integral of the bump divided by its moment: it is
the volume `2π²` of the sphere.

## Main definitions

* `ComparisonTheorems.FramingNumber.angleForm`: the pull-back of the volume form.

## Main results

* `ComparisonTheorems.FramingNumber.sphereForm_comp_fderiv`: it is the pull-back.
* `ComparisonTheorems.FramingNumber.chainIntegral_angleForm_boundary`: the integral is `2π²`.
-/

open Gauge.EnergyQuantization Manifold MeasureTheory RadialCone Set Filter
open scoped ContDiff Topology Real Manifold

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The radial primitive of `g · det` is a primitive. -/
theorem extDeriv_coneForm {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (y : Fin 4 → ℝ) :
    _root_.extDeriv (coneForm g) y = g y • detForm := by
  let Ω : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ := detForm.curryLeft
  have hd : HasFDerivAt (coneForm g)
      (radial g y • Ω + (fderiv ℝ (radial g) y).smulRight (Ω y)) y :=
    ((contDiff_radial hg).differentiable (by simp) y).hasFDerivAt.smul Ω.hasFDerivAt
  have hterm : ∀ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      ((radial g y • Ω + (fderiv ℝ (radial g) y).smulRight (Ω y)) (frame i)) (i.removeNth frame) =
        radial g y + fderiv ℝ (radial g) y (Pi.single i 1) * y i := by
    intro i
    show (-1 : ℤ) ^ (i : ℕ) • (radial g y * detForm (Matrix.vecCons (Pi.single i 1) _) +
      fderiv ℝ (radial g) y (Pi.single i 1) * detForm (Matrix.vecCons y _)) = _
    rw [detForm_vecCons_removeNth, detForm_vecCons_removeNth, Pi.single_eq_same, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hs : ((-1 : ℝ) ^ (i : ℕ)) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (radial g y + fderiv ℝ (radial g) y (Pi.single i 1) * y i) * hs
  have hval : _root_.extDeriv (coneForm g) y frame = g y := by
    rw [_root_.extDeriv, hd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : ∀ (A : (Fin 4 → ℝ) →L[ℝ] ℝ) (v : Fin 4 → ℝ),
        ∑ i, A (Pi.single i 1) * v i = A v := by
      intro A v
      conv_rhs => rw [pi_eq_sum_univ' v]
      simp [mul_comm, map_sum]
    rw [hsum, ← fderiv_radial_self hg y]
    push_cast
    ring
  have hb : ⇑(Pi.basisFun ℝ (Fin 4)) = frame := by
    funext j
    simp [frame]
  have h := (_root_.extDeriv (coneForm g) y).toAlternatingMap.eq_smul_basis_det
    (Pi.basisFun ℝ (Fin 4))
  ext v
  have hv := DFunLike.congr_fun h v
  rw [hb] at hv
  exact hv.trans (congrArg (· * (Pi.basisFun ℝ (Fin 4)).det v) hval)

/-- The bump of radius `r` round the origin of `ℝ⁴`. -/
def ballBump (r : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  radialBump ((∑ i, y i ^ 2) / r ^ 2)

/-- The bump is smooth. -/
theorem contDiff_ballBump (r : ℝ) : ContDiff ℝ ∞ (ballBump r) :=
  contDiff_radialBump.comp ((ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).div_const _)

/-- The bump vanishes off the ball of radius `r`. -/
theorem ballBump_eq_zero {r : ℝ} (hr : 0 < r) {y : Fin 4 → ℝ} (hy : r ^ 2 ≤ ∑ i, y i ^ 2) :
    ballBump r y = 0 :=
  radialBump_eq_zero (le_trans (by norm_num) ((one_le_div (by positivity)).2 hy))

/-- The moment is constant from one on. -/
theorem bumpMoment_eq {c : ℝ} (hc : 1 ≤ c) : bumpMoment c = bumpMoment 1 := by
  have hf : Continuous fun s : ℝ => radialBump (s ^ 2) * s ^ 3 :=
    (contDiff_radialBump.continuous.comp (continuous_pow 2)).mul (continuous_pow 3)
  rw [bumpMoment, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine (add_eq_left.2 ?_).trans rfl
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le hc] at hs
  rw [radialBump_eq_zero (by nlinarith [hs.1]), zero_mul]

/-- The radial integral of the bump off the ball. -/
theorem radial_ballBump {r : ℝ} (hr : 0 < r) {y : Fin 4 → ℝ} (hy : r ^ 2 ≤ ∑ i, y i ^ 2) :
    radial (ballBump r) y = r ^ 4 * bumpMoment 1 * (√(∑ i, y i ^ 2))⁻¹ ^ 4 := by
  set s := √(∑ i, y i ^ 2) with hs
  have hs2 : s ^ 2 = ∑ i, y i ^ 2 := Real.sq_sqrt (le_trans (by positivity) hy)
  have hrs : r ≤ s := Real.le_sqrt_of_sq_le hy
  have hs0 : 0 < s := hr.trans_le hrs
  have hc : s / r ≠ 0 := (div_pos hs0 hr).ne'
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun u : ℝ => radialBump (u ^ 2) * u ^ 3) hc
  rw [mul_zero, mul_one] at h
  have e : ∀ t : ℝ, radialBump ((s / r * t) ^ 2) * (s / r * t) ^ 3 =
      (s / r) ^ 3 * (t ^ 3 * ballBump r (t • y)) := fun t => by
    have h2 : (∑ i, (t • y) i ^ 2) / r ^ 2 = (s / r * t) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs2]
      field_simp
    rw [ballBump, h2]
    ring
  simp only [e] at h
  rw [intervalIntegral.integral_const_mul, smul_eq_mul,
    show ∫ u in (0 : ℝ)..(s / r), radialBump (u ^ 2) * u ^ 3 = bumpMoment (s / r) from rfl,
    bumpMoment_eq ((one_le_div hr).2 hrs)] at h
  change ∫ t in (0 : ℝ)..1, t ^ 3 * ballBump r (t • y) = _
  have h3 : (s / r) ^ 3 ≠ 0 := pow_ne_zero 3 hc
  refine mul_left_cancel₀ h3 (h.trans ?_)
  field_simp

/-- The integral of the bump of radius `r`. -/
theorem integral_ballBump {r : ℝ} (hr : 0 < r) :
    ∫ y, ballBump r y = r ^ 4 * (2 * π ^ 2 * bumpMoment 1) := by
  have h1 : ∫ y : Fin 4 → ℝ, ballBump 1 y = 2 * π ^ 2 * bumpMoment 1 := by
    rw [← integral_radialBump, ← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [ballBump, EuclideanSpace.norm_sq_eq]
  have h2 := Measure.integral_comp_smul (volume : Measure (Fin 4 → ℝ)) (ballBump 1) r⁻¹
  have h3 : ∀ y : Fin 4 → ℝ, ballBump 1 (r⁻¹ • y) = ballBump r y := fun y => by
    simp only [ballBump, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    congr 1
    field_simp
  simp only [h3] at h2
  rw [h2, h1, Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]

/-- The volume form of the sphere does not see multiples of the first vector. -/
theorem detForm_vecCons_add_smul (c : ℝ) (y : Fin 4 → ℝ) (v : Fin 3 → Fin 4 → ℝ) (a : Fin 3 → ℝ) :
    detForm (Matrix.vecCons (c • y) fun j => c • v j + a j • y) =
      c ^ 4 * detForm (Matrix.vecCons y v) := by
  have h1 : detForm (Matrix.vecCons (c • y) fun j => c • v j + a j • y) =
      detForm (fun j => c • Matrix.vecCons y v j) := by
    by_cases hc : c = 0
    · subst hc
      refine (detForm.map_coord_zero (0 : Fin 4) (by simp)).trans
        (detForm.map_coord_zero (0 : Fin 4) (by simp)).symm
    rw [detForm_apply, detForm_apply, Module.Basis.det_apply, Module.Basis.det_apply,
      ← Matrix.det_transpose, ← Matrix.det_transpose (Module.Basis.toMatrix _ _)]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun j => a j / c) 0 rfl
      fun i j => ?_
    induction i using Fin.cases with
    | zero => simp [Module.Basis.toMatrix_apply]
    | succ i =>
      simp [Module.Basis.toMatrix_apply]
      field_simp
  rw [h1]
  refine (detForm.toMultilinearMap.map_smul_univ (fun _ => c) (Matrix.vecCons y v)).trans ?_
  simp

/-- The pull-back of the volume form of the sphere along the radial projection. -/
theorem sphereForm_comp_fderiv {y : Fin 4 → ℝ} (hy : y ≠ 0) (v : Fin 3 → Fin 4 → ℝ) :
    sphereForm ((√(∑ i, y i ^ 2))⁻¹ • y)
        (fun j => fderiv ℝ (fun y : Fin 4 → ℝ => (√(∑ i, y i ^ 2))⁻¹ • y) y (v j)) =
      (√(∑ i, y i ^ 2))⁻¹ ^ 4 * sphereForm y v := by
  have h0 : ∑ i, y i ^ 2 ≠ 0 := fun h => hy (funext fun i =>
    pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).1 h i (Finset.mem_univ i)))
  have hs : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (√(∑ i, y i ^ 2))⁻¹) y := by
    have h : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => ∑ i, y i ^ 2) y := by fun_prop
    exact (h.sqrt h0).inv (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => sq_nonneg _) h0.symm))
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ => (√(∑ i, y i ^ 2))⁻¹ • y) _ y :=
    hs.hasFDerivAt.smul (hasFDerivAt_id y)
  rw [hd.fderiv]
  exact detForm_vecCons_add_smul _ y v _

/-- The pull-back of the volume form of the sphere along the radial projection. -/
def angleForm (y : Fin 4 → ℝ) : (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ :=
  (√(∑ i, y i ^ 2))⁻¹ ^ 4 • sphereForm y

/-- The radial primitive of the bump is a multiple of the angle form off the ball. -/
theorem coneForm_ballBump {r : ℝ} (hr : 0 < r) {y : Fin 4 → ℝ} (hy : r ^ 2 ≤ ∑ i, y i ^ 2) :
    coneForm (ballBump r) y = (r ^ 4 * bumpMoment 1) • angleForm y := by
  rw [coneForm, radial_ballBump hr hy, angleForm, smul_smul]

/-- An affine bijection of `ℝ⁴` maps the interior of the simplex to a neighbourhood of its
image. -/
theorem exists_ball_subset_image {a : Fin 4 → ℝ} {L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)}
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ j, 0 < x₀ j) (hx₁ : ∑ j, x₀ j < 1) (h0 : a + L x₀ = 0) :
    ∃ r > 0, ∀ y : Fin 4 → ℝ, ∑ i, y i ^ 2 < r ^ 2 →
      ∃ x : Fin 4 → ℝ, (∀ j, 0 < x j) ∧ ∑ j, x j < 1 ∧ a + L x = y := by
  have hO : IsOpen {x : Fin 4 → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hn : (fun y => L.symm (y - a)) ⁻¹' {x : Fin 4 → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} ∈
      𝓝 (0 : Fin 4 → ℝ) := by
    refine (L.symm.continuous.comp
      (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
    have e : L.symm (0 - a) = x₀ := by
      rw [← h0, add_sub_cancel_left, L.symm_apply_apply]
    show L.symm (0 - a) ∈ _
    rw [e]
    exact ⟨hx₀, hx₁⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨r, hr, fun y hy => ⟨L.symm (y - a), ?_⟩⟩
  have hy' : y ∈ Metric.ball (0 : Fin 4 → ℝ) r := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro i
    exact abs_lt_of_sq_lt_sq ((Finset.single_le_sum (f := fun j => y j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt hy) hr.le
  obtain ⟨h1, h2⟩ := hball hy'
  exact ⟨h1, h2, by simp⟩

/-- **The volume form of the sphere on the boundary of a simplex.** -/
theorem chainIntegral_angleForm_boundary {a : Fin 4 → ℝ} {L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)}
    (hL : 0 < LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))) {x₀ : Fin 4 → ℝ}
    (hx₀ : ∀ j, 0 < x₀ j) (hx₁ : ∑ j, x₀ j < 1) (h0 : a + L x₀ = 0)
    (hτ : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ fun x => a + L x) :
    chainIntegral 𝓘(ℝ, Fin 4 → ℝ) (coordForm angleForm) (chainBoundary 3
      (Finsupp.single ((SmoothSimplex.standard 4).map hτ) 1)) = 2 * π ^ 2 := by
  obtain ⟨r, hr, hball⟩ := exists_ball_subset_image hx₀ hx₁ h0
  set s := (SmoothSimplex.standard 4).map hτ with hs
  have hκ : 0 < r ^ 4 * bumpMoment 1 := mul_pos (by positivity) bumpMoment_one_pos
  -- the boundary misses the ball
  have hface : ∀ (i : Fin 5) (x : Fin 3 → ℝ), x ∈ affineSimplex 3 →
      r ^ 2 ≤ ∑ j, (s.comap i.succAbove).affine 𝓘(ℝ, Fin 4 → ℝ) x j ^ 2 := by
    intro i x hx
    by_contra hlt
    rw [SmoothSimplex.affine_of_mem _ hx] at hlt
    set u := stdSimplex.map i.succAbove (affineSimplex.toStdSimplex ⟨x, hx⟩) with hu
    obtain ⟨x', h1, h2, h3⟩ := hball _ (not_le.1 hlt)
    have h4 : x' = Fin.tail u.1 := L.injective (add_left_cancel h3)
    have h5 : u.1 i = 0 := map_succAbove_apply_self i _
    have h6 : u.1 0 + ∑ j : Fin 4, u.1 j.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact u.2.2
    subst h4
    induction i using Fin.cases with
    | zero =>
      rw [h5, zero_add] at h6
      exact h2.ne h6
    | succ j => exact (h1 j).ne' h5
  have hcone : chainIntegral 𝓘(ℝ, Fin 4 → ℝ) (coordForm (coneForm (ballBump r)))
      (chainBoundary 3 (Finsupp.single s 1)) = r ^ 4 * bumpMoment 1 *
        chainIntegral 𝓘(ℝ, Fin 4 → ℝ) (coordForm angleForm)
          (chainBoundary 3 (Finsupp.single s 1)) := by
    rw [← chainIntegral_const_smul, chainBoundary_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, chainIntegral_single, chainIntegral_single]
    congr 2
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
    exact DFunLike.congr_fun (coneForm_ballBump hr (hface i x hx)) _
  refine mul_left_cancel₀ hκ.ne' (hcone.symm.trans ?_)
  have hsm : IsSmoothForm 𝓘(ℝ, Fin 4 → ℝ) (coordForm (coneForm (ballBump r))) :=
    (isSmoothForm_self_iff (coneForm (ballBump r))).2
      ((contDiff_radial (contDiff_ballBump r)).smul detForm.curryLeft.contDiff)
  rw [← chainIntegral_extDeriv hsm, extDeriv_self (coneForm (ballBump r)), hs,
    ← pushChain_single hτ]
  refine (chainIntegral_pushChain hτ
    (coordForm (_root_.extDeriv (coneForm (ballBump r)))) _).trans ?_
  refine (chainIntegral_standard _).trans ?_
  have hτd : ∀ x, mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun x => a + L x) x =
      (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) := fun x => by
    rw [mfderiv_eq_fderiv]
    exact (L.hasFDerivAt.const_add a).fderiv
  have hdet : detForm (fun l => L (Pi.single l 1)) =
      LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    have h := (Pi.basisFun ℝ (Fin 4)).det_comp (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      (Pi.basisFun ℝ (Fin 4))
    rw [Module.Basis.det_self, mul_one] at h
    rw [← h, detForm_apply]
    congr 1
    funext j
    simp
  have hval : ∀ x ∈ affineSimplex 4, pullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun x => a + L x)
      (coordForm (_root_.extDeriv (coneForm (ballBump r)))) x (fun l => Pi.single l (1 : ℝ)) =
      LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) * ballBump r (a + L x) := fun x _ => by
    show _root_.extDeriv (coneForm (ballBump r)) (a + L x) (fun l =>
      mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun x => a + L x) x (Pi.single l 1)) = _
    rw [extDeriv_coneForm (contDiff_ballBump r), hτd, ← hdet, mul_comm]
    rfl
  refine (setIntegral_congr_fun (AffineSimplex.isClosed 4).measurableSet hval).trans ?_
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hL.ne'
    have hc : ∫ x, ballBump r (a + L x) =
        ∫ y, ballBump r (a + y) ∂(Measure.map (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) volume) :=
      (integral_map L.continuous.measurable.aemeasurable
        ((contDiff_ballBump r).continuous.comp
          (continuous_const.add continuous_id)).aestronglyMeasurable).symm
    rw [hc, h, integral_smul_measure, integral_add_left_eq_self, integral_ballBump hr,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hL), smul_eq_mul,
      mul_inv_cancel_left₀ hL.ne']
    ring
  · by_contra h
    obtain ⟨x', h1, h2, h3⟩ := hball (a + L x)
      (not_le.1 fun h' => h (ballBump_eq_zero hr h'))
    rw [L.injective (add_left_cancel h3)] at h1 h2
    exact hx ⟨fun j => (h1 j).le, h2.le⟩

end ComparisonTheorems.FramingNumber
