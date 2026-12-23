/-
Weak solutions of equations in the plane that are nearly holomorphic are smooth.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Integrability
import Canon.Lemmas.EmbeddedContact.Nearby.WeakSecond

/-!
# Regularity of weak solutions of nearly holomorphic equations

Let `f` be a function on an open set of the plane with weak derivatives in `L²`, and let
`∂f / ∂s + i ∂f / ∂t = H (z, f, ∂f / ∂s, ∂f / ∂t)` almost everywhere, with a smooth term `H` whose
slope in the derivatives is small.  Then `f` is smooth, after a change on a null set.

The derivatives are in `L⁴`, and so are the second derivatives.  The function and its first
derivatives therefore solve an elliptic system of the first order with continuous unknowns, and such
solutions are smooth.

## Main results

* `FloerAnalysis.exists_forall_contDiffOn_ae_eq`: weak solutions are smooth.
-/

open Complex MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis

open GLUA

/-- Weak derivatives on the plane, in a complex coordinate. -/
theorem integral_smul_dbar_eq {u us ut : ℝ × ℝ → ℂ} (hs : HasWeakPartial univ (1, 0) u us)
    (ht : HasWeakPartial univ (0, 1) u ut) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x : ℂ, φ x • (us (equivRealProdCLM x) + I * ut (equivRealProdCLM x)) =
      -∫ x : ℂ, ((fderiv ℝ φ x 1 : ℂ) + I * fderiv ℝ φ x I) * u (equivRealProdCLM x) := by
  set e := equivRealProdCLM
  set w : ℝ × ℝ → ℝ := fun z => φ (e.symm z) with hw
  have hwc : ContDiff ℝ ∞ w := hφ.comp e.symm.contDiff
  have hws : HasCompactSupport w := hφc.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨i₁, j₁, e₁⟩ := hs w hwc hws (by simp)
  obtain ⟨i₂, j₂, e₂⟩ := ht w hwc hws (by simp)
  simp only [integrableOn_univ, setIntegral_univ] at i₁ j₁ e₁ i₂ j₂ e₂
  have hd : ∀ x v, fderiv ℝ w (e x) (e v) = fderiv ℝ φ x v := fun x v => by
    have := ((hφ.differentiable (by simp) (e.symm (e x))).hasFDerivAt.comp (e x)
      e.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [show fderiv ℝ w (e x) = _ from this]
    simp
  have hm : ∀ F : ℝ × ℝ → ℂ, ∫ x : ℂ, F (e x) = ∫ z, F z := fun F =>
    volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding F
  have e1 : e 1 = (1, 0) := by simp [e]
  have e2 : e I = (0, 1) := by simp [e]
  have l : ∫ x : ℂ, φ x • (us (e x) + I * ut (e x)) = ∫ z, (w z • us z + I * (w z • ut z)) := by
    rw [← hm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hw, e.symm_apply_apply, real_smul]
    ring
  have r : ∫ x : ℂ, ((fderiv ℝ φ x 1 : ℂ) + I * fderiv ℝ φ x I) * u (e x) =
      ∫ z, (fderiv ℝ w z (1, 0) • u z + I * (fderiv ℝ w z (0, 1) • u z)) := by
    rw [← hm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← e1, ← e2, hd, real_smul]
    ring
  rw [l, r, integral_add i₁ (i₂.const_mul I), integral_add j₁ (j₂.const_mul I), integral_const_mul,
    integral_const_mul, e₁, e₂]
  ring

/-- A function in `L²` of compact support with weak derivatives in `L²` is in `L⁴`; if the
derivatives are in `L⁴`, it is almost everywhere equal to a continuous function. -/
theorem memLp_four_of_hasWeakPartial {u us ut : ℝ × ℝ → ℂ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hu : MemLp u 2 volume) (huK : ∀ z ∉ K, u z = 0) (hs : HasWeakPartial univ (1, 0) u us)
    (ht : HasWeakPartial univ (0, 1) u ut) :
    (MemLp us 2 volume → MemLp ut 2 volume → MemLp u 4 volume) ∧
      (MemLp us 4 volume → MemLp ut 4 volume → ∃ w : ℝ × ℝ → ℂ, Continuous w ∧ u =ᵐ[volume] w) := by
  set e := equivRealProdCLM
  have hmp : MeasurePreserving e (volume : Measure ℂ) volume := volume_preserving_equiv_real_prod
  have hmp' : MeasurePreserving e.symm (volume : Measure (ℝ × ℝ)) volume :=
    volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  obtain ⟨R, hR⟩ := (hK.image e.symm.continuous).isBounded.subset_closedBall 0
  have hsupp : (fun x => u (e x)).support ⊆ closedBall 0 R := fun x hx => hR
    ⟨e x, by_contra fun h => hx (huK _ h), e.symm_apply_apply x⟩
  have hv : MemLp (fun x => u (e x)) 2 (volume : Measure ℂ) := hu.comp_measurePreserving hmp
  have hg : ∀ {p : ℝ≥0∞}, MemLp us p volume → MemLp ut p volume →
      MemLp (fun x => us (e x) + I * ut (e x)) p (volume : Measure ℂ) := fun h h' =>
    (h.add (h'.const_mul I)).comp_measurePreserving hmp
  refine ⟨fun h h' => ?_, fun h h' => ?_⟩
  · have := (memLp_four_of_weak_dbar hv (hg h h') hsupp
      fun φ hφ hφc => integral_smul_dbar_eq hs ht hφ hφc).comp_measurePreserving hmp'
    exact this.congr_norm hu.1 (.of_forall fun z => by simp)
  · obtain ⟨w, hw, huw⟩ := exists_continuous_of_weak_dbar hv (hg h h') hsupp
      fun φ hφ hφc => integral_smul_dbar_eq hs ht hφ hφc
    refine ⟨fun z => w (e.symm z), hw.comp e.symm.continuous, ?_⟩
    filter_upwards [hmp'.quasiMeasurePreserving.ae huw] with z hz
    simpa using hz

/-- A real linear map of the complex plane that is near multiplication by `i` satisfies a quadratic
equation without real roots. -/
theorem exists_quadratic {α : ℂ →L[ℝ] ℂ} (h : ∀ w, ‖α w - I * w‖ ≤ 1 / 4 * ‖w‖) :
    ∃ a b : ℝ, b ≠ 0 ∧ ∀ w, α (α w) = (2 * a) • α w - (a ^ 2 + b ^ 2) • w := by
  have h1 := h 1
  have h2 := h I
  rw [mul_one, norm_one, mul_one] at h1
  rw [I_mul_I, norm_I, mul_one] at h2
  set x := (α 1).re
  set y := (α 1).im
  set u := (α I).re
  set v := (α I).im
  have hx : |x| ≤ 1 / 4 := by simpa using (abs_re_le_norm _).trans h1
  have hy : |y - 1| ≤ 1 / 4 := by simpa using (abs_im_le_norm _).trans h1
  have hu : |u + 1| ≤ 1 / 4 := by simpa using (abs_re_le_norm _).trans h2
  have hv : |v| ≤ 1 / 4 := by simpa using (abs_im_le_norm _).trans h2
  rw [abs_le] at hx hy hu hv
  set a := (x + v) / 2 with ha
  have hd : 0 < x * v - y * u - a ^ 2 := by
    have h3 : 3 / 4 * (3 / 4) ≤ y * -u := mul_le_mul (by linarith) (by linarith) (by norm_num)
      (by linarith)
    have h4 : (x - v) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith
  refine ⟨a, √(x * v - y * u - a ^ 2), (Real.sqrt_pos.2 hd).ne', fun w => ?_⟩
  rw [Real.sq_sqrt hd.le]
  have hα : ∀ w : ℂ, α w = w.re • α 1 + w.im • α I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp [re_add_im]]
    rw [map_add, map_smul, map_smul]
  have e1 : (α w).re = w.re * x + w.im * u := by rw [hα w]; simp [x, u]
  have e2 : (α w).im = w.re * y + w.im * v := by rw [hα w]; simp [y, v]
  apply Complex.ext
  · rw [hα (α w)]
    simp only [add_re, sub_re, real_smul, re_ofReal_mul, e1, e2]
    change (w.re * x + w.im * u) * x + (w.re * y + w.im * v) * u = _
    rw [ha]
    ring
  · rw [hα (α w)]
    simp only [add_im, sub_im, real_smul, im_ofReal_mul, e1, e2]
    change (w.re * x + w.im * u) * y + (w.re * y + w.im * v) * v = _
    rw [ha]
    ring

/-- The solution of a nearly holomorphic linear equation for the derivative in `s`. -/
theorem norm_inverse_sub_le {M₁ M₂ : ℂ →L[ℝ] ℂ} (h₁ : ‖M₁‖ ≤ 1 / 16) (h₂ : ‖M₂‖ ≤ 1 / 16) (w : ℂ) :
    ‖Ring.inverse (1 - M₁) (I * w - M₂ w) - I * w‖ ≤ 1 / 4 * ‖w‖ := by
  have hu : IsUnit (1 - M₁) := isUnit_one_sub_of_norm_lt_one (by linarith)
  set y := Ring.inverse (1 - M₁) (I * w - M₂ w)
  have hy : y - M₁ y = I * w - M₂ w :=
    congrArg (fun T : ℂ →L[ℝ] ℂ => T (I * w - M₂ w)) (Ring.mul_inverse_cancel _ hu)
  have e : y - I * w = M₁ (y - I * w) + (M₁ (I * w) - M₂ w) := by
    rw [map_sub]
    linear_combination hy
  have n1 := M₁.le_of_opNorm_le h₁ (y - I * w)
  have n2 := M₁.le_of_opNorm_le h₁ (I * w)
  have n3 := M₂.le_of_opNorm_le h₂ w
  rw [norm_mul, norm_I, one_mul] at n2
  have n4 : ‖y - I * w‖ ≤ ‖M₁ (y - I * w)‖ + (‖M₁ (I * w)‖ + ‖M₂ w‖) := by
    conv_lhs => rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  linarith [norm_nonneg w]

section CutOff

variable {z₀ : ℝ × ℝ} (η : ContDiffBump z₀) {ρ : ℝ} (hη : η.rOut < ρ)
include hη

/-- A cut-off is zero near the edge of the disc. -/
theorem tsupport_bump_subset : tsupport η ⊆ ball z₀ ρ := by
  rw [η.tsupport_eq]
  exact closedBall_subset_ball hη

/-- Functions that are cut off are integrable on the plane. -/
theorem memLp_bump {g : ℝ × ℝ → ℂ} {p : ℝ≥0∞} (hg : MemLp g p (volume.restrict (ball z₀ ρ))) :
    MemLp (fun z => η z • g z) p volume ∧ ∀ v, MemLp (fun z => fderiv ℝ η z v • g z) p volume := by
  have hd : ∀ v, Continuous fun z => fderiv ℝ η z v := fun v =>
    ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ⟨memLp_smul_of_restrict η.continuous η.hasCompactSupport
      (hg.mono_measure (Measure.restrict_mono (tsupport_bump_subset η hη) le_rfl)), fun v =>
    memLp_smul_of_restrict (hd v) (η.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v) (hg.mono_measure
      (Measure.restrict_mono
        ((tsupport_fderiv_apply_subset ℝ v).trans (tsupport_bump_subset η hη)) le_rfl))⟩

/-- The weak derivatives of a function that is cut off. -/
theorem hasWeakPartial_bump {u g : ℝ × ℝ → ℂ} {v : ℝ × ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p (volume.restrict (ball z₀ ρ))) (h : HasWeakPartial (ball z₀ ρ) v u g) :
    HasWeakPartial univ v (fun z => η z • u z) fun z => η z • g z + fderiv ℝ η z v • u z := by
  have := isAddHaarMeasure_plane
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (ball z₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact LP.hasWeakPartial_smul (K := tsupport η) MeasurableSet.univ (subset_univ _)
    (isClosed_tsupport η) (by
      rw [isOpen_ball.interior_eq]
      exact inter_subset_left.trans (tsupport_bump_subset η hη))
    η.contDiff (fun x hx => image_eq_zero_of_notMem_tsupport hx) (hu.locallyIntegrable hp) h

end CutOff

/-- A function in `L⁴` of a disc with weak derivatives in `L⁴` is continuous on the disc of half the
radius, after a change on a null set. -/
theorem exists_continuous_ball {z₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {u a b : ℝ × ℝ → ℂ}
    (hu : MemLp u 4 (volume.restrict (ball z₀ ρ))) (ha : MemLp a 4 (volume.restrict (ball z₀ ρ)))
    (hb : MemLp b 4 (volume.restrict (ball z₀ ρ))) (hs : HasWeakPartial (ball z₀ ρ) (1, 0) u a)
    (ht : HasWeakPartial (ball z₀ ρ) (0, 1) u b) :
    ∃ w : ℝ × ℝ → ℂ, Continuous w ∧ u =ᵐ[volume.restrict (ball z₀ (ρ / 2))] w := by
  have := isAddHaarMeasure_plane
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (ball z₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let η : ContDiffBump z₀ := ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩
  have hη : η.rOut < ρ := by change 3 * ρ / 4 < ρ; linarith
  obtain ⟨w, hwc, huw⟩ := (memLp_four_of_hasWeakPartial η.hasCompactSupport.isCompact
    (memLp_bump η hη (hu.mono_exponent (p := 2) (by norm_num))).1
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    (hasWeakPartial_bump η hη (by norm_num) hu hs)
    (hasWeakPartial_bump η hη (by norm_num) hu ht)).2
    ((memLp_bump η hη ha).1.add ((memLp_bump η hη hu).2 _))
    ((memLp_bump η hη hb).1.add ((memLp_bump η hη hu).2 _))
  refine ⟨w, hwc, ?_⟩
  filter_upwards [ae_restrict_of_ae huw, self_mem_ae_restrict measurableSet_ball] with z hz hzb
  rwa [η.one_of_mem_closedBall (ball_subset_closedBall hzb), one_smul] at hz

section Coefficients

variable (H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ)

/-- The slope of the term in the derivative in `s`. -/
def slopeFst (x : (ℝ × ℝ) × ℂ × ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ H x).comp ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℂ × ℂ × ℂ)).comp
    ((ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)))

/-- The slope of the term in the derivative in `t`. -/
def slopeSnd (x : (ℝ × ℝ) × ℂ × ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ H x).comp ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℂ × ℂ × ℂ)).comp
    ((ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)))

/-- The linearised equation, solved for the derivative in `s`: the coefficient of the derivative in
`t`. -/
def solvedSlope (x : (ℝ × ℝ) × ℂ × ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  (Ring.inverse (1 - slopeFst H x)).comp (I • ContinuousLinearMap.id ℝ ℂ - slopeSnd H x)

variable {H} {U : Set (ℝ × ℝ)} {K ε : ℝ}

/-- The linearised equation, solved for the derivative in `s`. -/
theorem add_solvedSlope_eq {x : (ℝ × ℝ) × ℂ × ℂ × ℂ} (hx : ‖slopeFst H x‖ < 1) {v : ℝ × ℝ}
    {w a b : ℂ} (h : a + I * b = fderiv ℝ H x (v, w, a, b)) :
    a + solvedSlope H x b =
      Ring.inverse (1 - slopeFst H x) (fderiv ℝ H x (v, w, 0, 0)) := by
  have e : (v, w, a, b) = (v, w, 0, 0) + ((0, 0, a, 0) + (0, 0, 0, b) : (ℝ × ℝ) × ℂ × ℂ × ℂ) := by
    simp
  have h1 : fderiv ℝ H x (v, w, 0, 0) =
      (1 - slopeFst H x) a + (I • ContinuousLinearMap.id ℝ ℂ - slopeSnd H x) b := by
    rw [e, map_add, map_add] at h
    simp only [slopeFst, slopeSnd, sub_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination -h
  rw [h1, map_add]
  exact congrArg (· + _) (congrArg (fun T : ℂ →L[ℝ] ℂ => T a)
    (Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hx))).symm

/-- The slopes are small. -/
theorem IsSmallTerm.norm_slope_le (hH : IsSmallTerm U K ε H) {x : (ℝ × ℝ) × ℂ × ℂ × ℂ}
    (hx : x.1 ∈ U) : ‖slopeFst H x‖ ≤ ε ∧ ‖slopeSnd H x‖ ≤ ε := by
  constructor <;> refine ContinuousLinearMap.opNorm_le_bound _ hH.slope_nonneg fun w => ?_
  · simpa [slopeFst, Prod.norm_def] using hH.slope_le x hx (w, 0)
  · simpa [slopeSnd, Prod.norm_def] using hH.slope_le x hx (0, w)

/-- The coefficients are smooth. -/
theorem IsSmallTerm.contDiffOn_slope (hH : IsSmallTerm U K ε H) (hU : IsOpen U) (hε : ε ≤ 1 / 16) :
    ContDiffOn ℝ ∞ (fun x => Ring.inverse (1 - slopeFst H x)) (U ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (solvedSlope H) (U ×ˢ univ) := by
  have hO : IsOpen (U ×ˢ (univ : Set (ℂ × ℂ × ℂ))) := hU.prod isOpen_univ
  have hd := hH.contDiffOn.fderiv_of_isOpen hO (m := ∞) (by simp)
  have h1 : ContDiffOn ℝ ∞ (slopeFst H) (U ×ˢ univ) := hd.clm_comp contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (slopeSnd H) (U ×ˢ univ) := hd.clm_comp contDiffOn_const
  have h3 : ContDiffOn ℝ ∞ (fun x => Ring.inverse (1 - slopeFst H x)) (U ×ˢ univ) := fun x hx => by
    have hu : IsUnit (1 - slopeFst H x) :=
      isUnit_one_sub_of_norm_lt_one (((hH.norm_slope_le hx.1).1.trans hε).trans_lt (by norm_num))
    have h4 := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    exact h4.comp_contDiffWithinAt x ((contDiffOn_const.sub h1) x hx)
  exact ⟨h3, h3.clm_comp (contDiffOn_const.sub h2)⟩

end Coefficients

/-- **Continuous solutions in `W^{1,4}` are smooth near the centre of the disc.** -/
theorem IsDiscSolution.contDiffOn {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ} {z₀ : ℝ × ℝ} {R : ℝ}
    {F Fs Ft : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} {K ε : ℝ} (hF : IsDiscSolution H z₀ R F Fs Ft)
    (hH : IsSmallTerm U K ε H) (hU : IsOpen U) (hR : 0 < R) (hRU : ball z₀ R ⊆ U) {C₂ C₄ : ℝ≥0}
    (h2 : IsCutConstant 2 ε C₂) (h4 : IsCutConstant 4 ε C₄) (hε : ε ≤ 1 / 16) :
    ContDiffOn ℝ ∞ F (ball z₀ (R / 8)) := by
  set D := ball z₀ (R / 4) with hD
  set D' := ball z₀ (R / 8) with hD'
  have hDD : D' ⊆ D := ball_subset_ball (by linarith)
  have hDU : D ⊆ U := (ball_subset_ball (by linarith)).trans hRU
  obtain ⟨A₁, B₁, hA₁, hB₁, ws₁, wt₁, e₁⟩ := hF.exists_second hH hU hR hRU h2 h4 (v := (1, 0))
    (by simp [Prod.norm_def])
  obtain ⟨A₂, B₂, hA₂, hB₂, ws₂, wt₂, e₂⟩ := hF.exists_second hH hU hR hRU h2 h4 (v := (0, 1))
    (by simp [Prod.norm_def])
  simp only [one_smul, zero_smul, add_zero, zero_add] at ws₁ wt₁ e₁ ws₂ wt₂ e₂
  obtain ⟨P, hPc, hP⟩ := exists_continuous_ball (by positivity) (hF.memLp_s.2.restrict _) hA₁ hB₁
    ws₁ wt₁
  obtain ⟨Q, hQc, hQ⟩ := exists_continuous_ball (by positivity) (hF.memLp_t.2.restrict _) hA₂ hB₂
    ws₂ wt₂
  rw [show R / 4 / 2 = R / 8 by ring] at hP hQ
  set O : Set ((ℝ × ℝ) × ℂ × ℂ × ℂ) := D' ×ˢ univ with hO
  have hOo : IsOpen O := isOpen_ball.prod isOpen_univ
  have hOU : O ⊆ U ×ˢ univ := prod_mono (hDD.trans hDU) subset_rfl
  obtain ⟨hβ, hα⟩ := hH.contDiffOn_slope hU hε
  have hd := (hH.contDiffOn.fderiv_of_isOpen (hU.prod isOpen_univ) (m := ∞) (by simp)).mono hOU
  set α := solvedSlope H with hαd
  set β : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ →L[ℝ] ℂ := fun x => Ring.inverse (1 - slopeFst H x) with hβd
  set 𝒜 : (ℝ × ℝ) × ℂ × ℂ × ℂ → (ℂ × ℂ × ℂ) →L[ℝ] ℂ × ℂ × ℂ := fun x =>
    (α x).prodMap ((α x).prodMap (α x)) with h𝒜
  set ℬ : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun x => (x.2.2.1 + α x x.2.2.2,
    β x (fderiv ℝ H x ((1, 0), x.2.2.1, 0, 0)), β x (fderiv ℝ H x ((0, 1), x.2.2.2, 0, 0))) with hℬ
  have hα' := hα.mono hOU
  have hβ' := hβ.mono hOU
  have h𝒜s : ContDiffOn ℝ ∞ 𝒜 O :=
    (ContinuousLinearMap.prodMapL ℝ ℂ ℂ (ℂ × ℂ) (ℂ × ℂ)).contDiff.comp_contDiffOn (hα'.prodMk
      ((ContinuousLinearMap.prodMapL ℝ ℂ ℂ ℂ ℂ).contDiff.comp_contDiffOn (hα'.prodMk hα')))
  have hp : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hℬs : ContDiffOn ℝ ∞ ℬ O :=
    (hp.contDiffOn.add (hα'.clm_apply hq.contDiffOn)).prodMk ((hβ'.clm_apply (hd.clm_apply
      (contDiff_const.prodMk (hp.prodMk contDiff_const)).contDiffOn)).prodMk (hβ'.clm_apply
        (hd.clm_apply (contDiff_const.prodMk (hq.prodMk contDiff_const)).contDiffOn)))
  have hquad : ∀ x ∈ O, ∃ a b : ℝ, b ≠ 0 ∧
      ∀ w, 𝒜 x (𝒜 x w) = (2 * a) • 𝒜 x w - (a ^ 2 + b ^ 2) • w := fun x hx => by
    obtain ⟨n₁, n₂⟩ := hH.norm_slope_le (hOU hx).1
    obtain ⟨a, b, hb, h⟩ := exists_quadratic (α := α x) fun w =>
      norm_inverse_sub_le (n₁.trans hε) (n₂.trans hε) w
    exact ⟨a, b, hb, fun w => Prod.ext (h _) (Prod.ext (h _) (h _))⟩
  have heq : ∀ᵐ z ∂volume.restrict D', (Fs z, A₁ z, A₂ z) +
      𝒜 (z, F z, P z, Q z) (Ft z, B₁ z, B₂ z) = ℬ (z, F z, P z, Q z) := by
    filter_upwards [hP, hQ, ae_restrict_of_ae_restrict_of_subset hDD e₁,
      ae_restrict_of_ae_restrict_of_subset hDD e₂, self_mem_ae_restrict measurableSet_ball]
      with z hPz hQz e₁ e₂ hz
    have n : ‖slopeFst H (z, jet F Fs Ft z)‖ < 1 :=
      ((hH.norm_slope_le (hDU (hDD hz))).1.trans hε).trans_lt (by norm_num)
    have k₁ := add_solvedSlope_eq n e₁
    have k₂ := add_solvedSlope_eq n e₂
    simp only [jet, hPz, hQz] at k₁ k₂ ⊢
    exact Prod.ext rfl (Prod.ext k₁ k₂)
  have hm : ∀ {g : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)}, MemLp g 4 (volume.restrict D) → S ⊆ D' →
      MemLp g 4 (volume.restrict S) := fun hg hS =>
    hg.mono_measure (Measure.restrict_mono (hS.trans hDD) le_rfl)
  have hw : ∀ {v : ℝ × ℝ} {u w g : ℝ × ℝ → ℂ}, u =ᵐ[volume.restrict D'] w →
      HasWeakPartial D v u g → HasWeakPartial D' v w g := fun huw h =>
    (h.mono hDD).congr huw (ae_eq_refl _)
  have := (contDiffOn_of_weak_elliptic (p := 4) (by norm_num) (by simp) isOpen_ball hOo h𝒜s hℬs
    hquad (u := fun z => (F z, P z, Q z)) (gs := fun z => (Fs z, A₁ z, A₂ z))
    (gt := fun z => (Ft z, B₁ z, B₂ z))
    (hF.continuous.prodMk (hPc.prodMk hQc)).continuousOn (fun z hz => ⟨hz, mem_univ _⟩)
    (fun S hS _ => memLp_prodMk (hF.memLp_s.2.restrict _) (memLp_prodMk (hm hA₁ hS) (hm hA₂ hS)))
    (fun S hS _ => memLp_prodMk (hF.memLp_t.2.restrict _) (memLp_prodMk (hm hB₁ hS) (hm hB₂ hS)))
    (HasWeakPartial.prodMk (hF.weak_s.mono (subset_univ _))
      (HasWeakPartial.prodMk (hw hP ws₁) (hw hQ ws₂)))
    (HasWeakPartial.prodMk (hF.weak_t.mono (subset_univ _))
      (HasWeakPartial.prodMk (hw hP wt₁) (hw hQ wt₂))) heq).1
  exact contDiff_fst.comp_contDiffOn this

/-- Cut constants for a slope are cut constants for smaller slopes. -/
theorem IsCutConstant.mono {p : ℝ≥0∞} {ε ε' : ℝ} {C : ℝ≥0} (h : IsCutConstant p ε C) (hε : ε' ≤ ε) :
    IsCutConstant p ε' C := fun χ c hχ hχc hχ1 hc u us ut g hu hus hut hs ht hg h' =>
  h χ c hχ hχc hχ1 hc u us ut g hu hus hut hs ht hg (h'.mono fun z hz hzχ => (hz hzχ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hε (by positivity))))

/-- The growth of a small term. -/
theorem IsSmallTerm.norm_le {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ} {U : Set (ℝ × ℝ)} {K ε : ℝ}
    (hH : IsSmallTerm U K ε H) (hU : IsOpen U) {z : ℝ × ℝ} (hz : z ∈ U) (q : ℂ × ℂ × ℂ) :
    ‖H (z, q)‖ ≤ ‖H (z, 0)‖ + K * ‖q.1‖ + ε * ‖q.2‖ := by
  have h := hH.norm_sub_le hU (convex_singleton z) (singleton_subset_iff.2 hz) (x := (z, 0))
    (y := (z, q)) rfl rfl
  simp only [sub_self, norm_zero, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  linarith [norm_le_norm_add_norm_sub (H (z, 0)) (H (z, q)), norm_sub_rev (H (z, q)) (H (z, 0))]

/-- A solution with derivatives in `L²` is near each point a solution with derivatives in `L⁴`. -/
theorem exists_isDiscSolution {ε₀ : ℝ} (h5 : ∀ (u us ut : ℝ × ℝ → ℂ) (b : ℝ × ℝ → ℝ),
      MemLp u 2 volume → MemLp us 2 volume → MemLp ut 2 volume → HasWeakPartial univ (1, 0) u us →
      HasWeakPartial univ (0, 1) u ut → MemLp b 2 volume → MemLp b 4 volume →
      (∀ᵐ z, ‖us z + I * ut z‖ ≤ b z + ε₀ * (‖us z‖ + ‖ut z‖)) →
        MemLp us 4 volume ∧ MemLp ut 4 volume)
    {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ} {U : Set (ℝ × ℝ)} {K ε : ℝ} (hH : IsSmallTerm U K ε H)
    (hU : IsOpen U) (hε : ε ≤ ε₀) {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (hRU : ball z₀ (3 * R) ⊆ U)
    {f fs ft : ℝ × ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (ball z₀ (3 * R))))
    (hfs : MemLp fs 2 (volume.restrict (ball z₀ (3 * R))))
    (hft : MemLp ft 2 (volume.restrict (ball z₀ (3 * R))))
    (hs : HasWeakPartial (ball z₀ (3 * R)) (1, 0) f fs)
    (ht : HasWeakPartial (ball z₀ (3 * R)) (0, 1) f ft)
    (he : ∀ᵐ z ∂volume.restrict (ball z₀ (3 * R)), fs z + I * ft z = H (z, f z, fs z, ft z)) :
    ∃ F Fs Ft, IsDiscSolution H z₀ R F Fs Ft ∧ f =ᵐ[volume.restrict (ball z₀ R)] F := by
  have := isAddHaarMeasure_plane
  let ζ : ContDiffBump z₀ := ⟨2 * R, 5 * R / 2, by positivity, by linarith⟩
  let η : ContDiffBump z₀ := ⟨R, 3 * R / 2, hR, by linarith⟩
  have hζ : ζ.rOut < 3 * R := by change 5 * R / 2 < 3 * R; linarith
  have hη : η.rOut < 2 * R := by change 3 * R / 2 < 2 * R; linarith
  have hsub : ball z₀ (2 * R) ⊆ ball z₀ (3 * R) := ball_subset_ball (by linarith)
  have hr : ∀ {g : ℝ × ℝ → ℂ}, MemLp g 2 (volume.restrict (ball z₀ (3 * R))) →
      MemLp g 2 (volume.restrict (ball z₀ (2 * R))) := fun hg =>
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  -- the function is in `L⁴`
  have hf4 : MemLp f 4 (volume.restrict (ball z₀ (2 * R))) := by
    have := ((memLp_four_of_hasWeakPartial ζ.hasCompactSupport.isCompact (memLp_bump ζ hζ hf).1
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
      (hasWeakPartial_bump ζ hζ one_le_two hf hs) (hasWeakPartial_bump ζ hζ one_le_two hf ht)).1
      ((memLp_bump ζ hζ hfs).1.add ((memLp_bump ζ hζ hf).2 _))
      ((memLp_bump ζ hζ hft).1.add ((memLp_bump ζ hζ hf).2 _))).restrict (ball z₀ (2 * R))
    refine (memLp_congr_ae ?_).1 this
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    rw [ζ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  -- the bound of the equation
  have hc : ContinuousOn (fun z : ℝ × ℝ => H (z, 0)) U := hH.contDiffOn.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, mem_univ _⟩
  have hηU : tsupport η ⊆ U := (tsupport_bump_subset η hη).trans (hsub.trans hRU)
  obtain ⟨M, hM⟩ := η.hasCompactSupport.isCompact.exists_bound_of_continuousOn (hc.mono hηU)
  set us : ℝ × ℝ → ℂ := fun z => η z • fs z + fderiv ℝ η z (1, 0) • f z with hus
  set ut : ℝ × ℝ → ℂ := fun z => η z • ft z + fderiv ℝ η z (0, 1) • f z with hut
  set b : ℝ × ℝ → ℝ := fun z => M * η z + K * ‖η z • f z‖ +
    (1 + ε) * (‖fderiv ℝ η z (1, 0) • f z‖ + ‖fderiv ℝ η z (0, 1) • f z‖) with hb
  have hus2 : MemLp us 2 volume :=
    (memLp_bump η hη (hr hfs)).1.add ((memLp_bump η hη (hr hf)).2 _)
  have hut2 : MemLp ut 2 volume :=
    (memLp_bump η hη (hr hft)).1.add ((memLp_bump η hη (hr hf)).2 _)
  have hbp : ∀ {p : ℝ≥0∞}, MemLp f p (volume.restrict (ball z₀ (2 * R))) → MemLp b p volume :=
    fun hp => (((η.continuous.memLp_of_hasCompactSupport η.hasCompactSupport).const_mul M).add
      ((memLp_bump η hη hp).1.norm.const_mul K)).add
        ((((memLp_bump η hη hp).2 _).norm.add ((memLp_bump η hη hp).2 _).norm).const_mul _)
  have hu2 := (memLp_bump η hη (hr hf)).1
  have hws := hasWeakPartial_bump η hη one_le_two (hr hf) (hs.mono hsub)
  have hwt := hasWeakPartial_bump η hη one_le_two (hr hf) (ht.mono hsub)
  have hε0 := hH.slope_nonneg
  have hbound : ∀ᵐ z, ‖us z + I * ut z‖ ≤ b z + ε₀ * (‖us z‖ + ‖ut z‖) := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 he] with z he
    by_cases hz : z ∈ tsupport η
    · have e : us z + I * ut z = η z • H (z, f z, fs z, ft z) +
          (fderiv ℝ η z (1, 0) • f z + I * (fderiv ℝ η z (0, 1) • f z)) := by
        rw [← he (((tsupport_bump_subset η hη).trans hsub) hz)]
        simp only [hus, hut, real_smul]
        ring
      have n₁ : ‖η z • H (z, f z, fs z, ft z)‖ ≤
          M * η z + K * ‖η z • f z‖ + ε * (‖η z • fs z‖ + ‖η z • ft z‖) := by
        have h1 := hH.norm_le hU (hηU hz) (f z, fs z, ft z)
        have h2 : ‖(fs z, ft z)‖ ≤ ‖fs z‖ + ‖ft z‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        simp only [norm_smul, Real.norm_of_nonneg (η.nonneg' z)]
        refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add (add_le_add (hM z hz) le_rfl)
          (mul_le_mul_of_nonneg_left h2 hε0))) (η.nonneg' z)).trans_eq ?_
        ring
      have n₂ : ‖η z • fs z‖ ≤ ‖us z‖ + ‖fderiv ℝ η z (1, 0) • f z‖ := by
        simpa [hus] using norm_sub_le (us z) (fderiv ℝ η z (1, 0) • f z)
      have n₃ : ‖η z • ft z‖ ≤ ‖ut z‖ + ‖fderiv ℝ η z (0, 1) • f z‖ := by
        simpa [hut] using norm_sub_le (ut z) (fderiv ℝ η z (0, 1) • f z)
      have n₄ : ‖fderiv ℝ η z (1, 0) • f z + I * (fderiv ℝ η z (0, 1) • f z)‖ ≤
          ‖fderiv ℝ η z (1, 0) • f z‖ + ‖fderiv ℝ η z (0, 1) • f z‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_I, one_mul]
      have n₅ := mul_le_mul_of_nonneg_left (add_le_add n₂ n₃) hε0
      have n₆ := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ ‖us z‖ + ‖ut z‖)
      rw [e, hb]
      refine (norm_add_le _ _).trans ?_
      linarith
    · have h1 : fderiv ℝ η z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz (tsupport_fderiv_subset ℝ h)
      simp [hus, hut, hb, image_eq_zero_of_notMem_tsupport hz, h1]
  obtain ⟨hus4, hut4⟩ := h5 _ us ut b hu2 hus2 hut2 hws hwt (hbp (hr hf)) (hbp hf4) hbound
  obtain ⟨w, hwc, huw⟩ := (memLp_four_of_hasWeakPartial η.hasCompactSupport.isCompact hu2
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]) hws hwt).2 hus4 hut4
  have hwK : ∀ z ∉ tsupport η, w z = 0 := fun z hz => by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := w) (g := fun _ => 0) ?_
      (isClosed_tsupport η).isOpen_compl hwc.continuousOn continuousOn_const hz
    filter_upwards [ae_restrict_of_ae huw,
      self_mem_ae_restrict (isClosed_tsupport η).isOpen_compl.measurableSet] with x hx hxK
    rw [← hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul]
  have h1 : ∀ z ∈ ball z₀ R, η z = 1 ∧ fderiv ℝ η z = 0 := fun z hz => by
    have h2 : η =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact η.one_of_mem_closedBall (ball_subset_closedBall hx)
    exact ⟨h2.eq_of_nhds, by rw [h2.fderiv_eq]; simp⟩
  have hfw : ∀ᵐ z, z ∈ ball z₀ R → f z = w z := huw.mono fun z hz hzR => by
    simpa [(h1 z hzR).1] using hz
  refine ⟨w, us, ut, ⟨hwc, .intro η.hasCompactSupport.isCompact hwK, ⟨hus2, hus4⟩, ⟨hut2, hut4⟩,
    hws.congr (ae_restrict_of_ae huw) (ae_eq_refl _),
    hwt.congr (ae_restrict_of_ae huw) (ae_eq_refl _), ?_⟩,
    (ae_restrict_iff' measurableSet_ball).2 hfw⟩
  filter_upwards [hfw, (ae_restrict_iff' measurableSet_ball).1 he] with z hz he hzR
  have := he (ball_subset_ball (by linarith) hzR)
  simpa [hus, hut, h1 z hzR, ← hz hzR] using this

/-- A property that holds at almost all points near each point. -/
theorem ae_restrict_of_forall_ball {U : Set (ℝ × ℝ)} (hU : IsOpen U) {P : ℝ × ℝ → Prop}
    (h : ∀ z ∈ U, ∃ r > 0, ∀ᵐ w ∂volume.restrict (ball z r), P w) :
    ∀ᵐ w ∂volume.restrict U, P w := by
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun z hz => ?_
  obtain ⟨hzU, hzP⟩ := Classical.not_imp.1 hz
  obtain ⟨r, hr, h⟩ := h z hzU
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at h
  refine ⟨_, ?_, h⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), self_mem_nhdsWithin]
    with w hw hw'
  exact Classical.not_imp.2 ⟨hw, (Classical.not_imp.1 hw').2⟩

/-- A function that is smooth near each point after a change on a null set is smooth after a change
on a null set. -/
theorem exists_contDiffOn_ae_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → V} (h : ∀ z ∈ U, ∃ r > 0, ∃ F : ℝ × ℝ → V,
      ContDiffOn ℝ ∞ F (ball z r) ∧ f =ᵐ[volume.restrict (ball z r)] F) :
    ∃ g : ℝ × ℝ → V, ContDiffOn ℝ ∞ g U ∧ f =ᵐ[volume.restrict U] g := by
  have := isAddHaarMeasure_plane
  choose! r hr F hF hfF using h
  have e : ∀ z ∈ U, ∀ w ∈ ball z (r z) ∩ U, F w w = F z w := fun z hz w hw => by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := ball z (r z) ∩ ball w (r w)) ?_
      (isOpen_ball.inter isOpen_ball)
      ((hF w hw.2).continuousOn.mono inter_subset_right)
      ((hF z hz).continuousOn.mono inter_subset_left) ⟨hw.1, mem_ball_self (hr w hw.2)⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfF w hw.2),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfF z hz)] with x h1 h2
    rw [← h1, h2]
  refine ⟨fun z => F z z, fun z hz => ?_, ae_restrict_of_forall_ball hU fun z hz => ?_⟩
  · have h1 : (fun z => F z z) =ᶠ[𝓝 z] F z := by
      filter_upwards [ball_mem_nhds z (hr z hz), hU.mem_nhds hz] with w hw hwU
      exact e z hz w ⟨hw, hwU⟩
    exact (((hF z hz).contDiffAt (ball_mem_nhds z (hr z hz))).congr_of_eventuallyEq
      h1).contDiffWithinAt
  · obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU z hz
    refine ⟨min (r z) s, lt_min (hr z hz) hs, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _))
      (hfF z hz), self_mem_ae_restrict measurableSet_ball] with w hw hwb
    rw [hw, e z hz w ⟨ball_subset_ball (min_le_left _ _) hwb,
      hsU (ball_subset_ball (min_le_right _ _) hwb)⟩]

/-- **Weak solutions of nearly holomorphic equations are smooth** after a change on a null set, and
solve the equation at every point. -/
theorem exists_forall_contDiffOn_ae_eq : ∃ ε > 0, ∀ {U : Set (ℝ × ℝ)}, IsOpen U →
    ∀ {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ} {K : ℝ}, ContDiffOn ℝ ∞ H (U ×ˢ univ) →
      (∀ x : (ℝ × ℝ) × ℂ × ℂ × ℂ, x.1 ∈ U → (∀ P, ‖fderiv ℝ H x (0, 0, P)‖ ≤ ε * ‖P‖) ∧
        ∀ y, ‖fderiv ℝ H x y‖ ≤ K * ((1 + ‖x.2‖) * ‖y.1‖ + ‖y.2‖)) →
    ∀ {f fs ft : ℝ × ℝ → ℂ}, (∀ Q ⊆ U, IsCompact Q → MemLp f 2 (volume.restrict Q) ∧
      MemLp fs 2 (volume.restrict Q) ∧ MemLp ft 2 (volume.restrict Q)) →
      HasWeakPartial U (1, 0) f fs → HasWeakPartial U (0, 1) f ft →
      (∀ᵐ z ∂volume.restrict U, fs z + I * ft z = H (z, f z, fs z, ft z)) →
      ∃ g : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ g U ∧ f =ᵐ[volume.restrict U] g ∧
        (fs =ᵐ[volume.restrict U] fun z => fderiv ℝ g z (1, 0)) ∧
        (ft =ᵐ[volume.restrict U] fun z => fderiv ℝ g z (0, 1)) ∧ ∀ z ∈ U,
          fderiv ℝ g z (1, 0) + I * fderiv ℝ g z (0, 1) =
            H (z, g z, fderiv ℝ g z (1, 0), fderiv ℝ g z (0, 1)) := by
  have := isAddHaarMeasure_plane
  obtain ⟨ε₂, C₂, hε₂, h2⟩ := exists_isCutConstant (p := 2) le_rfl (by simp)
  obtain ⟨ε₄, C₄, hε₄, h4⟩ := exists_isCutConstant (p := 4) (by norm_num) (by simp)
  obtain ⟨ε₅, hε₅, h5⟩ := exists_forall_memLp_of_dbar_le (p := 4) (by norm_num) (by simp)
  set ε : ℝ := min (min ε₂ ε₄) (min ε₅ (1 / 16)) with hε
  have l₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
  have l₄ : ε ≤ ε₄ := (min_le_left _ _).trans (min_le_right _ _)
  have l₅ : ε ≤ ε₅ := (min_le_right _ _).trans (min_le_left _ _)
  have l₆ : ε ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := lt_min (lt_min hε₂ hε₄) (lt_min hε₅ (by norm_num))
  refine ⟨ε, hε0, fun {U} hU {H K} hHs hHb {f fs ft} hf hs ht he => ?_⟩
  have hH : IsSmallTerm U (max K 0) ε H := ⟨le_max_right _ _, hε0.le, hHs, fun x hx => (hHb x hx).1,
    fun x hx y => ((hHb x hx).2 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))⟩
  -- discs in the domain
  have hdisc : ∀ z ∈ U, ∃ R > 0, closedBall z (3 * R) ⊆ U := fun z hz => by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
    exact ⟨r / 3, by positivity, by rwa [show 3 * (r / 3) = r by ring]⟩
  obtain ⟨g, hg, hfg⟩ := exists_contDiffOn_ae_eq hU (f := f) fun z hz => by
    obtain ⟨R, hR, hRU⟩ := hdisc z hz
    have hb : ball z (3 * R) ⊆ U := ball_subset_closedBall.trans hRU
    obtain ⟨h₀, h₁, h₂⟩ := hf _ hRU (isCompact_closedBall _ _)
    have hm : ∀ {g : ℝ × ℝ → ℂ}, MemLp g 2 (volume.restrict (closedBall z (3 * R))) →
        MemLp g 2 (volume.restrict (ball z (3 * R))) := fun hg =>
      hg.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
    obtain ⟨F, Fs, Ft, hF, hfF⟩ := exists_isDiscSolution h5 hH hU l₅ hR hb (hm h₀) (hm h₁) (hm h₂)
      (hs.mono hb) (ht.mono hb) (ae_restrict_of_ae_restrict_of_subset hb he)
    exact ⟨R / 8, by positivity, F, hF.contDiffOn hH hU hR
      ((ball_subset_ball (by linarith)).trans hb) (h2.mono l₂) (h4.mono l₄) l₆,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hfF⟩
  have hgd : ∀ v, ContinuousOn (fun z => fderiv ℝ g z v) U := fun v =>
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hd : ∀ {v : ℝ × ℝ} {k : ℝ × ℝ → ℂ}, HasWeakPartial U v f k →
      (∀ Q ⊆ U, IsCompact Q → MemLp k 2 (volume.restrict Q)) →
      k =ᵐ[volume.restrict U] fun z => fderiv ℝ g z v := fun {v k} hk hk2 =>
    ae_restrict_of_forall_ball hU fun z hz => by
      have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
      obtain ⟨R, hR, hRU⟩ := hdisc z hz
      obtain ⟨M, hM⟩ := (isCompact_closedBall z (3 * R)).exists_bound_of_continuousOn
        ((hgd v).mono hRU)
      have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (closedBall z (3 * R))) :=
        isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
      have hm : MemLp (fun z => fderiv ℝ g z v) 2 (volume.restrict (closedBall z (3 * R))) :=
        .of_bound (((hgd v).mono hRU).aestronglyMeasurable measurableSet_closedBall) M
          ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall hM))
      have hi := interior_subset.trans hRU
      have hfg' : f =ᵐ[volume.restrict (closedBall z (3 * R))] g :=
        ae_restrict_of_ae_restrict_of_subset hRU hfg
      have h := (hk.mono hRU).ae_eq (p := 2) ((hasWeakPartial_fderiv
        ((hg.mono hi).of_le (by simp))).congr hfg'.symm (ae_eq_refl _))
        (hk2 _ hRU (isCompact_closedBall _ _)) hm
      exact ⟨3 * R, by positivity,
        ae_restrict_of_ae_restrict_of_subset ball_subset_interior_closedBall h⟩
  have hfs := hd hs fun Q hQ hQc => (hf Q hQ hQc).2.1
  have hft := hd ht fun Q hQ hQc => (hf Q hQ hQc).2.2
  refine ⟨g, hg, hfg, hfs, hft, Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU ?_ ?_⟩
  · filter_upwards [hfg, hfs, hft, he] with z h₀ h₁ h₂ h
    rwa [h₀, h₁, h₂] at h
  · exact (hgd _).add (continuousOn_const.mul (hgd _))
  · exact hHs.continuousOn.comp (continuousOn_id.prodMk (hg.continuousOn.prodMk
      ((hgd _).prodMk (hgd _)))) fun z hz => ⟨hz, mem_univ _⟩

end FloerAnalysis
