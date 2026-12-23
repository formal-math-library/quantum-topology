/-
Unique continuation for first order systems of Cauchy-Riemann type on domains of the plane.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.TR.Carleman
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unique continuation for Cauchy-Riemann type inequalities

A twice differentiable map `w` of a connected open set of the complex plane into a real vector
space with a variable complex structure `J`, which satisfies
`‖∂w/∂s + J ∂w/∂t‖ ≤ C ‖w‖` locally and vanishes near one point, vanishes identically.

The proof uses the Carleman estimate `FloerAnalysis.carleman_estimate` with the weight
`φ z = e^{-λ |z - z₀|²}`, strictly subharmonic outside a small disc around `z₀`.

## Main results

* `FloerAnalysis.UniqueContinuation.eqOn_zero_ball`: the case of a disc and a constant structure.
* `FloerAnalysis.eqOn_zero_of_dbar_le`: unique continuation from an open set.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace FloerAnalysis

namespace UniqueContinuation

section Estimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The weight `e^{-λ |z - z₀|²}`. -/
def weight (lam : ℝ) (z₀ z : ℂ) : ℝ := Real.exp (-lam * ‖z - z₀‖ ^ 2)

theorem contDiff_weight (lam : ℝ) (z₀ : ℂ) : ContDiff ℝ 2 (weight lam z₀) :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp

theorem hasFDerivAt_weight (lam : ℝ) (z₀ z : ℂ) :
    HasFDerivAt (weight lam z₀) ((-2 * lam * weight lam z₀ z) • innerSL ℝ (z - z₀)) z := by
  have h := ((((hasFDerivAt_id z).sub_const z₀).norm_sq).const_mul (-lam)).exp
  refine h.congr_fderiv ?_
  ext e
  simp [weight]
  ring

/-- The Laplacian of the weight `e^{-λ r²}` is `(4λ² r² - 4λ) e^{-λ r²}`. -/
theorem laplacian_weight (lam : ℝ) (z₀ z : ℂ) :
    fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x 1) z 1 +
        fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x Complex.I) z Complex.I =
      weight lam z₀ z * (4 * lam ^ 2 * ‖z - z₀‖ ^ 2 - 4 * lam) := by
  have hd : ∀ e : ℂ, (fun x => fderiv ℝ (weight lam z₀) x e) =
      fun x => -2 * lam * weight lam z₀ x * ⟪x - z₀, e⟫ := fun e => funext fun x => by
    rw [(hasFDerivAt_weight lam z₀ x).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hdd : ∀ e : ℂ, fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x e) z e =
      weight lam z₀ z * (4 * lam ^ 2 * ⟪z - z₀, e⟫ ^ 2 - 2 * lam * ‖e‖ ^ 2) := fun e => by
    have h : HasFDerivAt (fun x => -2 * lam * weight lam z₀ x * ⟪x - z₀, e⟫) _ z :=
      ((hasFDerivAt_weight lam z₀ z).const_mul (-2 * lam)).fun_mul
        (((hasFDerivAt_id z).sub_const z₀).inner ℝ (hasFDerivAt_const e z))
    rw [hd e, h.fderiv]
    simp
    ring
  rw [hdd 1, hdd Complex.I, Complex.sq_norm (z - z₀), Complex.normSq_apply]
  simp [Complex.inner]
  ring

/-- Unique continuation in a disc, for a constant orthogonal complex structure: if `w` vanishes on
a small disc around `z₀` and `‖∂w/∂s + J ∂w/∂t‖ ≤ C ‖w‖` on a bigger one, it vanishes on the
bigger one. -/
theorem eqOn_zero_ball (J : F →L[ℝ] F) (hJ : ∀ x, J (J x) = -x)
    (hskew : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) {z₀ : ℂ} {R r₀ C : ℝ} (hr₀ : 0 < r₀)
    {w : ℂ → F} (hw : ContDiffOn ℝ 2 w (ball z₀ R))
    (hle : ∀ z ∈ ball z₀ R, ‖fderiv ℝ w z 1 + J (fderiv ℝ w z Complex.I)‖ ≤ C * ‖w z‖)
    (h0 : EqOn w 0 (ball z₀ r₀)) : EqOn w 0 (ball z₀ R) := by
  by_contra hne
  obtain ⟨z₁, hz₁, hne₁⟩ : ∃ z₁ ∈ ball z₀ R, w z₁ ≠ 0 := by
    simpa [EqOn] using hne
  obtain ⟨R₁, hz₁R₁, hR₁R⟩ := exists_between (mem_ball.1 hz₁)
  obtain ⟨R₂, hR₁R₂, hR₂R⟩ := exists_between hR₁R
  have hR₁ : 0 < R₁ := dist_nonneg.trans_lt hz₁R₁
  -- a cut-off function equal to one on the disc of radius `R₁`
  let χ : ContDiffBump z₀ := ⟨R₁, R₂, hR₁, hR₁R₂⟩
  have hsub : tsupport (χ : ℂ → ℝ) ⊆ ball z₀ R := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball hR₂R
  set v : ℂ → F := fun z => χ z • w z with hv_def
  have hv : ContDiff ℝ 2 v := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ball z₀ R
    · exact χ.contDiff.contDiffAt.smul (hw.contDiffAt (isOpen_ball.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hsub h)] with x hx
      simp [hv_def, hx]
  have hvc : HasCompactSupport v := χ.hasCompactSupport.smul_right
  -- the weight and the bounds on its Laplacian
  set lam : ℝ := 2 / r₀ ^ 2 with hlam_def
  have hlam : 0 < lam := by positivity
  set m : ℝ := 4 * lam * Real.exp (-lam * R ^ 2) with hm_def
  have hm : 0 < m := by positivity
  set A : ℝ := Real.exp (-lam * R₁ ^ 2) with hA_def
  set B : ℝ := Real.exp (-lam * ((R₁ + dist z₁ z₀) / 2) ^ 2) with hB_def
  have hAB : A < B := by
    refine Real.exp_lt_exp.2 ?_
    have : ((R₁ + dist z₁ z₀) / 2) ^ 2 < R₁ ^ 2 := by
      apply sq_lt_sq'
      · linarith [dist_nonneg (x := z₁) (y := z₀)]
      · linarith
    nlinarith
  have hint : ∀ τ : ℝ, Integrable fun z =>
      Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2 := fun τ => by
    refine ((Real.continuous_exp.comp (continuous_const.mul
      (contDiff_weight lam z₀).continuous)).mul
      (hv.continuous.norm.pow 2)).integrable_of_hasCompactSupport (hvc.mono' fun z hz => ?_)
    apply subset_tsupport v
    contrapose! hz
    simp only [Function.mem_support, not_not] at hz
    simp [hz]
  set P : ℂ → F := fun z => fderiv ℝ v z 1 + J (fderiv ℝ v z Complex.I) with hP_def
  have hPc : Continuous P := ((hv.continuous_fderiv two_ne_zero).clm_apply continuous_const).add
    (J.continuous.comp ((hv.continuous_fderiv two_ne_zero).clm_apply continuous_const))
  have hPi : Integrable fun z => ‖P z‖ ^ 2 := by
    refine (hPc.norm.pow 2).integrable_of_hasCompactSupport
      ((hvc.fderiv ℝ).mono' fun z hz => ?_)
    apply subset_tsupport (fderiv ℝ v)
    contrapose! hz
    simp only [Function.mem_support, not_not] at hz
    simp [hP_def, hz]
  set K : ℝ := ∫ z, ‖P z‖ ^ 2 with hK_def
  have hK : 0 ≤ K := integral_nonneg fun z => sq_nonneg _
  -- the weighted inequality
  have hmain : ∀ τ : ℝ, 0 ≤ τ →
      (τ * m - C ^ 2) * ∫ z, Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2 ≤
        Real.exp (2 * τ * A) * K := by
    intro τ hτ
    have hL : ∀ z, m * (Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2) ≤
        (fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x 1) z 1 +
          fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x Complex.I) z Complex.I) *
          (Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2) := by
      intro z
      rcases eq_or_ne (v z) 0 with hz | hz
      · simp [hz]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hzR : dist z z₀ < R := by
        have : z ∈ tsupport (χ : ℂ → ℝ) := subset_tsupport _ fun h => hz (by simp [hv_def, h])
        exact mem_ball.1 (hsub this)
      have hzr : r₀ ≤ dist z z₀ := le_of_not_gt fun h => hz (by simp [hv_def, h0 (mem_ball.2 h)])
      rw [laplacian_weight, hm_def, weight, ← dist_eq_norm]
      have h1 : Real.exp (-lam * R ^ 2) ≤ Real.exp (-lam * dist z z₀ ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have : dist z z₀ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hzR.le 2
        nlinarith
      have h2 : 4 * lam ≤ 4 * lam ^ 2 * dist z z₀ ^ 2 - 4 * lam := by
        have h3 : 2 ≤ lam * dist z z₀ ^ 2 := by
          rw [hlam_def, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [pow_le_pow_left₀ hr₀.le hzr 2]
        nlinarith
      calc 4 * lam * Real.exp (-lam * R ^ 2)
          ≤ 4 * lam * Real.exp (-lam * dist z z₀ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    have hR : ∀ z, Real.exp (2 * τ * weight lam z₀ z) * ‖P z‖ ^ 2 ≤
        C ^ 2 * (Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2) +
          Real.exp (2 * τ * A) * ‖P z‖ ^ 2 := by
      intro z
      by_cases hz : dist z z₀ < R₁
      · have hev : v =ᶠ[𝓝 z] w := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hz)] with x hx
          simp [hv_def, χ.one_of_mem_closedBall (ball_subset_closedBall hx)]
        have hzR : z ∈ ball z₀ R := mem_ball.2 (hz.trans hR₁R)
        have hPle : ‖P z‖ ^ 2 ≤ C ^ 2 * ‖v z‖ ^ 2 := by
          rw [← mul_pow, hP_def]
          simp only [hev.fderiv_eq, hev.eq_of_nhds]
          exact pow_le_pow_left₀ (norm_nonneg _) (hle z hzR) 2
        calc Real.exp (2 * τ * weight lam z₀ z) * ‖P z‖ ^ 2
            ≤ Real.exp (2 * τ * weight lam z₀ z) * (C ^ 2 * ‖v z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hPle (Real.exp_nonneg _)
          _ ≤ _ := by
              rw [mul_left_comm]
              exact le_add_of_nonneg_right (by positivity)
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
        rw [← dist_eq_norm]
        have : R₁ ^ 2 ≤ dist z z₀ ^ 2 := pow_le_pow_left₀ hR₁.le (not_lt.1 hz) 2
        nlinarith
    have hcar := carleman_estimate (innerSL ℝ) (fun a b => real_inner_comm b a)
      (fun a => real_inner_self_nonneg) J
      (fun a b => show ⟪J a, J b⟫ = ⟪a, b⟫ by rw [hskew, hJ, inner_neg_right, neg_neg]) hJ
      (contDiff_weight lam z₀) hv hvc τ
    have hBn : ∀ x : F, (innerSL ℝ) x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq
    simp only [hBn] at hcar
    have hlow := integral_mono_of_nonneg (μ := volume)
      (Eventually.of_forall fun z => mul_nonneg hm.le (by positivity))
      (?_ : Integrable fun z => (fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x 1) z 1 +
          fderiv ℝ (fun x => fderiv ℝ (weight lam z₀) x Complex.I) z Complex.I) *
          (Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2))
      (Eventually.of_forall hL)
    · have hup := integral_mono_of_nonneg (μ := volume)
        (Eventually.of_forall fun z => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
        (((hint τ).const_mul (C ^ 2)).add (hPi.const_mul (Real.exp (2 * τ * A))))
        (Eventually.of_forall hR)
      rw [integral_const_mul] at hlow
      rw [integral_add' ((hint τ).const_mul _) (hPi.const_mul _), integral_const_mul,
        integral_const_mul] at hup
      have hI : 0 ≤ ∫ z, Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2 :=
        integral_nonneg fun z => by positivity
      have := (mul_le_mul_of_nonneg_left hlow (mul_nonneg zero_le_two hτ)).trans (hcar.trans hup)
      rw [← hK_def] at this
      nlinarith [mul_nonneg (mul_nonneg hτ hm.le) hI]
    · simp only [laplacian_weight]
      refine (((contDiff_weight lam z₀).continuous.mul (((continuous_id.sub
        continuous_const).norm.pow 2).const_mul _ |>.sub continuous_const)).mul
        ((Real.continuous_exp.comp (continuous_const.mul
          (contDiff_weight lam z₀).continuous)).mul
          (hv.continuous.norm.pow 2))).integrable_of_hasCompactSupport (hvc.mono' fun z hz => ?_)
      apply subset_tsupport v
      contrapose! hz
      simp only [Function.mem_support, not_not] at hz
      simp [hz]
  -- the left hand side is bounded below by a positive number times `e^{2τB}`
  set I₀ : ℝ := ∫ z in ball z₀ ((R₁ + dist z₁ z₀) / 2), ‖v z‖ ^ 2 with hI₀_def
  have hlower : ∀ τ : ℝ, 0 ≤ τ → Real.exp (2 * τ * B) * I₀ ≤
      ∫ z, Real.exp (2 * τ * weight lam z₀ z) * ‖v z‖ ^ 2 := by
    intro τ hτ
    rw [hI₀_def, ← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := ball z₀ ((R₁ + dist z₁ z₀) / 2)) (hint τ)
      (Eventually.of_forall fun z => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)))
    refine setIntegral_mono_on ?_ ((hint τ).integrableOn) measurableSet_ball fun z hz => ?_
    · exact ((((hv.continuous.norm.pow 2).const_mul _).continuousOn).integrableOn_compact
        (isCompact_closedBall z₀ ((R₁ + dist z₁ z₀) / 2))).mono_set ball_subset_closedBall
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    rw [← dist_eq_norm]
    have := pow_le_pow_left₀ dist_nonneg (le_of_lt (mem_ball.1 hz)) 2
    nlinarith
  have hI₀ : 0 < I₀ := by
    rw [hI₀_def, setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z => sq_nonneg _)
      (((hv.continuous.norm.pow 2).integrable_of_hasCompactSupport (hvc.mono' fun z hz => by
        apply subset_tsupport v
        contrapose! hz
        simp only [Function.mem_support, not_not] at hz
        simp [hz])).integrableOn)]
    refine lt_of_lt_of_le ((hv.continuous.isOpen_support.inter isOpen_ball).measure_pos volume
      ⟨z₁, ?_, mem_ball.2 (show dist z₁ z₀ < (R₁ + dist z₁ z₀) / 2 by linarith)⟩)
      (measure_mono ?_)
    · simp [hv_def, χ.one_of_mem_closedBall (mem_closedBall.2 hz₁R₁.le), hne₁]
    · intro z hz
      exact ⟨by simpa using hz.1, hz.2⟩
  -- a large parameter gives a contradiction
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : ℝ, (C ^ 2 + 1) / m ≤ τ ∧
      K < I₀ * (2 * τ * (B - A) + 1) := by
    refine ⟨max ((C ^ 2 + 1) / m) (K / (2 * I₀ * (B - A))), le_max_left _ _, ?_⟩
    have h := le_max_right ((C ^ 2 + 1) / m) (K / (2 * I₀ * (B - A)))
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))] at h
    nlinarith
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ1
  have h1 : 1 ≤ τ * m - C ^ 2 := by
    rw [div_le_iff₀ hm] at hτ1
    linarith
  have h2 := hlower τ hτ0
  have h3 := hmain τ hτ0
  have h4 : Real.exp (2 * τ * B) * I₀ ≤ Real.exp (2 * τ * A) * K :=
    h2.trans ((le_mul_of_one_le_left (integral_nonneg fun z => by positivity) h1).trans h3)
  have h5 : Real.exp (2 * τ * B) = Real.exp (2 * τ * A) * Real.exp (2 * τ * (B - A)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h5, mul_assoc] at h4
  have h6 := le_of_mul_le_mul_left h4 (Real.exp_pos _)
  nlinarith [Real.add_one_le_exp (2 * τ * (B - A))]

end Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-dimensional space with a complex structure `J₁` has a linear injection into a
Euclidean space that carries `J₁` to an orthogonal complex structure. -/
theorem exists_orthogonal_frame (J₁ : E →L[ℝ] E) (hJ₁ : ∀ x, J₁ (J₁ x) = -x) :
    ∃ (ι : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Fin (finrank ℝ E)))
      (J₀ : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Fin (finrank ℝ E)) →L[ℝ]
        EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Fin (finrank ℝ E))),
      Function.Injective ι ∧ (∀ x, J₀ (J₀ x) = -x) ∧ (∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) ∧
        ∀ x, ι (J₁ x) = J₀ (ι x) := by
  let b := (Module.finBasis ℝ E).equivFun
  let ι : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Fin (finrank ℝ E)) :=
    { toFun := fun x => WithLp.toLp 2 (Sum.elim (b x) fun k => -b (J₁ x) k)
      map_add' := fun x y => by ext (k | k) <;> simp [add_comm]
      map_smul' := fun c x => by ext (k | k) <;> simp }
  let J₀ : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Fin (finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Fin (finrank ℝ E)) :=
    { toFun := fun x => WithLp.toLp 2 (Sum.elim (fun k => -x (Sum.inr k)) fun k => x (Sum.inl k))
      map_add' := fun x y => by ext (k | k) <;> simp [add_comm]
      map_smul' := fun c x => by ext (k | k) <;> simp }
  refine ⟨ι.toContinuousLinearMap, J₀.toContinuousLinearMap, fun x y h => ?_, fun x => ?_,
    fun x y => ?_, fun x => ?_⟩
  · apply b.injective
    funext k
    simpa [ι] using congrArg (fun v : EuclideanSpace ℝ _ => v (Sum.inl k)) h
  · ext (k | k) <;> simp [J₀]
  · simp [J₀, PiLp.inner_apply, Fintype.sum_sum_type, Finset.sum_neg_distrib, mul_comm]
  · ext (k | k) <;> simp [ι, J₀, hJ₁]

end UniqueContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open UniqueContinuation in
/-- A map of class `C²` that satisfies `‖∂w/∂s + J ∂w/∂t‖ ≤ C ‖w‖` near `z`, for a `C²` field `J`
of complex structures, vanishes near `z` if it vanishes near points arbitrarily close to `z`. -/
theorem eventually_zero_of_dbar_le {J : ℂ → E →L[ℝ] E} {w : ℂ → E} {z : ℂ} {C : ℝ}
    (hJ : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 J x) (hJ2 : ∀ᶠ x in 𝓝 z, ∀ v, J x (J x v) = -v)
    (hw : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 w x)
    (hle : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ w x 1 + J x (fderiv ℝ w x Complex.I)‖ ≤ C * ‖w x‖)
    (hz : z ∈ closure (interior {x | w x = 0})) : ∀ᶠ x in 𝓝 z, w x = 0 := by
  have hJz : ∀ v, J z (J z v) = -v := hJ2.self_of_nhds
  obtain ⟨ι, J₀, hι, hJ₀, hskew, hcomm⟩ := exists_orthogonal_frame (J z) hJz
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ x, ‖x‖ ≤ κ * ‖ι x‖ := by
    obtain ⟨κ, hκ0, hκ⟩ := ι.toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hι)
    exact ⟨κ, hκ0, fun x => by simpa using hκ.le_mul_norm (map_zero ι) x⟩
  -- the frame `Φ = (1 - J J(z)) / 2` carries `J(z)` to `J`
  let Φ : ℂ → E →L[ℝ] E := fun x => (1 / 2 : ℝ) • (1 - J x * J z)
  have hΦz : Φ z = 1 := by
    ext v
    simp [Φ, hJz]
    rw [← add_smul]
    norm_num
  have hΦd : ∀ x, ContDiffAt ℝ 2 J x → ContDiffAt ℝ 2 Φ x := fun x hx =>
    (contDiffAt_const.sub (hx.clm_comp contDiffAt_const)).const_smul _
  have hΦu : ∀ᶠ x in 𝓝 z, IsUnit (Φ x) :=
    ((hΦd z hJ.self_of_nhds).continuousAt).eventually
      (Units.isOpen.mem_nhds (by simp [hΦz]))
  let Ψ : ℂ → E →L[ℝ] E := fun x => Ring.inverse (Φ x)
  have hΨd : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 Ψ x := by
    filter_upwards [hJ, hΦu] with x hx hu
    obtain ⟨u, hu⟩ := hu
    have hi := u.contDiffAt_ringInverse (n := 2)
    rw [hu] at hi
    exact hi.comp x (hΦd x hx)
  have hΨJ : ∀ᶠ x in 𝓝 z, ∀ v, Ψ x (J x v) = J z (Ψ x v) := by
    filter_upwards [hJ2, hΦu] with x hx hu v
    have h1 : Φ x * J z = J x * Φ x := by
      ext v
      simp [Φ, hJz, hx, add_comm]
    have h2 : Ψ x * J x = J z * Ψ x := by
      have h := congrArg (fun T => Ψ x * T * Ψ x) h1
      simp only [← mul_assoc, Ψ, Ring.inverse_mul_cancel _ hu, one_mul] at h
      rw [mul_assoc (Ring.inverse (Φ x) * J x), Ring.mul_inverse_cancel _ hu, mul_one] at h
      exact h.symm
    exact DFunLike.congr_fun h2 v
  have hΨinv : ∀ᶠ x in 𝓝 z, ∀ v, Φ x (Ψ x v) = v := by
    filter_upwards [hΦu] with x hu v
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
  -- bounds near `z`
  have hΦb : ∀ᶠ x in 𝓝 z, ‖Φ x‖ ≤ ‖Φ z‖ + 1 :=
    ((hΦd z hJ.self_of_nhds).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)).mono fun x hx => hx.le
  have hΨb : ∀ᶠ x in 𝓝 z, ‖Ψ x‖ ≤ ‖Ψ z‖ + 1 :=
    (hΨd.self_of_nhds.continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)).mono fun x hx => hx.le
  have hDb : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ Ψ x‖ ≤ ‖fderiv ℝ Ψ z‖ + 1 :=
    ((hΨd.self_of_nhds.fderiv_right (m := 1) le_rfl).continuousAt.norm.eventually_lt
      continuousAt_const (lt_add_one _)).mono fun x hx => hx.le
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hw.and (hle.and (hΨJ.and (hΨinv.and (hΦb.and (hΨb.and (hDb.and hΨd)))))))
  obtain ⟨z₀, hz₀, hzz₀⟩ := Metric.mem_closure_iff.1 hz (ρ / 2) (half_pos hρ)
  obtain ⟨r₀, hr₀, hr₀w⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  have hsub : ball z₀ (ρ / 2) ⊆ ball z ρ := fun x hx => mem_ball.2 <|
    calc dist x z ≤ dist x z₀ + dist z₀ z := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add (mem_ball.1 hx) (by rwa [dist_comm])
      _ = ρ := add_halves ρ
  set a := ‖Ψ z‖ + 1
  set b := ‖fderiv ℝ Ψ z‖ + 1
  set c := ‖Φ z‖ + 1
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hw' : ContDiffOn ℝ 2 (fun x => ι (Ψ x (w x))) (ball z₀ (ρ / 2)) := fun x hx =>
    (ι.contDiff.contDiffAt.comp x ((hball x (hsub hx)).2.2.2.2.2.2.2.clm_apply
      (hball x (hsub hx)).1)).contDiffWithinAt
  have h0 : EqOn (fun x => ι (Ψ x (w x))) 0 (ball z₀ r₀) := fun x hx => by
    have : x ∈ {x | w x = 0} := interior_subset (hr₀w hx)
    replace this : w x = 0 := this
    simp [this]
  have key := eqOn_zero_ball J₀ hJ₀ hskew hr₀ hw'
    (C := (‖ι‖ * (a * |C| + b + ‖J z‖ * b)) * (c * κ)) ?_ h0
  · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball z₀ (ρ / 2) from mem_ball.2 hzz₀)]
      with x hx
    have : Ψ x (w x) = 0 := hι (by simpa using key hx)
    rw [← (hball x (hsub hx)).2.2.2.1 (w x), this, map_zero]
  intro x hx
  obtain ⟨hwx, hlex, hJx, hinvx, hΦx, hΨx, hDx, hΨdx⟩ := hball x (hsub hx)
  have hd : ∀ e, fderiv ℝ (fun x => ι (Ψ x (w x))) x e =
      ι (Ψ x (fderiv ℝ w x e) + fderiv ℝ Ψ x e (w x)) := fun e => by
    have h := ι.hasFDerivAt.comp x ((hΨdx.differentiableAt two_ne_zero).hasFDerivAt.clm_apply
      (hwx.differentiableAt two_ne_zero).hasFDerivAt)
    rw [← Function.comp_def ι, h.fderiv]
    simp
  have hsum : fderiv ℝ (fun x => ι (Ψ x (w x))) x 1 +
      J₀ (fderiv ℝ (fun x => ι (Ψ x (w x))) x Complex.I) =
      ι (Ψ x (fderiv ℝ w x 1 + J x (fderiv ℝ w x Complex.I)) + fderiv ℝ Ψ x 1 (w x) +
        J z (fderiv ℝ Ψ x Complex.I (w x))) := by
    rw [hd, hd, ← hcomm, ← map_add, map_add (J z), map_add (Ψ x), hJx]
    congr 1
    abel
  have he : ∀ e : ℂ, ‖e‖ = 1 → ‖fderiv ℝ Ψ x e (w x)‖ ≤ b * ‖w x‖ := fun e he => by
    refine ((fderiv ℝ Ψ x e).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa [he] using ((fderiv ℝ Ψ x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right hDx (norm_nonneg e))
  have hwle : ‖w x‖ ≤ c * κ * ‖ι (Ψ x (w x))‖ :=
    calc ‖w x‖ = ‖Φ x (Ψ x (w x))‖ := by rw [hinvx]
      _ ≤ c * ‖Ψ x (w x)‖ := ((Φ x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hΦx (norm_nonneg _))
      _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hκ _) (by positivity)
  rw [hsum]
  refine (ι.le_opNorm _).trans ?_
  rw [mul_assoc (‖ι‖ * _), mul_assoc ‖ι‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ι)
  calc ‖Ψ x (fderiv ℝ w x 1 + J x (fderiv ℝ w x Complex.I)) + fderiv ℝ Ψ x 1 (w x) +
          J z (fderiv ℝ Ψ x Complex.I (w x))‖
      ≤ a * (|C| * ‖w x‖) + b * ‖w x‖ + ‖J z‖ * (b * ‖w x‖) := by
        refine norm_add₃_le.trans (add_le_add (add_le_add ?_ (he 1 norm_one)) ?_)
        · refine ((Ψ x).le_opNorm _).trans (mul_le_mul hΨx
            (hlex.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
            (norm_nonneg _) ha)
        · exact ((J z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (he _ Complex.norm_I) (norm_nonneg _))
    _ = (a * |C| + b + ‖J z‖ * b) * ‖w x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwle (by positivity)

/-- **Unique continuation** from an open set: on a connected open subset `U` of the plane, a map
`w` of class `C²` with `‖∂w/∂s + J ∂w/∂t‖ ≤ C ‖w‖` locally, for a field `J` of complex structures
of class `C²`, that vanishes near one point of `U` vanishes on `U`. -/
theorem eqOn_zero_of_dbar_le {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {J : ℂ → E →L[ℝ] E} (hJ : ContDiffOn ℝ 2 J U) (hJ2 : ∀ z ∈ U, ∀ v, J z (J z v) = -v)
    {w : ℂ → E} (hw : ContDiffOn ℝ 2 w U)
    (hle : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ x in 𝓝 z,
      ‖fderiv ℝ w x 1 + J x (fderiv ℝ w x Complex.I)‖ ≤ C * ‖w x‖)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : w =ᶠ[𝓝 z₀] 0) : EqOn w 0 U := by
  have key : U ⊆ interior {x | w x = 0} := by
    refine hc.subset_of_closure_inter_subset isOpen_interior
      ⟨z₀, hz₀, mem_interior_iff_mem_nhds.2 h0⟩ ?_
    rintro z ⟨hzc, hzU⟩
    obtain ⟨C, hC⟩ := hle z hzU
    have hnhds := hU.mem_nhds hzU
    exact mem_interior_iff_mem_nhds.2 (eventually_zero_of_dbar_le
      (mem_of_superset hnhds fun x hx => hJ.contDiffAt (hU.mem_nhds hx))
      (mem_of_superset hnhds fun x hx => hJ2 x hx)
      (mem_of_superset hnhds fun x hx => hw.contDiffAt (hU.mem_nhds hx)) hC hzc)
  intro z hz
  have : z ∈ {x | w x = 0} := interior_subset (key hz)
  exact this

end FloerAnalysis
