/-
A smooth function of the plane that vanishes exactly on finitely many rays from the origin and
increases along all the other rays.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A height with given rays of zeros

For a direction, the square of the distance to its line plus a flat function of the negative part
of the coordinate along it is smooth and vanishes exactly on the closed ray of the direction; off
the ray it increases along the rays from the origin.  So does the product of these functions over
finitely many directions and of the square of the distance to the origin.  Near an inner point of
one of the rays the product is the square of a regular function, and turning round the origin it
increases just after the ray and decreases just before it.

## Main definitions

* `BorderedFloer.Strips.Adjunction.rayDistance`, `BorderedFloer.Strips.Adjunction.endModel`.

## Main results

* `BorderedFloer.Strips.Adjunction.endModel_radial_pos`: the increase along rays.
* `BorderedFloer.Strips.Adjunction.exists_endModel_sq`: the square near a ray.
* `BorderedFloer.Strips.Adjunction.eventually_endModel_turn`: the sign of the turn next to a ray.
-/

open Set Filter
open scoped Topology ContDiff ComplexConjugate Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The coordinates along and across the direction `α`. -/
def rayCoord (α : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-α : ℝ) : ℂ) * Complex.I))

/-- They are got by turning back by `α`. -/
theorem rayCoord_apply (α : ℝ) (z : ℂ) :
    rayCoord α z = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * z :=
  rfl

/-- A function that vanishes exactly on the closed ray of direction `α`. -/
def rayDistance (α : ℝ) (z : ℂ) : ℝ :=
  (rayCoord α z).im ^ 2 + expNegInvGlue (-(rayCoord α z).re)

/-- It is smooth. -/
theorem contDiff_rayDistance (α : ℝ) : ContDiff ℝ ∞ (rayDistance α) :=
  ((Complex.imCLM.contDiff.comp (rayCoord α).contDiff).pow 2).add
    (expNegInvGlue.contDiff.comp (Complex.reCLM.contDiff.comp (rayCoord α).contDiff).neg)

/-- It is non-negative. -/
theorem rayDistance_nonneg (α : ℝ) (z : ℂ) : 0 ≤ rayDistance α z :=
  add_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)

/-- Its zeros are the ray. -/
theorem rayDistance_eq_zero {α : ℝ} {z : ℂ} :
    rayDistance α z = 0 ↔ z = (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  have he : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [rayDistance, add_eq_zero_iff_of_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _),
    sq_eq_zero_iff, expNegInvGlue.zero_iff_nonpos, neg_nonpos, rayCoord_apply]
  set w := Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * z with hw
  have hz : z = Complex.exp ((α : ℂ) * Complex.I) * w := by rw [hw, ← mul_assoc, he, one_mul]
  have hn : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  constructor
  · rintro ⟨him, hre⟩
    rw [← hn, show ‖w‖ = w.re by
      rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [him]), Complex.norm_real,
        Real.norm_of_nonneg hre, Complex.ofReal_re]]
    conv_lhs => rw [hz]
    rw [mul_comm]
    congr 1
    exact Complex.ext rfl (by simp [him])
  · intro h
    have : w = (‖z‖ : ℂ) := by
      rw [hw, h, mul_left_comm, mul_comm (Complex.exp _), he, mul_one]
      rw [← h]
    rw [this]
    exact ⟨Complex.ofReal_im _, norm_nonneg z⟩

/-- The flat function does not decrease along rays from zero. -/
theorem mul_deriv_expNegInvGlue_nonneg (t : ℝ) :
    0 ≤ t * deriv expNegInvGlue t ∧ (0 < t → 0 < t * deriv expNegInvGlue t) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h0 : expNegInvGlue =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun s hs => expNegInvGlue.zero_of_nonpos hs.le
    rw [h0.deriv_eq, deriv_const, mul_zero]
    exact ⟨le_rfl, fun h' => absurd h' h.le.not_gt⟩
  · simp
  · have hp : 0 < t * deriv expNegInvGlue t := by
      rw [(expNegInvGlue_hasDerivAt_of_pos h).deriv]
      have := expNegInvGlue.pos_of_pos h
      positivity
    exact ⟨hp.le, fun _ => hp⟩

/-- Off the ray the function increases along the rays from the origin. -/
theorem rayDistance_radial (α : ℝ) (z : ℂ) :
    0 ≤ fderiv ℝ (rayDistance α) z z ∧
      (0 < rayDistance α z → 0 < fderiv ℝ (rayDistance α) z z) := by
  set a := (rayCoord α z).re with ha
  set b := (rayCoord α z).im with hb
  have hline : HasDerivAt (fun s : ℝ => s • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have h1 := ((contDiff_rayDistance α).differentiable (by simp) z).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp)
  have hglue : HasDerivAt expNegInvGlue (deriv expNegInvGlue (-a)) (-a) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero (-a)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => rayDistance α (s • z))
      (2 * b ^ 2 + (-a) * deriv expNegInvGlue (-a)) 1 := by
    have hb' : HasDerivAt (fun s : ℝ => (s * b) ^ 2) (2 * b ^ 2) 1 :=
      (((hasDerivAt_id (1 : ℝ)).mul_const b).pow 2).congr_deriv (by simp; ring)
    have ha' : HasDerivAt (fun s : ℝ => s * (-a)) (-a) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (-a)
    have hc := hglue.comp_of_eq (1 : ℝ) ha' (by simp)
    refine ((hb'.add hc).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply, Function.comp_apply, rayDistance, map_smul, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, ← ha, ← hb, mul_neg]
  rw [h1.unique h2]
  obtain ⟨hd, hd'⟩ := mul_deriv_expNegInvGlue_nonneg (-a)
  refine ⟨add_nonneg (by positivity) hd, fun hpos => ?_⟩
  by_cases hb0 : b = 0
  · have : 0 < expNegInvGlue (-a) := by simpa [rayDistance, ← hb, ← ha, hb0] using hpos
    have ht : 0 < -a := not_le.1 fun h => this.ne' (expNegInvGlue.zero_of_nonpos h)
    exact add_pos_of_nonneg_of_pos (by positivity) (hd' ht)
  · exact add_pos_of_pos_of_nonneg (by positivity) hd

variable {n : ℕ}

/-- A function that vanishes exactly at the origin and on the rays of the directions `α`. -/
def endModel (α : Fin n → ℝ) (z : ℂ) : ℝ :=
  Complex.normSq z * ∏ q, rayDistance (α q) z

variable {α : Fin n → ℝ}

/-- The square of the modulus is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) :=
  ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))

/-- It is smooth. -/
theorem contDiff_endModel (α : Fin n → ℝ) : ContDiff ℝ ∞ (endModel α) :=
  contDiff_normSq.mul (contDiff_prod fun q _ => contDiff_rayDistance (α q))

/-- It is non-negative. -/
theorem endModel_nonneg (α : Fin n → ℝ) (z : ℂ) : 0 ≤ endModel α z :=
  mul_nonneg (Complex.normSq_nonneg z) (Finset.prod_nonneg fun _ _ => rayDistance_nonneg _ z)

/-- Its zeros. -/
theorem endModel_eq_zero {z : ℂ} :
    endModel α z = 0 ↔ z = 0 ∨ ∃ q, z = (‖z‖ : ℂ) * Complex.exp ((α q : ℂ) * Complex.I) := by
  simp [endModel, Finset.prod_eq_zero_iff, rayDistance_eq_zero]

/-- **The increase along rays.** -/
theorem endModel_radial_pos (α : Fin n → ℝ) {z : ℂ} (hz : endModel α z ≠ 0) :
    0 < fderiv ℝ (endModel α) z z := by
  obtain ⟨hz0, hq⟩ := mul_ne_zero_iff.1 hz
  have hpos : ∀ q, 0 < rayDistance (α q) z := fun q => (rayDistance_nonneg _ z).lt_of_ne
    (Ne.symm (Finset.prod_ne_zero_iff.1 hq q (Finset.mem_univ q)))
  have hN : 0 < Complex.normSq z := (Complex.normSq_nonneg z).lt_of_ne (Ne.symm hz0)
  have hNd : fderiv ℝ (Complex.normSq : ℂ → ℝ) z z = 2 * Complex.normSq z := by
    have hline : HasDerivAt (fun s : ℝ => s • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have h1 := (contDiff_normSq.differentiable (by simp) z).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp)
    refine h1.unique (((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const
      (Complex.normSq z)).congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_))
    simp [map_mul, Complex.normSq_ofReal, pow_two]
  rw [show endModel α = fun w => Complex.normSq w * ∏ q, rayDistance (α q) w from rfl,
    fderiv_fun_mul (contDiff_normSq.differentiable (by simp) z)
      ((contDiff_prod fun q _ => contDiff_rayDistance (α q)).differentiable (by simp) z),
    fderiv_finsetProd fun q _ => (contDiff_rayDistance (α q)).differentiable (by simp) z]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, hNd]
  refine add_pos_of_nonneg_of_pos (mul_nonneg hN.le (Finset.sum_nonneg fun q _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => rayDistance_nonneg _ z)
      (rayDistance_radial (α q) z).1)) ?_
  exact mul_pos (Finset.prod_pos fun q _ => hpos q) (by linarith)

/-- The other factors of the model next to the ray `q`. -/
theorem exists_factor (hα : Function.Injective fun q => Complex.exp ((α q : ℂ) * Complex.I))
    (q : Fin n) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hray : z₀ = (‖z₀‖ : ℂ) * Complex.exp ((α q : ℂ) * Complex.I)) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧ 0 < G z₀ ∧ rayCoord (α q) z₀ = (‖z₀‖ : ℂ) ∧
      ∀ᶠ z in 𝓝 z₀, endModel α z = (rayCoord (α q) z).im ^ 2 * G z := by
  classical
  refine ⟨fun z => Complex.normSq z * ∏ i ∈ Finset.univ.erase q, rayDistance (α i) z,
    contDiff_normSq.mul (contDiff_prod fun i _ => contDiff_rayDistance (α i)),
    mul_pos (Complex.normSq_pos.2 hz₀) (Finset.prod_pos fun i hi =>
      (rayDistance_nonneg _ _).lt_of_ne fun h => Finset.ne_of_mem_erase hi (hα ?_)), ?_, ?_⟩
  · have h' := (rayDistance_eq_zero.1 h.symm).symm.trans hray
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₀)) h'
  · conv_lhs => rw [hray]
    rw [rayCoord_apply, mul_left_comm, ← Complex.exp_add]
    simp
  · have hre : 0 < (rayCoord (α q) z₀).re := by
      conv_rhs => rw [hray]
      rw [rayCoord_apply, mul_left_comm, ← Complex.exp_add]
      simp [hz₀]
    filter_upwards [(Complex.continuous_re.comp (rayCoord (α q)).continuous).continuousAt
      |>.eventually (eventually_gt_nhds hre)] with z (hz : 0 < (rayCoord (α q) z).re)
    rw [endModel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      show rayDistance (α q) z = (rayCoord (α q) z).im ^ 2 by
        rw [rayDistance, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hz.le), add_zero]]
    ring

/-- **The square near a ray.** -/
theorem exists_endModel_sq (hα : Function.Injective fun q => Complex.exp ((α q : ℂ) * Complex.I))
    (q : Fin n) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hray : z₀ = (‖z₀‖ : ℂ) * Complex.exp ((α q : ℂ) * Complex.I)) :
    ∃ u : ℂ → ℝ, (∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ u z) ∧
      (∀ᶠ z in 𝓝 z₀, endModel α z = u z ^ 2) ∧ fderiv ℝ u z₀ ≠ 0 := by
  obtain ⟨G, hG, hG0, hw, hmodel⟩ := exists_factor hα q hz₀ hray
  have hpos : ∀ᶠ z in 𝓝 z₀, 0 < G z :=
    hG.continuous.continuousAt.eventually (eventually_gt_nhds hG0)
  refine ⟨fun z => (rayCoord (α q) z).im * √(G z), ?_, ?_, fun h0 => ?_⟩
  · filter_upwards [hpos] with z hz
    exact (Complex.imCLM.contDiff.comp (rayCoord (α q)).contDiff).contDiffAt.mul
      ((Real.contDiffAt_sqrt hz.ne').comp z hG.contDiffAt)
  · filter_upwards [hmodel, hpos] with z hz hz'
    rw [hz, mul_pow, Real.sq_sqrt hz'.le]
  · have hy : HasFDerivAt (fun z => (rayCoord (α q) z).im)
        (Complex.imCLM.comp (rayCoord (α q))) z₀ :=
      (Complex.imCLM.comp (rayCoord (α q))).hasFDerivAt
    have hs : DifferentiableAt ℝ (fun z => √(G z)) z₀ :=
      (Real.hasDerivAt_sqrt hG0.ne').differentiableAt.comp z₀ (hG.differentiable (by simp) z₀)
    have hd : HasFDerivAt (fun z => (rayCoord (α q) z).im * √(G z)) _ z₀ := hy.mul hs.hasFDerivAt
    rw [hd.fderiv, hw] at h0
    have h1 := DFunLike.congr_fun h0 (Complex.I * z₀)
    simp only [smul_apply, Complex.ofReal_im, zero_smul, zero_add,
      ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul, zero_apply] at h1
    rw [rayCoord_apply, mul_left_comm, ← rayCoord_apply, hw] at h1
    simp [Real.sqrt_eq_zero', not_le.2 hG0, hz₀] at h1

/-- **The turn next to a ray.**  Just after a ray, counterclockwise, the model increases round
the origin, and just before it decreases, in both cases faster than along the rays. -/
theorem eventually_endModel_turn
    (hα : Function.Injective fun q => Complex.exp ((α q : ℂ) * Complex.I)) (q : Fin n) {z₀ : ℂ}
    (hz₀ : z₀ ≠ 0) (hray : z₀ = (‖z₀‖ : ℂ) * Complex.exp ((α q : ℂ) * Complex.I)) :
    ∀ᶠ z in 𝓝 z₀, (rayCoord (α q) z).im ≠ 0 →
      |(rayCoord (α q) z).im| * fderiv ℝ (endModel α) z z <
        (rayCoord (α q) z).im * fderiv ℝ (endModel α) z (Complex.I * z) := by
  obtain ⟨G, hG, hG0, hw, hmodel⟩ := exists_factor hα q hz₀ hray
  set y : ℂ → ℝ := fun z => (rayCoord (α q) z).im with hy
  have hyc : Continuous y := Complex.continuous_im.comp (rayCoord (α q)).continuous
  have hGd := hG.continuous_fderiv (by simp)
  have hc : Continuous fun z : ℂ => 2 * (rayCoord (α q) z).re * G z +
      y z * fderiv ℝ G z (Complex.I * z) - |y z| * (2 * G z + fderiv ℝ G z z) :=
    (((continuous_const.mul (Complex.continuous_re.comp (rayCoord (α q)).continuous)).mul
      hG.continuous).add (hyc.mul (hGd.clm_apply (continuous_const.mul continuous_id)))).sub
        (hyc.abs.mul ((continuous_const.mul hG.continuous).add (hGd.clm_apply continuous_id)))
  have hp : 0 < 2 * (rayCoord (α q) z₀).re * G z₀ + y z₀ * fderiv ℝ G z₀ (Complex.I * z₀) -
      |y z₀| * (2 * G z₀ + fderiv ℝ G z₀ z₀) := by
    simp [hy, hw, hG0, hz₀]
  filter_upwards [hmodel.eventually_nhds, hc.continuousAt.eventually (eventually_gt_nhds hp)]
    with z hz hzp hne
  have hd : HasFDerivAt (fun w => y w * (y w * G w))
      (y z • (y z • fderiv ℝ G z + G z • Complex.imCLM.comp (rayCoord (α q))) +
        (y z * G z) • Complex.imCLM.comp (rayCoord (α q))) z :=
    (Complex.imCLM.comp (rayCoord (α q))).hasFDerivAt.mul
      ((Complex.imCLM.comp (rayCoord (α q))).hasFDerivAt.mul
        (hG.differentiable (by simp) z).hasFDerivAt)
  rw [Filter.EventuallyEq.fderiv_eq (hz.mono fun w hw' => show endModel α w = y w * (y w * G w) by
    rw [hw']; simp only [hy]; ring), hd.fderiv]
  have him : (rayCoord (α q) (Complex.I * z)).im = (rayCoord (α q) z).re := by
    rw [rayCoord_apply, rayCoord_apply, mul_left_comm, Complex.I_mul_im]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Complex.imCLM_apply, him]
  refine sub_pos.1 ?_
  rw [show y z * (y z * (y z * fderiv ℝ G z (Complex.I * z) + G z * (rayCoord (α q) z).re) +
    y z * G z * (rayCoord (α q) z).re) - |y z| * (y z * (y z * fderiv ℝ G z z + G z * y z) +
      y z * G z * y z) = y z ^ 2 * (2 * (rayCoord (α q) z).re * G z +
      y z * fderiv ℝ G z (Complex.I * z) - |y z| * (2 * G z + fderiv ℝ G z z)) by ring]
  exact mul_pos (pow_two_pos_of_ne_zero hne) hzp

end BorderedFloer.Strips.Adjunction

end
