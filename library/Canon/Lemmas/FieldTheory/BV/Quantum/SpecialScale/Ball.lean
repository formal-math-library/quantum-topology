/-
Means and potentials of a map over balls.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Superposition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Means and potentials over balls

The mean of a smooth map `u` on `ℝⁿ` over the ball of radius `r` is a smoothing operator.  The
potential is an operator that tends to zero with `r` and inverts the Laplacian up to the mean:
`∑ ∂_i² (ballPotential r u) = ballMean r u - u`.  Both are superpositions of translates.

## Main definitions and results

* `BVTheory.ballMean`, `BVTheory.ballPotential`.
* `BVTheory.laplacian_ballPotential`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Metric FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ}

/-- The integral that makes the density of the mean a probability density. -/
def ballMass (n : ℕ) : ℝ := ∫ x : Rn n, 2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2)

/-- A bump function supported in the unit ball. -/
def ballBump (n : ℕ) (x : Rn n) : ℝ := (ballMass n)⁻¹ * expNegInvGlue (1 - ‖x‖ ^ 2)

/-- The density `ρ` of the mean over the unit ball; the bump function has the derivatives
`-x_i ρ`. -/
def ballDensity (n : ℕ) (x : Rn n) : ℝ :=
  (ballMass n)⁻¹ * (2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2))

private theorem deriv_expNegInvGlue (s : ℝ) :
    deriv expNegInvGlue s = (s⁻¹) ^ 2 * expNegInvGlue s := by
  simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s).deriv

private theorem contDiff_deriv_expNegInvGlue : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
  (contDiff_infty_iff_deriv.1 expNegInvGlue.contDiff).2

theorem contDiff_ballBump : ContDiff ℝ ∞ (ballBump n) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem contDiff_ballDensity : ContDiff ℝ ∞ (ballDensity n) :=
  contDiff_const.mul (contDiff_const.mul
    (contDiff_deriv_expNegInvGlue.comp (contDiff_const.sub (contDiff_norm_sq ℝ))))

theorem ballBump_neg (x : Rn n) : ballBump n (-x) = ballBump n x := by simp [ballBump]

theorem ballDensity_neg (x : Rn n) : ballDensity n (-x) = ballDensity n x := by simp [ballDensity]

theorem ballBump_eq_zero {x : Rn n} (hx : x ∉ closedBall 0 1) : ballBump n x = 0 := by
  have h : 1 < ‖x‖ := by simpa using hx
  rw [ballBump, expNegInvGlue.zero_of_nonpos (by nlinarith), mul_zero]

theorem ballDensity_eq_zero {x : Rn n} (hx : x ∉ closedBall 0 1) : ballDensity n x = 0 := by
  have h : 1 < ‖x‖ := by simpa using hx
  rw [ballDensity, deriv_expNegInvGlue, expNegInvGlue.zero_of_nonpos (by nlinarith)]
  simp

theorem ballMass_pos : 0 < ballMass n := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ (fun x => ?_) ?_
  · exact continuous_const.mul (contDiff_deriv_expNegInvGlue.continuous.comp
      (continuous_const.sub (continuous_norm.pow 2)))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Rn n) 1) fun x hx => ?_
    have h : 1 < ‖x‖ := by simpa using hx
    simp [deriv_expNegInvGlue, expNegInvGlue.zero_of_nonpos (by nlinarith : 1 - ‖x‖ ^ 2 ≤ 0)]
  · rw [Pi.zero_apply, deriv_expNegInvGlue]
    have := expNegInvGlue.nonneg (1 - ‖x‖ ^ 2)
    positivity
  · have := expNegInvGlue.pos_of_pos one_pos
    simp [deriv_expNegInvGlue, this.ne']

theorem integral_ballDensity : ∫ x, ballDensity n x = 1 := by
  exact (integral_const_mul _ _).trans (inv_mul_cancel₀ ballMass_pos.ne')

/-- The derivatives of the bump function. -/
theorem partialDeriv_ballBump (i : Fin n) (x : Rn n) :
    partialDeriv i (ballBump n) x = -(x i * ballDensity n x) := by
  have h : HasFDerivAt (ballBump n) ((ballMass n)⁻¹ • deriv expNegInvGlue (1 - ‖x‖ ^ 2) •
      -((2 : ℕ) • innerSL ℝ x : Rn n →L[ℝ] ℝ)) x :=
    (((expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1)).const_mul _
  rw [partialDeriv, h.fderiv]
  simp [ballDensity, EuclideanSpace.inner_single_right]
  ring

section Operators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The mean of a map over the ball of radius `r`: the integral of `ρ(z) u(x + r z)`. -/
def ballMean (r : ℝ) (u : Rn n → V) : Rn n → V :=
  superpose volume (closedBall 0 1) (ballDensity n) (fun z => r • z) u

/-- The potential of a map over the ball of radius `r`: the integral over `s ∈ [0, r]` of `s` times
the integral of `σ(z) u(x + s z)`, `σ` the bump function. -/
def ballPotential (r : ℝ) (u : Rn n → V) : Rn n → V :=
  r ^ 2 • superpose volume (Icc 0 1 ×ˢ closedBall 0 1) (fun p : ℝ × Rn n => p.1 * ballBump n p.2)
    (fun p => (r * p.1) • p.2) u

variable [CompleteSpace V] {u : Rn n → V}

/-- The mean over the ball of radius zero. -/
theorem ballMean_zero (u : Rn n → V) (x : Rn n) : ballMean 0 u x = u x := by
  simp only [ballMean, superpose, zero_smul, add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [ballDensity_eq_zero hz],
    integral_smul_const, integral_ballDensity, one_smul]

/-- The means over balls of varying radius have the potential of the Laplacian as derivative. -/
theorem hasDerivAt_ballMean (hu : ContDiff ℝ ∞ u) (r : ℝ) (x : Rn n) :
    HasDerivAt (fun r => ballMean r u x)
      (r • ∫ z in closedBall 0 1, ballBump n z • ∑ i, partialDeriv i (partialDeriv i u) (x + r • z))
      r := by
  have hK := isCompact_closedBall (0 : Rn n) 1
  have hf : ContDiff ℝ ∞ fun p : ℝ × Rn n => u (x + p.1 • p.2) :=
    hu.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))
  have h := ((contDiff_setIntegral (μ := volume) hK contDiff_ballDensity.continuous
    hf).differentiable (by simp) r).hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, fderiv_setIntegral hK contDiff_ballDensity.continuous hf] at h
  refine h.congr_deriv ?_
  -- the derivative along the ray, in coordinates
  have hray : ∀ z : Rn n, fderiv ℝ (fun s : ℝ => u (x + s • z)) r 1 =
      ∑ i, z i • partialDeriv i u (x + r • z) := fun z => by
    have h : HasDerivAt (fun s : ℝ => u (x + s • z)) (fderiv ℝ u (x + r • z) ((1 : ℝ) • z)) r :=
      (hu.differentiable (by simp) (x + r • z)).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id r).smul_const z).const_add x)
    rw [fderiv_apply_one_eq_deriv, h.deriv, one_smul]
    generalize x + r • z = y
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z]
    simp [partialDeriv]
  have hc : ∀ {φ : Rn n → ℝ} {v : Rn n → V}, Continuous φ → (∀ z ∉ closedBall 0 1, φ z = 0) →
      Continuous v → Integrable (fun z => φ z • v z) volume := fun hφ h0 hv =>
    (hφ.smul hv).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz => by
      simp [h0 z hz])
  -- integration by parts
  have hparts : ∀ i : Fin n, ∫ z, (z i * ballDensity n z) • partialDeriv i u (x + r • z) =
      r • ∫ z, ballBump n z • partialDeriv i (partialDeriv i u) (x + r • z) := fun i => by
    have hg : ContDiff ℝ ∞ fun z : Rn n => partialDeriv i u (x + r • z) :=
      (contDiff_partialDeriv hu i).comp (contDiff_const.add (contDiff_id.const_smul r))
    have hgd : ∀ z, fderiv ℝ (fun z : Rn n => partialDeriv i u (x + r • z)) z
        (EuclideanSpace.single i 1) = r • partialDeriv i (partialDeriv i u) (x + r • z) :=
      fun z => by
        have ha : HasFDerivAt (fun z : Rn n => x + r • z) (r • ContinuousLinearMap.id ℝ (Rn n)) z :=
          ((hasFDerivAt_id z).const_smul r).const_add x
        have h := HasFDerivAt.comp (g := partialDeriv i u) z
          ((contDiff_partialDeriv hu i).differentiable (by simp) _).hasFDerivAt ha
        refine (congrArg (fun L : Rn n →L[ℝ] V => L (EuclideanSpace.single i 1)) h.fderiv).trans ?_
        simp [partialDeriv]
    have hb := contDiff_ballBump (n := n)
    have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := ballBump n) (g := fun z : Rn n => partialDeriv i u (x + r • z))
      (v := EuclideanSpace.single i 1)
      (hc (contDiff_partialDeriv hb i).continuous (fun z hz =>
        (partialDeriv_ballBump i z).trans (by simp [ballDensity_eq_zero hz])) hg.continuous)
      (hc hb.continuous (fun z hz => ballBump_eq_zero hz)
        (contDiff_partialDeriv hg i).continuous)
      (hc hb.continuous (fun z hz => ballBump_eq_zero hz) hg.continuous)
      (fun z _ => hb.differentiable (by simp) z) fun z _ => hg.differentiable (by simp) z
    simp only [hgd, smul_comm _ r] at e
    rw [integral_smul] at e
    rw [e, ← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have := partialDeriv_ballBump i z
    simp only [partialDeriv] at this
    simp [this]
  have hpd := fun i => contDiff_partialDeriv hu i
  have hcomp : ∀ {v : Rn n → V}, ContDiff ℝ ∞ v → Continuous fun z : Rn n => v (x + r • z) :=
    fun hv => hv.continuous.comp (continuous_const.add (continuous_id.const_smul r))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [ballDensity_eq_zero hz],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [ballBump_eq_zero hz]]
  simp only [hray, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ fun i _ => hc (φ := fun z => ballDensity n z * z i)
      (contDiff_ballDensity.continuous.mul (by fun_prop))
      (fun z hz => by simp [ballDensity_eq_zero hz]) (hcomp (hpd i)),
    integral_finsetSum _ fun i _ => hc contDiff_ballBump.continuous
      (fun z hz => ballBump_eq_zero hz) (hcomp (contDiff_partialDeriv (hpd i) i)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hparts]
  simp only [mul_comm]

section Potential

omit [CompleteSpace V]

theorem isCompact_cylinder : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Rn n) 1) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem continuous_cylinderWeight : Continuous fun p : ℝ × Rn n => p.1 * ballBump n p.2 :=
  continuous_fst.mul (contDiff_ballBump.continuous.comp continuous_snd)

theorem contDiff_cylinderTranslate (r : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × Rn n => (r * p.1) • p.2 :=
  (contDiff_const.mul contDiff_fst).smul contDiff_snd

/-- Potentials commute with finite sums. -/
theorem ballPotential_sum (r : ℝ) {ι : Type*} (s : Finset ι) {u : ι → Rn n → V}
    (hu : ∀ i ∈ s, Continuous (u i)) :
    ballPotential r (∑ i ∈ s, u i) = ∑ i ∈ s, ballPotential r (u i) := by
  rw [ballPotential, superpose_sum isCompact_cylinder continuous_cylinderWeight
    (contDiff_cylinderTranslate r).continuous s hu, Finset.smul_sum]
  rfl

/-- The potential at a point depends on the values in the ball of the radius around it. -/
theorem ballPotential_eq_zero {r : ℝ} {x : Rn n} (h : ∀ y, dist x y ≤ |r| → u y = 0) :
    ballPotential r u x = 0 := by
  rw [ballPotential, Pi.smul_apply, superpose, setIntegral_eq_zero_of_forall_eq_zero, smul_zero]
  rintro ⟨s, z⟩ ⟨⟨hs0, hs1⟩, hz⟩
  rw [h _ ?_, smul_zero]
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rw [dist_self_add_right, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hs0]
  calc |r| * s * ‖z‖ ≤ |r| * 1 * 1 := by gcongr
    _ = |r| := by ring

/-- The potential as an iterated integral. -/
theorem ballPotential_apply (hu : Continuous u) (r : ℝ) (x : Rn n) :
    ballPotential r u x = ∫ s in (0 : ℝ)..1, (r ^ 2 * s) •
      ∫ z in closedBall 0 1, ballBump n z • u (x + (r * s) • z) := by
  have h := integrableOn_superpose (μ := (volume : Measure (ℝ × Rn n))) isCompact_cylinder
    continuous_cylinderWeight (contDiff_cylinderTranslate r).continuous hu x
  rw [ballPotential, Pi.smul_apply, superpose, Measure.volume_eq_prod, setIntegral_prod _ h,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc, ← integral_smul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [mul_smul, integral_smul]

end Potential

/-- The potential of a smooth map is smooth. -/
theorem contDiff_ballPotential (hu : ContDiff ℝ ∞ u) (r : ℝ) : ContDiff ℝ ∞ (ballPotential r u) :=
  contDiff_const.smul (contDiff_superpose isCompact_cylinder continuous_cylinderWeight
    (contDiff_cylinderTranslate r) hu)

/-- Potentials commute with partial derivatives. -/
theorem partialDeriv_ballPotential (hu : ContDiff ℝ ∞ u) (r : ℝ) (i : Fin n) :
    partialDeriv i (ballPotential r u) = ballPotential r (partialDeriv i u) := by
  rw [ballPotential, partialDeriv_const_smul _ (contDiff_superpose isCompact_cylinder
    continuous_cylinderWeight (contDiff_cylinderTranslate r) hu), partialDeriv_superpose
    isCompact_cylinder continuous_cylinderWeight (contDiff_cylinderTranslate r) hu, ballPotential]

/-- **The Laplacian of the potential** is the difference of the mean and the map. -/
theorem laplacian_ballPotential (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    ∑ i, partialDeriv i (partialDeriv i (ballPotential r u)) = ballMean r u - u := by
  have hpd := fun i => contDiff_partialDeriv (contDiff_partialDeriv hu i) i
  have e : ∑ i, partialDeriv i (partialDeriv i (ballPotential r u)) =
      ballPotential r (∑ i, partialDeriv i (partialDeriv i u)) := by
    rw [ballPotential_sum r _ fun i _ => (hpd i).continuous]
    exact Finset.sum_congr rfl fun i _ => by
      rw [partialDeriv_ballPotential hu, partialDeriv_ballPotential (contDiff_partialDeriv hu i)]
  have hL : ContDiff ℝ ∞ (∑ i, partialDeriv i (partialDeriv i u)) := by
    simpa [Finset.sum_fn] using ContDiff.sum (s := Finset.univ) fun i _ => hpd i
  funext x
  rw [e, ballPotential_apply hL.continuous]
  have hd : ∀ s : ℝ, HasDerivAt (fun s => ballMean (r * s) u x) ((r ^ 2 * s) •
      ∫ z in closedBall 0 1, ballBump n z • (∑ i, partialDeriv i (partialDeriv i u))
        (x + (r * s) • z)) s := fun s => by
    have h := (hasDerivAt_ballMean hu (r * s) x).scomp s ((hasDerivAt_id s).const_mul r)
    refine h.congr_deriv ?_
    simp only [mul_one, smul_smul, Finset.sum_apply]
    ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt fun s _ => hd s, mul_one, mul_zero,
    ballMean_zero, Pi.sub_apply]
  exact (continuous_const.mul continuous_id |>.smul (contDiff_setIntegral
    (isCompact_closedBall _ _) contDiff_ballBump.continuous
    (f := fun p : ℝ × Rn n => (∑ i, partialDeriv i (partialDeriv i u)) (x + (r * p.1) • p.2))
    (hL.comp (contDiff_const.add ((contDiff_const.mul contDiff_fst).smul
      contDiff_snd)))).continuous).intervalIntegrable _ _

end Operators

end BVTheory
