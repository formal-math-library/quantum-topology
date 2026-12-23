/-
Pushing the punctured cells off the balls around the punctures.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Immersive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The periodic radial squeeze

For `0 < r`, `0 < d` and `r + 2 * d < 1/2`, a radial map about each puncture, the identity from
radius `r + 2 * d` on, carries the punctured cells immersively outside the balls of radius `r`.

## Main definitions

* `PuncturedTorus.squeeze r d`.
-/

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace PuncturedTorus

/-- An increasing profile, affine near zero and the identity from `r + 2 * d` on. -/
def squeezeProfile (r d σ : ℝ) : ℝ :=
  Real.smoothTransition ((σ - (r + d)) / d) * σ +
    (1 - Real.smoothTransition ((σ - (r + d)) / d)) * (r + d * σ)

variable {r d σ : ℝ}

theorem squeezeProfile_of_le (hd : 0 < d) (h : r + 2 * d ≤ σ) : squeezeProfile r d σ = σ := by
  rw [squeezeProfile, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ hd]; linarith)]
  ring

theorem le_squeezeProfile (hd : 0 < d) (hσ : 0 ≤ σ) : r ≤ squeezeProfile r d σ := by
  rcases le_or_gt σ (r + d) with h | h
  · rw [squeezeProfile, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
    nlinarith
  · have h1 := Real.smoothTransition.nonneg ((σ - (r + d)) / d)
    have h2 := Real.smoothTransition.le_one ((σ - (r + d)) / d)
    rw [squeezeProfile]
    nlinarith [mul_nonneg h1 (show (0 : ℝ) ≤ σ - r by linarith),
      mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hd.le hσ)]

theorem squeezeProfile_lt (hd : 0 < d) (hrd : r + d < 1 / 2) (hσ : σ < 1 / 2) :
    squeezeProfile r d σ < 1 / 2 := by
  have h1 := Real.smoothTransition.nonneg ((σ - (r + d)) / d)
  have h2 := Real.smoothTransition.le_one ((σ - (r + d)) / d)
  have h3 : r + d * σ < 1 / 2 := by nlinarith
  rw [squeezeProfile]
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hσ.le), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3.le)]

theorem contDiff_squeezeProfile : ContDiff ℝ ∞ (squeezeProfile r d) := by
  unfold squeezeProfile
  fun_prop

/-- The profile has positive derivative. -/
theorem deriv_squeezeProfile_pos (hd : 0 < d) (hr : 0 < r) (hrd : r + 2 * d < 1 / 2) :
    0 < deriv (squeezeProfile r d) σ := by
  set χ := fun s => Real.smoothTransition ((s - (r + d)) / d) with hχ
  have hχd : HasDerivAt χ (deriv χ σ) σ :=
    (((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const d)).differentiable one_ne_zero σ).hasDerivAt
  have h : HasDerivAt (squeezeProfile r d) (deriv χ σ * σ + χ σ * 1 +
      (-deriv χ σ * (r + d * σ) + (1 - χ σ) * (d * 1))) σ :=
    (hχd.mul (hasDerivAt_id σ)).add
      ((hχd.const_sub 1).mul (((hasDerivAt_id σ).const_mul d).const_add r))
  rw [h.deriv]
  have hmono : Monotone χ := fun a b hab =>
    Real.smoothTransition.monotone (by gcongr)
  have h0 : 0 ≤ deriv χ σ := hmono.deriv_nonneg
  have h1 : 0 ≤ χ σ := Real.smoothTransition.nonneg _
  have h2 : χ σ ≤ 1 := Real.smoothTransition.le_one _
  have h3 : 0 ≤ deriv χ σ * (σ - r - d * σ) := by
    rcases lt_or_ge σ (r + d) with hσ | hσ
    · have : χ =ᶠ[𝓝 σ] fun _ => 0 := (eventually_lt_nhds hσ).mono fun s hs =>
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      rw [this.deriv_eq, deriv_const, zero_mul]
    · exact mul_nonneg h0 (by nlinarith)
  rcases h1.eq_or_lt with h4 | h4
  · rw [← h4]
    linarith
  · have := mul_nonneg (sub_nonneg.2 h2) hd.le
    linarith

section radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : ℝ → ℝ}

/-- A radial map with positive, increasing profile is an immersion away from the origin. -/
theorem isImmersiveAt_radial (hφ : ContDiff ℝ ∞ φ) {z : E} (hz : z ≠ 0) (hpos : 0 < φ ‖z‖)
    (hder : 0 < deriv φ ‖z‖) : IsImmersiveAt (fun y : E => (φ ‖y‖ / ‖y‖) • y) z := by
  refine ⟨(eventually_ne_nhds hz).mono fun y hy => ?_, ?_⟩
  · exact ((hφ.contDiffAt.comp y (contDiffAt_norm ℝ hy)).div (contDiffAt_norm ℝ hy)
      (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have hs : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : HasFDerivAt (fun y : E => ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sqrt (pow_ne_zero 2 hs.ne')
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm)
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Real.sqrt_sq (norm_nonneg z), Nat.cast_ofNat]
    field_simp
  have hk : HasDerivAt (fun s => φ s / s) ((deriv φ ‖z‖ * ‖z‖ - φ ‖z‖ * 1) / ‖z‖ ^ 2) ‖z‖ :=
    ((hφ.differentiable (by simp)) ‖z‖).hasDerivAt.div (hasDerivAt_id _) hs.ne'
  have hD : HasFDerivAt (fun y : E => (φ ‖y‖ / ‖y‖) • y) _ z :=
    (hk.comp_hasFDerivAt z hn).smul (hasFDerivAt_id z)
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, Function.comp_apply] at hv
  have h := congrArg (fun w => ⟪z, w⟫) hv
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right] at h
  have h' : deriv φ ‖z‖ * ⟪z, v⟫ = 0 := by
    rw [← h]
    field_simp
    ring
  rw [(mul_eq_zero.1 h').resolve_left hder.ne', mul_zero, mul_zero, zero_smul, add_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left (div_pos hpos hs).ne'

end radial

variable {n : ℕ}

/-- The periodic radial squeeze about the punctures. -/
def squeeze (r d : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  centre x + (squeezeProfile r d (puncDist x) / puncDist x) • (x - centre x)

theorem squeeze_add_intVec (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    squeeze r d (x + intVec k) = squeeze r d x + intVec k := by
  simp only [squeeze, puncDist_add_intVec, centre_add_intVec, add_sub_add_right_eq_sub]
  abel

theorem squeeze_of_le (hd : 0 < d) (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (h : r + 2 * d ≤ puncDist x) : squeeze r d x = x := by
  rw [squeeze, squeezeProfile_of_le hd h, div_self (by linarith), one_smul, add_sub_cancel]

/-- The squeeze lands outside the balls of radius `r`. -/
theorem le_puncDist_squeeze (hd : 0 < d) (hr : 0 < r) (hrd : r + 2 * d < 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < puncDist x) : r ≤ puncDist (squeeze r d x) := by
  rcases lt_or_ge (puncDist x) (r + 2 * d) with h | h
  · have hn : ‖squeeze r d x - centre x‖ = squeezeProfile r d (puncDist x) := by
      rw [squeeze, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← puncDist,
        abs_of_nonneg (div_nonneg (hr.le.trans (le_squeezeProfile hd hx.le)) hx.le),
        div_mul_cancel₀ _ hx.ne']
    have hc : centre (squeeze r d x) = centre x :=
      centre_eq (k := fun i => ⌊x i⌋) (fun i => rfl)
        (by rw [hn]; exact squeezeProfile_lt hd (by linarith) (h.trans hrd))
    show r ≤ ‖squeeze r d x - centre (squeeze r d x)‖
    rw [hc, hn]
    exact le_squeezeProfile hd hx.le
  · rw [squeeze_of_le hd hr h]
    linarith

/-- The squeeze is an immersion away from the punctures. -/
theorem isImmersiveAt_squeeze (hd : 0 < d) (hr : 0 < r) (hrd : r + 2 * d < 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < puncDist x) : IsImmersiveAt (squeeze r d) x := by
  rcases lt_or_ge (puncDist x) (1 / 2) with h | h
  · set c := centre x with hc
    have hz : x - c ≠ 0 := norm_pos_iff.1 hx
    have hR := isImmersiveAt_radial (E := EuclideanSpace ℝ (Fin n))
      (contDiff_squeezeProfile (r := r) (d := d)) hz
      (hr.trans_le (le_squeezeProfile hd (norm_nonneg _))) (deriv_squeezeProfile_pos hd hr hrd)
    refine (((isImmersiveAt_add_const c).comp hR).comp
      (g := fun y => y - c) ?_).congr ?_
    · exact isImmersiveAt_of_leftInverse (l := fun y => y + c) (contDiff_id.sub contDiff_const)
        (differentiableAt_id.add_const c) (Eventually.of_forall fun y => by simp)
    · filter_upwards [eventually_centre_eq h] with y hy
      simp only [squeeze, puncDist, hy, ← hc, Function.comp]
      exact add_comm _ _
  · have he : ∀ᶠ y in 𝓝 x, r + 2 * d < puncDist y :=
      continuous_puncDist.continuousAt.eventually_const_lt (hrd.trans_le h)
    refine (isImmersiveAt_of_linear (ContinuousLinearMap.id ℝ _) Function.injective_id).congr ?_
    filter_upwards [he] with y hy
    exact squeeze_of_le hd hr hy.le

end PuncturedTorus

end
