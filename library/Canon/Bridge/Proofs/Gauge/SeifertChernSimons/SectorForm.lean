import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A closed angular form with support in a sector

The angle form about `-2` less the differential of a cut-off branch of the angle: it is closed,
equals the angle form on the unit disc about `-2`, and vanishes outside that disc of radius
`3/2` and the half plane to the left of `-2`.  Its mirror image is the same about `2`, so the two
have disjoint supports.

## Main results

* `Gauge.sectorForm_of_lt_one`, `Gauge.sectorForm_eq_zero`, `Gauge.fderiv_sectorForm_comm`.
-/

noncomputable section

open Filter Set Complex
open scoped ContDiff Topology

namespace Gauge

/-- A smooth function that is `0` on the disc of radius `r` and `1` from the square radius
`r ^ 2 + 1` on. -/
def radialCutoff (r : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (normSq z - r ^ 2)

/-- The cut-off branch of the angle. -/
def holeBump (w : ℂ) : ℝ :=
  radialCutoff 1 w * Real.smoothTransition (2 * w.re / ‖w‖ + 1) * w.arg

/-- The closed angular form about `-2`. -/
def sectorForm (z v : ℂ) : ℝ := (v / (z + 2)).im - fderiv ℝ holeBump (z + 2) v

theorem contDiff_radialCutoff (r : ℝ) : ContDiff ℝ ∞ (radialCutoff r) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simpa [normSq_eq_norm_sq] using contDiff_norm_sq (E := ℂ) ℝ (n := ∞)
  exact Real.smoothTransition.contDiff.comp (h.sub contDiff_const)

theorem radialCutoff_of_le {r : ℝ} {z : ℂ} (h : ‖z‖ ≤ r) : radialCutoff r z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem radialCutoff_of_ge {r : ℝ} {z : ℂ} (h : r ^ 2 + 1 ≤ ‖z‖ ^ 2) : radialCutoff r z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [normSq_eq_norm_sq]; linarith)

theorem hasFDerivAt_arg {z : ℂ} (hz : z ∈ slitPlane) :
    HasFDerivAt arg (imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))) z := by
  have h := imCLM.hasFDerivAt.comp z (hasStrictFDerivAt_log_real hz).hasFDerivAt
  exact h.congr_of_eventuallyEq (.of_forall fun w => (log_im w).symm)

theorem contDiffAt_arg {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ arg z := by
  have h := imCLM.contDiff.contDiffAt.comp z ((contDiffAt_log (n := ∞) hz).restrict_scalars ℝ)
  exact h.congr_of_eventuallyEq (.of_forall fun w => (log_im w).symm)

theorem fderiv_arg_apply {z : ℂ} (hz : z ∈ slitPlane) (v : ℂ) :
    fderiv ℝ arg z v = (v / z).im := by
  rw [(hasFDerivAt_arg hz).fderiv]
  simp [div_eq_inv_mul]

theorem contDiffAt_holeBump {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ holeBump w := by
  have hq : ContDiffAt ℝ ∞ (fun w : ℂ => 2 * w.re / ‖w‖ + 1) w :=
    ((contDiffAt_const.mul reCLM.contDiff.contDiffAt).div (contDiffAt_norm ℝ hw)
      (norm_ne_zero_iff.2 hw)).add contDiffAt_const
  by_cases hs : w ∈ slitPlane
  · exact ((contDiff_radialCutoff 1).contDiffAt.mul
      (Real.smoothTransition.contDiff.contDiffAt.comp w hq)).mul (contDiffAt_arg hs)
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hlt : 2 * w.re / ‖w‖ + 1 < 0 := by
      have h1 : ‖w‖ = -w.re := by
        rw [← abs_re_eq_norm.2 hs.2, abs_of_nonpos hs.1]
      have h2 : w.re ≠ 0 := fun h => hw (Complex.ext h hs.2)
      rw [h1, mul_div_assoc, div_neg, div_self h2]
      norm_num
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hq.continuousAt.eventually (eventually_lt_nhds hlt)] with y hy
    simp [holeBump, Real.smoothTransition.zero_of_nonpos hy.le]

theorem holeBump_eq_zero {w : ℂ} (h : ‖w‖ ≤ 1) : holeBump w = 0 := by
  simp [holeBump, radialCutoff_of_le h]

theorem holeBump_eq_arg {w : ℂ} (hr : 2 ≤ ‖w‖ ^ 2) (hre : 0 ≤ w.re) : holeBump w = w.arg := by
  rw [holeBump, radialCutoff_of_ge (by linarith), one_mul,
    Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (by positivity)), one_mul]

theorem contDiffAt_sectorForm {z : ℂ} (hz : z ≠ -2) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun y => sectorForm y v) z := by
  have h0 : z + 2 ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  have hadd : ContDiffAt ℝ ∞ (fun y : ℂ => y + 2) z := contDiffAt_id.add contDiffAt_const
  refine (imCLM.contDiff.contDiffAt.comp z
    (((contDiffAt_const (c := v)).mul (hadd.inv h0)).congr_of_eventuallyEq
      (.of_forall fun y => div_eq_mul_inv v (y + 2)))).sub ?_
  exact ((ContDiffAt.fderiv_right (contDiffAt_holeBump h0) (m := ∞) le_rfl).comp z hadd).clm_apply
    contDiffAt_const

/-- On the unit disc about `-2` the form is the angle. -/
theorem sectorForm_of_lt_one {z : ℂ} (h : ‖z + 2‖ < 1) (v : ℂ) :
    sectorForm z v = (v / (z + 2)).im := by
  have he : holeBump =ᶠ[𝓝 (z + 2)] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
    exact holeBump_eq_zero (le_of_lt hw)
  simp [sectorForm, he.fderiv_eq]

/-- Outside the disc of radius `3/2` and right of the hole the form vanishes. -/
theorem sectorForm_eq_zero {z : ℂ} (hr : 3 / 2 < ‖z + 2‖) (hre : -2 < z.re) (v : ℂ) :
    sectorForm z v = 0 := by
  have hre' : 0 < (z + 2).re := by simpa using by linarith
  have he : holeBump =ᶠ[𝓝 (z + 2)] arg := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr,
      (isOpen_lt continuous_const continuous_re).mem_nhds hre'] with w h1 h2
    exact holeBump_eq_arg (by nlinarith [norm_nonneg w, show (3 : ℝ) / 2 < ‖w‖ from h1]) (le_of_lt h2)
  rw [sectorForm, he.fderiv_eq, fderiv_arg_apply (mem_slitPlane_iff.2 (Or.inl hre')), sub_self]

/-- The form is closed. -/
theorem fderiv_sectorForm_comm {z : ℂ} (hz : z ≠ -2) (u v : ℂ) :
    fderiv ℝ (fun y => sectorForm y v) z u = fderiv ℝ (fun y => sectorForm y u) z v := by
  have h0 : z + 2 ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  have hD := ((contDiffAt_holeBump h0).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hadd : HasFDerivAt (fun y : ℂ => y + 2) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const 2
  have key : ∀ a b : ℂ, fderiv ℝ (fun y => sectorForm y b) z a =
      (-(a * b) / (z + 2) ^ 2).im - fderiv ℝ (fderiv ℝ holeBump) (z + 2) a b := by
    intro a b
    have h1 : HasFDerivAt (fun y : ℂ => (b / (y + 2)).im)
        (imCLM.comp ((-b / (z + 2) ^ 2) • (1 : ℂ →L[ℝ] ℂ))) z := by
      have hi : HasDerivAt (fun y : ℂ => b / (y + 2)) (-b / (z + 2) ^ 2) z := by
        exact ((hasDerivAt_const z b).div ((hasDerivAt_id z).add_const 2) h0).congr_deriv (by simp)
      exact imCLM.hasFDerivAt.comp z hi.complexToReal_fderiv
    have h2 : HasFDerivAt (fun y : ℂ => fderiv ℝ holeBump (y + 2) b)
        (((fderiv ℝ (fderiv ℝ holeBump) (z + 2)).comp (ContinuousLinearMap.id ℝ ℂ)).flip b) z :=
      ((hD.hasFDerivAt.comp z hadd).clm_apply (hasFDerivAt_const b z)).congr_fderiv (by simp)
    have hsum : HasFDerivAt (fun y => sectorForm y b) _ z := h1.sub h2
    rw [hsum.fderiv]
    simp [neg_div, mul_comm, mul_div_assoc]
  rw [key, key, mul_comm u v,
    ((contDiffAt_holeBump h0).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) u v]

end Gauge

end
