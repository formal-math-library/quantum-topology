/-
Directions, smooth steps of the radius, and functions of the ball built from them.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.DomainPieces

/-!
# Functions of the direction and the radius

A domain of the ball given slice by slice is cut out by `G (direction) - profile (radius)`.  Such
a function is regular at a zero as soon as `G` is regular there wherever the profile is
stationary.

## Main definitions and results

* `FarFloer.HaydenSundberg.sliceDir`, `FarFloer.HaydenSundberg.sliceStep`.
* `FarFloer.HaydenSundberg.fderiv_radial_ne_zero`.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The direction of a vector. -/
def sliceDir (y : E4) : E4 :=
  ‖y‖⁻¹ • y

/-- The smooth step from `0` at `a` to `1` at `b`. -/
def sliceStep (a b r : ℝ) : ℝ :=
  Real.smoothTransition ((r - a) / (b - a))

section profile

variable {a b r : ℝ}

/-- Below its start the step vanishes. -/
theorem sliceStep_eq_zero (hab : a < b) (hr : r ≤ a) : sliceStep a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Above its end the step is one. -/
theorem sliceStep_eq_one (hab : a < b) (hr : b ≤ r) : sliceStep a b r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step is smooth. -/
theorem contDiff_sliceStep : ContDiff ℝ ∞ (sliceStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The step increases strictly inside its interval. -/
theorem deriv_sliceStep_pos (ha : a < r) (hb : r < b) : 0 < deriv (sliceStep a b) r := by
  have hab : a < b := ha.trans hb
  have h0 : 0 < (r - a) / (b - a) := div_pos (by linarith) (by linarith)
  have h1 : (r - a) / (b - a) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((r - a) / (b - a))).hasDerivAt.comp r
    (((hasDerivAt_id r).sub_const a).div_const (b - a)))
  rw [show sliceStep a b = Real.smoothTransition ∘ fun x => (id x - a) / (b - a) from rfl,
    h.deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos h0 h1) (div_pos one_pos (by linarith))

end profile

/-- The direction of a non-zero vector is a unit vector. -/
theorem norm_sliceDir {y : E4} (hy : y ≠ 0) : ‖sliceDir y‖ = 1 := by
  rw [sliceDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

/-- The direction does not change along a ray. -/
theorem sliceDir_smul {s : ℝ} (hs : 0 < s) (y : E4) : sliceDir (s • y) = sliceDir y := by
  rw [sliceDir, sliceDir, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]

/-- The direction of a unit vector is itself. -/
theorem sliceDir_of_norm {y : E4} (hy : ‖y‖ = 1) : sliceDir y = y := by
  rw [sliceDir, hy, inv_one, one_smul]

/-- The direction is smooth away from the centre. -/
theorem contDiffAt_sliceDir {y : E4} (hy : y ≠ 0) : ContDiffAt ℝ ∞ sliceDir y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id

/-- **A function `G (direction) - profile (radius)` is regular at its zero `y`** when `G` is
regular at that value wherever the profile is stationary. -/
theorem fderiv_radial_ne_zero {G : E4 → ℝ} {c : ℝ → ℝ} {y : E4} (hy : y ≠ 0)
    (hG : ContDiffAt ℝ ∞ G (sliceDir y)) (hc : DifferentiableAt ℝ c ‖y‖)
    (hreg : deriv c ‖y‖ = 0 → fderiv ℝ (G ∘ sliceDir) (sliceDir y) ≠ 0) :
    fderiv ℝ (fun z => G (sliceDir z) - c ‖z‖) y ≠ 0 := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hGd : DifferentiableAt ℝ (G ∘ sliceDir) y :=
    (hG.comp y (contDiffAt_sliceDir hy)).differentiableAt (by simp)
  have hn : HasFDerivAt (fun z => c ‖z‖) (deriv c ‖y‖ • fderiv ℝ (‖·‖) y) y :=
    hc.hasDerivAt.comp_hasFDerivAt y
      (((contDiffAt_norm ℝ (n := ∞) hy).differentiableAt (by simp)).hasFDerivAt)
  intro h
  have hF : HasFDerivAt (fun z => G (sliceDir z) - c ‖z‖) (0 : E4 →L[ℝ] ℝ) y := by
    rw [← h]
    exact ((hGd.hasFDerivAt.sub hn).differentiableAt).hasFDerivAt
  rcases eq_or_ne (deriv c ‖y‖) 0 with h0 | h0
  · apply hreg h0
    have hGy : HasFDerivAt (G ∘ sliceDir) (0 : E4 →L[ℝ] ℝ) y := by
      have := hF.add hn
      rw [h0, zero_smul, add_zero] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
    have hsy : ‖y‖ • sliceDir y = y := by
      rw [sliceDir, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hcomp := (hsy.symm ▸ hGy : HasFDerivAt (G ∘ sliceDir) (0 : E4 →L[ℝ] ℝ)
      (‖y‖ • sliceDir y)).comp (sliceDir y) ((hasFDerivAt_id (sliceDir y)).const_smul ‖y‖)
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).fderiv.trans
      (ContinuousLinearMap.zero_comp _)
    exact (congrArg G (sliceDir_smul hr z)).symm
  · -- along the ray only the profile moves
    have hl : HasDerivAt (fun t : ℝ => t • y) y 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
    have h1 := ((one_smul ℝ y).symm ▸ hF :
      HasFDerivAt (fun z => G (sliceDir z) - c ‖z‖) (0 : E4 →L[ℝ] ℝ) ((1 : ℝ) • y)).comp_hasDerivAt
      (1 : ℝ) hl
    have h2 : HasDerivAt (fun t : ℝ => G (sliceDir y) - c (t * ‖y‖)) (-(deriv c ‖y‖ * ‖y‖)) 1 := by
      have hm : HasDerivAt (fun t : ℝ => t * ‖y‖) ‖y‖ 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖y‖
      exact (((one_mul ‖y‖).symm ▸ hc.hasDerivAt : HasDerivAt c (deriv c ‖y‖) (1 * ‖y‖)).comp
        (1 : ℝ) hm).const_sub _
    have h3 := h2.unique (h1.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds one_pos] with t (ht : 0 < t)
      show _ = G (sliceDir (t • y)) - c ‖t • y‖
      rw [sliceDir_smul ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht]))
    simp [h0, hr.ne'] at h3

end FarFloer.HaydenSundberg

end
