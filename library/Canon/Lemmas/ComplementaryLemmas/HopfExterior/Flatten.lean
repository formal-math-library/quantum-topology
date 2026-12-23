/-
The projection of a half-space onto the closed unit disc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The projection of a half-space onto the closed unit disc

The points `(z, h)` of `ℂ × ℝ` with `0 ≤ h`, apart from the origin, are projected radially to the
upper hemisphere and then stereographically to the closed unit disc of the plane.  The fibres are
the half-lines issued from the origin, and the differential vanishes only along them.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.flatten`: the projection.
* `ComplementaryLemmas.HopfExterior.unflatten`: a section of it up to positive factors.
* `ComplementaryLemmas.HopfExterior.exists_eq_smul_of_fderiv_flatten`: the kernel of the differential.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The sum of the norm of the point `(z, h)` and its height `h`. -/
def rise (p : ℂ × ℝ) : ℝ := √(‖p.1‖ ^ 2 + p.2 ^ 2) + p.2

/-- The projection of the point `(z, h)` to the unit disc: radially to the hemisphere, then
stereographically. -/
def flatten (p : ℂ × ℝ) : ℂ := (rise p)⁻¹ • p.1

/-- The point over `d` on the paraboloid. -/
def unflatten (d : ℂ) : ℂ × ℝ := ((2 : ℝ) • d, 1 - ‖d‖ ^ 2)

/-- The squared norm is positive away from the origin. -/
theorem normSq_pos {p : ℂ × ℝ} (hp : p ≠ 0) : 0 < ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  refine (by positivity : 0 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2).lt_of_ne' fun h => hp ?_
  have h1 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]
  have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]
  exact Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- On the half-space, away from the origin, the denominator is positive. -/
theorem rise_pos {p : ℂ × ℝ} (hp : p ≠ 0) (h : 0 ≤ p.2) : 0 < rise p :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (normSq_pos hp)) h

/-- The denominator is homogeneous. -/
theorem rise_smul {c : ℝ} (hc : 0 ≤ c) (p : ℂ × ℝ) : rise (c • p) = c * rise p := by
  have h : ‖(c • p).1‖ ^ 2 + (c • p).2 ^ 2 = c ^ 2 * (‖p.1‖ ^ 2 + p.2 ^ 2) := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
    ring
  rw [rise, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, rise, Prod.smul_snd, smul_eq_mul]
  ring

/-- The projection is constant on half-lines. -/
theorem flatten_smul {c : ℝ} (hc : 0 < c) (p : ℂ × ℝ) : flatten (c • p) = flatten p := by
  unfold flatten
  rw [rise_smul hc.le, Prod.smul_fst, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne',
    one_mul]

/-- The half-space is projected to the unit disc. -/
theorem norm_flatten_le {p : ℂ × ℝ} (h : 0 ≤ p.2) : ‖flatten p‖ ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp, flatten]
  have h1 := rise_pos hp h
  unfold flatten
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_iff₀ h1, mul_one]
  have h2 : ‖p.1‖ ≤ √(‖p.1‖ ^ 2 + p.2 ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.2])
  unfold rise
  linarith

/-- A point of the half-space is a multiple of the point of the paraboloid over its projection. -/
theorem smul_unflatten {p : ℂ × ℝ} (hp : 0 < rise p) :
    (rise p / 2) • unflatten (flatten p) = p := by
  have h1 : √(‖p.1‖ ^ 2 + p.2 ^ 2) ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : ‖p.1‖ ^ 2 = rise p ^ 2 - 2 * p.2 * rise p := by
    have h3 : √(‖p.1‖ ^ 2 + p.2 ^ 2) = rise p - p.2 := by unfold rise; ring
    rw [h3] at h1
    linarith
  refine Prod.ext ?_ ?_
  · show (rise p / 2) • (2 : ℝ) • (rise p)⁻¹ • p.1 = p.1
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ two_ne_zero, mul_inv_cancel₀ hp.ne', one_smul]
  · show rise p / 2 * (1 - ‖(rise p)⁻¹ • p.1‖ ^ 2) = p.2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, mul_pow, h2]
    field_simp
    ring

/-- The projection of the point of the paraboloid over a point of the disc is this point. -/
theorem flatten_unflatten (d : ℂ) : flatten (unflatten d) = d := by
  have h1 : ‖(unflatten d).1‖ ^ 2 + (unflatten d).2 ^ 2 = (1 + ‖d‖ ^ 2) ^ 2 := by
    show ‖(2 : ℝ) • d‖ ^ 2 + (1 - ‖d‖ ^ 2) ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    ring
  have h2 : rise (unflatten d) = 2 := by
    rw [rise, h1, Real.sqrt_sq (by positivity)]
    show 1 + ‖d‖ ^ 2 + (1 - ‖d‖ ^ 2) = 2
    ring
  rw [flatten, h2]
  show (2 : ℝ)⁻¹ • (2 : ℝ) • d = d
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The denominator is smooth away from the origin. -/
theorem contDiffAt_rise {p : ℂ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ rise p := by
  have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2) p :=
    (contDiff_fst.norm_sq ℝ |>.add (contDiff_snd.pow 2)).contDiffAt
  exact (h.sqrt (normSq_pos hp).ne').add contDiffAt_snd

/-- The projection is smooth on the half-space, away from the origin. -/
theorem contDiffAt_flatten {p : ℂ × ℝ} (hp : p ≠ 0) (h : 0 ≤ p.2) : ContDiffAt ℝ ∞ flatten p :=
  ((contDiffAt_rise hp).inv (rise_pos hp h).ne').smul contDiffAt_fst

/-- A vector in the kernel of the differential of the projection is a multiple of the point. -/
theorem exists_eq_smul_of_fderiv_flatten {p : ℂ × ℝ} (hp : p ≠ 0) (h : 0 ≤ p.2) {v : ℂ × ℝ}
    (hv : fderiv ℝ flatten p v = 0) : ∃ c : ℝ, v = c • p := by
  have hr := rise_pos hp h
  have h1 : HasFDerivAt rise (fderiv ℝ rise p) p :=
    ((contDiffAt_rise hp).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt flatten (fderiv ℝ flatten p) p :=
    ((contDiffAt_flatten hp h).differentiableAt (by simp)).hasFDerivAt
  have h3 : Differentiable ℝ unflatten :=
    (differentiable_id.const_smul (2 : ℝ)).prodMk
      ((differentiable_const (1 : ℝ)).sub (differentiable_id.norm_sq ℝ))
  have h4 := (h1.mul_const (2 : ℝ)⁻¹).smul ((h3 _).hasFDerivAt.comp p h2)
  have h5 : (fun q => (rise q * (2 : ℝ)⁻¹) • (unflatten ∘ flatten) q) =ᶠ[𝓝 p] id := by
    filter_upwards [(contDiffAt_rise hp).continuousAt.eventually (lt_mem_nhds hr)] with q hq
    exact smul_unflatten hq
  have h6 := congrArg (fun L => L v) (h4.unique ((hasFDerivAt_id p).congr_of_eventuallyEq h5))
  refine ⟨fderiv ℝ rise p v * (2 : ℝ)⁻¹ * (rise p / 2)⁻¹, ?_⟩
  have h7 : unflatten (flatten p) = (rise p / 2)⁻¹ • p :=
    (eq_inv_smul_iff₀ (by positivity)).2 (smul_unflatten hr)
  rw [mul_smul, ← h7]
  simpa [hv, smul_smul, mul_comm] using h6.symm

end ComplementaryLemmas.HopfExterior
