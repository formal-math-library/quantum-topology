/-
Lemmas only: the thickened disc is three-space.
-/
import Canon.Lemmas.BareCurves.PhaseBrane

/-!
# The thickened disc as three-space

The map `discPoint` is a diffeomorphism of the thickened disc of radius `1 / 2` onto three-space.

## Main definitions and results

* `BareCurves.discInverse`: the inverse map.
* `BareCurves.discPoint_discInverse`, `BareCurves.discInverse_discPoint`: it is the inverse map.
* `BareCurves.contDiffAt_discPoint`, `BareCurves.contDiff_discInverse`: both maps are smooth.
-/

open Homfly (shadow)
open KnotContact
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private theorem norm_shadow_sq (p : R3) : ‖shadow p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [shadow]
  ring

/-- Three-space as the thickened disc. -/
def discInverse (x : Space) : R3 :=
  !₂[x 0 / (2 * √(1 + x 0 ^ 2 + x 1 ^ 2)), x 1 / (2 * √(1 + x 0 ^ 2 + x 1 ^ 2)), x 2]

private theorem root_pos (x : Space) : 0 < √(1 + x 0 ^ 2 + x 1 ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The distance of the points of the disc from its centre. -/
private theorem quarter_sub (x : Space) :
    1 / 4 - ‖shadow (discInverse x)‖ ^ 2 = (2 * √(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ ^ 2 := by
  have h1 := root_pos x
  have h2 : √(1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 = 1 + x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [norm_shadow_sq]
  simp only [discInverse, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [h2]
  ring

/-- The points lie in the disc. -/
theorem norm_shadow_discInverse_lt (x : Space) : ‖shadow (discInverse x)‖ < 1 / 2 := by
  have h1 := root_pos x
  have h2 := quarter_sub x
  have h3 : 0 < (2 * √(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ ^ 2 := by positivity
  nlinarith [norm_nonneg (shadow (discInverse x))]

/-- Every point of three-space is a point of the disc. -/
theorem discPoint_discInverse (x : Space) : discPoint (discInverse x) = x := by
  have h1 := root_pos x
  have h2 : √(1 / 4 - ‖shadow (discInverse x)‖ ^ 2) = (2 * √(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ := by
    rw [quarter_sub, Real.sqrt_sq (by positivity)]
  rw [discPoint, h2]
  ext i
  fin_cases i <;> simp [discInverse] <;> field_simp

/-- A point of the disc is determined by its point of three-space. -/
theorem discInverse_discPoint {p : R3} (h : ‖shadow p‖ < 1 / 2) :
    discInverse (discPoint p) = p := by
  have h1 : 0 < 1 / 4 - ‖shadow p‖ ^ 2 := by nlinarith [norm_nonneg (shadow p)]
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 / 4 - ‖shadow p‖ ^ 2) := ⟨_, rfl⟩
  have h2 : 0 < s := hs ▸ Real.sqrt_pos.2 h1
  have h3 : s ^ 2 = 1 / 4 - (p 0 ^ 2 + p 1 ^ 2) := by rw [hs, Real.sq_sqrt h1.le, norm_shadow_sq]
  have h4 : discPoint p = !₂[p 0 / s, p 1 / s, p 2] := by rw [hs]; rfl
  have h5 : √(1 + (p 0 / s) ^ 2 + (p 1 / s) ^ 2) = (2 * s)⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (mul_nonneg zero_le_two h2.le))]
    congr 1
    field_simp
    rw [h3]
    ring
  rw [h4, discInverse]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h5]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The coordinates of the disc are smooth. -/
theorem contDiffAt_discPoint {p : R3} (h : ‖shadow p‖ < 1 / 2) : ContDiffAt ℝ ∞ discPoint p := by
  have h1 : 0 < 1 / 4 - ‖shadow p‖ ^ 2 := by nlinarith [norm_nonneg (shadow p)]
  have h2 : ContDiffAt ℝ ∞ (fun p : R3 => √(1 / 4 - ‖shadow p‖ ^ 2)) p := by
    simp only [norm_shadow_sq] at h1 ⊢
    exact ContDiffAt.sqrt (by fun_prop) h1.ne'
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.contDiffAt.comp p
    (contDiffAt_pi.2 fun k => ?_)
  have h3 (k : Fin 3) : ContDiffAt ℝ ∞ (fun p : R3 => p k) p := by fun_prop
  fin_cases k
  exacts [(h3 0).div h2 (Real.sqrt_pos.2 h1).ne', (h3 1).div h2 (Real.sqrt_pos.2 h1).ne', h3 2]

/-- The inverse map is smooth. -/
theorem contDiff_discInverse : ContDiff ℝ ∞ discInverse := by
  have h2 : ContDiff ℝ ∞ fun x : Space => 2 * √(1 + x 0 ^ 2 + x 1 ^ 2) :=
    contDiff_const.mul (ContDiff.sqrt (by fun_prop) fun x => by positivity)
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun k => ?_)
  have h3 (k : Fin 3) : ContDiff ℝ ∞ fun x : Space => x k := by fun_prop
  have h4 (x : Space) : 2 * √(1 + x 0 ^ 2 + x 1 ^ 2) ≠ 0 :=
    (mul_pos two_pos (root_pos x)).ne'
  fin_cases k
  exacts [(h3 0).div h2 h4, (h3 1).div h2 h4, h3 2]

end BareCurves
