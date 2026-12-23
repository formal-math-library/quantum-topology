/-
The plane geometry of a disc with one coupon and a spiral collar.
-/
import Canon.DefectTQFT.FRS.Witnesses.DiscGeometry
import Canon.Lemmas.DefectTQFT.FRS.StarShaped
import Canon.Surface.IdealTriangulation.Witnesses.Disc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A collar of the disc whose lines spiral

The depth `4/3 (1 - r²)` of the disc is at most `1` where `r ≥ 1/2`, and the lines of the collar
are the curves `θ - 2 (1 - r) = const`.  The square of a coupon is the set of the points with
`1/4 ≤ r ≤ 3/4` and `|θ - 11/8| ≤ r`; inside the circle `r = 1/2` its complement is star-shaped.

## Main results

* `DefectTQFT.FRS.SpiralDisc.faceHomeomorph`: the face inside is an open disc.
-/

open Set Manifold Real
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS.SpiralDisc

open DiscWitness

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The rotation by the angle `α`. -/
def rot (α : ℝ) (v : Plane) : Plane :=
  !₂[cos α * v 0 - sin α * v 1, sin α * v 0 + cos α * v 1]

theorem norm_sq_eq (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem norm_rot (α : ℝ) (v : Plane) : ‖rot α v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq α

theorem rot_rot (α β : ℝ) (v : Plane) : rot α (rot β v) = rot (α + β) v := by
  ext i
  fin_cases i <;> simp [rot, cos_add, sin_add] <;> ring

theorem rot_zero (v : Plane) : rot 0 v = v := by
  ext i
  fin_cases i <;> simp [rot]

theorem rot_smul (α t : ℝ) (v : Plane) : rot α (t • v) = t • rot α v := by
  ext i
  fin_cases i <;> simp [rot] <;> ring

/-- The point with polar coordinates `(r, θ)`. -/
def polar (r θ : ℝ) : Plane := !₂[r * cos θ, r * sin θ]

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_sq_eq]
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ

theorem rot_polar (α r θ : ℝ) : rot α (polar r θ) = polar r (θ + α) := by
  ext i
  fin_cases i <;> simp [rot, polar, cos_add, sin_add] <;> ring

theorem smul_polar (t r θ : ℝ) : t • polar r θ = polar (t * r) θ := by
  ext i
  fin_cases i <;> simp [polar] <;> ring

theorem polar_one_zero : polar 1 0 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [polar]

theorem polar_add_int_mul (r θ : ℝ) (n : ℤ) : polar r (θ + n * (2 * π)) = polar r θ := by
  simp [polar, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Every vector has polar coordinates with the angle in a given interval of length `2π`. -/
theorem exists_polar (v : Plane) (a : ℝ) :
    ∃ θ ∈ Ico a (a + 2 * π), v = polar ‖v‖ θ := by
  set z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, Complex.sq_norm,
      Complex.normSq_mk]
    ring
  have h : v = polar ‖v‖ z.arg := by
    rw [← hz]
    ext i
    fin_cases i
    · simp [polar, Complex.norm_mul_cos_arg, z]
    · simp [polar, Complex.norm_mul_sin_arg, z]
  refine ⟨toIcoMod two_pi_pos a z.arg, toIcoMod_mem_Ico two_pi_pos a _, ?_⟩
  have : toIcoMod two_pi_pos a z.arg =
      z.arg + ((-toIcoDiv two_pi_pos a z.arg : ℤ) : ℝ) * (2 * π) := by
    rw [← self_sub_toIcoDiv_zsmul two_pi_pos a z.arg, zsmul_eq_mul]
    push_cast
    ring
  rw [this, polar_add_int_mul]
  exact h

/-- Polar coordinates are unique in an open interval of length `2π`. -/
theorem polar_inj {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : |θ - θ'| < 2 * π)
    (he : polar r θ = polar r' θ') : r = r' ∧ θ = θ' := by
  have hn := congrArg norm he
  rw [norm_polar hr.le, norm_polar hr'.le] at hn
  subst hn
  refine ⟨rfl, ?_⟩
  have h0 := congrArg (fun v : Plane => v 0) he
  have h1 := congrArg (fun v : Plane => v 1) he
  simp [polar, hr.ne'] at h0 h1
  have hc : cos (θ - θ') = 1 := by
    rw [cos_sub, h0, h1]
    nlinarith [sin_sq_add_cos_sq θ']
  rw [abs_lt] at h
  linarith [(cos_eq_one_iff_of_lt_of_lt h.1 h.2).1 hc]

/-- The velocity in polar coordinates. -/
theorem hasDerivAt_polar {f g : ℝ → ℝ} {f' g' s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => polar (f s) (g s))
      (f' • polar 1 (g s) + (f s * g') • polar 1 (g s + π / 2)) s := by
  refine hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i => ?_)
  rw [hasFDerivWithinAt_univ]
  have key : HasDerivAt (fun s => polar (f s) (g s) i)
      ((f' • polar 1 (g s) + (f s * g') • polar 1 (g s + π / 2)) i) s := by
    fin_cases i
    · simpa [polar, cos_add_pi_div_two, mul_assoc, mul_comm, mul_left_comm] using
        hf.fun_mul hg.cos
    · simpa [polar, sin_add_pi_div_two, mul_assoc, mul_comm, mul_left_comm] using
        hf.fun_mul hg.sin
  exact key.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))

/-- A smooth positive function which is the square of the norm where that is at least `1/5`. -/
def sqSoft (v : Plane) : ℝ := ‖v‖ ^ 2 + (1 - smoothTransition (10 * ‖v‖ ^ 2 - 1)) / 10

theorem sqSoft_eq {v : Plane} (h : 1 / 5 ≤ ‖v‖ ^ 2) : sqSoft v = ‖v‖ ^ 2 := by
  rw [sqSoft, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem sq_le_sqSoft (v : Plane) : ‖v‖ ^ 2 ≤ sqSoft v := by
  have := smoothTransition.le_one (10 * ‖v‖ ^ 2 - 1)
  unfold sqSoft
  linarith

theorem sqSoft_pos (v : Plane) : 0 < sqSoft v := by
  by_cases h : 1 / 10 < ‖v‖ ^ 2
  · linarith [sq_le_sqSoft v]
  · rw [sqSoft, smoothTransition.zero_of_nonpos (by linarith)]
    positivity

theorem contDiff_sqSoft : ContDiff ℝ ∞ sqSoft := by
  have h : ContDiff ℝ ∞ fun v : Plane => ‖v‖ ^ 2 := contDiff_id.norm_sq ℝ
  exact h.add ((contDiff_const.sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul h).sub contDiff_const))).div_const _)

theorem sqrt_sqSoft {v : Plane} (h : 1 / 5 ≤ ‖v‖ ^ 2) : sqrt (sqSoft v) = ‖v‖ := by
  rw [sqSoft_eq h, sqrt_sq (norm_nonneg v)]

/-- The projection along the spirals onto the circle. -/
def spiralProj (v : Plane) : Plane :=
  (sqrt (sqSoft v))⁻¹ • rot (2 * (sqrt (sqSoft v) - 1)) v

theorem norm_spiralProj_le (v : Plane) : ‖spiralProj v‖ ≤ 1 := by
  have h := sqrt_pos.2 (sqSoft_pos v)
  rw [spiralProj, norm_smul, norm_rot, norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_le_one₀ h]
  calc ‖v‖ = sqrt (‖v‖ ^ 2) := (sqrt_sq (norm_nonneg v)).symm
    _ ≤ _ := sqrt_le_sqrt (sq_le_sqSoft v)

theorem contDiff_spiralProj : ContDiff ℝ ∞ spiralProj := by
  have h : ContDiff ℝ ∞ fun v => sqrt (sqSoft v) :=
    contDiff_sqSoft.sqrt fun v => (sqSoft_pos v).ne'
  have ha : ContDiff ℝ ∞ fun v : Plane => 2 * (sqrt (sqSoft v) - 1) :=
    contDiff_const.mul (h.sub contDiff_const)
  have h0 : ∀ i : Fin 2, ContDiff ℝ ∞ fun v : Plane => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (h.inv fun v => (sqrt_pos.2 (sqSoft_pos v)).ne').smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · simpa [rot] using (ha.cos.mul (h0 0)).sub (ha.sin.mul (h0 1))
  · simpa [rot] using (ha.sin.mul (h0 0)).add (ha.cos.mul (h0 1))

/-- The point of the disc over the boundary point `w` at depth `δ`. -/
def unspiral (p : Plane × ℝ) : Plane :=
  sqrt (1 - 3 / 4 * p.2) • rot (2 * (1 - sqrt (1 - 3 / 4 * p.2))) p.1

theorem unspiral_spiralProj {v : Plane} (h : 1 / 5 ≤ ‖v‖ ^ 2) :
    unspiral (spiralProj v, 4 / 3 * (1 - ‖v‖ ^ 2)) = v := by
  have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  have hs : sqrt (1 - 3 / 4 * (4 / 3 * (1 - ‖v‖ ^ 2))) = ‖v‖ := by
    rw [show 1 - 3 / 4 * (4 / 3 * (1 - ‖v‖ ^ 2)) = ‖v‖ ^ 2 by ring, sqrt_sq hv.le]
  simp only [unspiral, hs, spiralProj, sqrt_sqSoft h, rot_smul, rot_rot, smul_smul]
  rw [mul_inv_cancel₀ hv.ne', one_smul, show 2 * (1 - ‖v‖) + 2 * (‖v‖ - 1) = 0 by ring, rot_zero]

theorem norm_spiralProj {v : Plane} (h : 1 / 5 ≤ ‖v‖ ^ 2) : ‖spiralProj v‖ = 1 := by
  have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  rw [spiralProj, norm_smul, norm_rot, sqrt_sqSoft h, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']

/-- The angle of the middle of the square, `11/8`. -/
def mid : ℝ := 11 / 8

theorem mid_eq : mid = 11 / 8 := rfl

/-- The angular distance of a vector from the middle of the square. -/
def angleFromMid (v : Plane) : ℝ := arccos ((cos mid * v 0 + sin mid * v 1) / ‖v‖)

theorem angleFromMid_polar {r θ : ℝ} (hr : 0 < r) (h : |θ - mid| ≤ π) :
    angleFromMid (polar r θ) = |θ - mid| := by
  rw [angleFromMid, norm_polar hr.le]
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (cos mid * (r * cos θ) + sin mid * (r * sin θ)) / r = cos |θ - mid| by
    rw [cos_abs, cos_sub]; field_simp, arccos_cos (abs_nonneg _) h]

/-- The radius of the face in a direction. -/
def faceRadius (v : Plane) : ℝ := min (1 / 2) (max (1 / 4) (angleFromMid v))

theorem faceRadius_smul (v : Plane) (t : ℝ) (ht : 0 < t) :
    faceRadius (t • v) = faceRadius v := by
  rw [faceRadius, faceRadius, angleFromMid, angleFromMid, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 3
  rw [show cos mid * (t * v 0) + sin mid * (t * v 1) = t * (cos mid * v 0 + sin mid * v 1) by ring,
    mul_div_mul_left _ _ ht.ne']

theorem continuousOn_faceRadius : ContinuousOn faceRadius {0}ᶜ := by
  have h : ContinuousOn angleFromMid {0}ᶜ := by
    refine continuous_arccos.comp_continuousOn (ContinuousOn.div ?_ continuous_norm.continuousOn
      fun v hv => norm_ne_zero_iff.2 hv)
    fun_prop
  exact (continuous_const.min (continuous_const.max continuous_id)).comp_continuousOn h

/-- The face inside the circle `r = 1/2` and outside the square is an open disc. -/
def faceHomeomorph : {v : Plane | ‖v‖ < faceRadius v} ≃ₜ ℝ × ℝ :=
  (StarShaped.homeomorph (a := 1 / 4) (b := 1 / 2) (by norm_num)
      (fun _ => le_min (by norm_num) (le_max_left _ _)) (fun _ => min_le_left _ _)
      continuousOn_faceRadius faceRadius_smul).trans
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).toHomeomorph.trans
      (Homeomorph.piFinTwo fun _ => ℝ))

end DefectTQFT.FRS.SpiralDisc

end
