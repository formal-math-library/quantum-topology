/-
Radial maps of the plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.RingTheory.Complex

/-!
# Radial maps of the plane

A radial map of the plane moves the point at distance `r` in the direction `u` to the distance
`φ u r` in the same direction.  When every `φ u` increases with positive derivative it is an
orientation-preserving embedding of the punctured plane.

## Main results

* `Clasper.radialMap_injOn`, `Clasper.contDiffAt_radialMap`, `Clasper.det_fderiv_radialMap_pos`:
  radial maps are embeddings of the punctured plane.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The radial map of the plane with the radii `φ`: the point at the distance `r` from the origin
in the direction `u` goes to the distance `φ u r` in the same direction. -/
def radialMap (φ : ℂ → ℝ → ℝ) (z : ℂ) : ℂ := (φ (‖z‖⁻¹ • z) ‖z‖ / ‖z‖) • z

/-- The direction of a point other than the origin is a unit vector. -/
theorem norm_inv_smul_self {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm hz

/-- The image of a point other than the origin. -/
theorem radialMap_eq (φ : ℂ → ℝ → ℝ) (z : ℂ) :
    radialMap φ z = φ (‖z‖⁻¹ • z) ‖z‖ • (‖z‖⁻¹ • z) := by
  rw [radialMap, div_eq_mul_inv, smul_smul]

variable {φ : ℂ → ℝ → ℝ}

/-- The distance from the origin of the image of a point. -/
theorem norm_radialMap (hpos : ∀ u r, ‖u‖ = 1 → 0 < r → 0 < φ u r) {z : ℂ} (hz : z ≠ 0) :
    ‖radialMap φ z‖ = φ (‖z‖⁻¹ • z) ‖z‖ := by
  rw [radialMap_eq, norm_smul, norm_inv_smul_self hz, mul_one,
    Real.norm_of_nonneg (hpos _ _ (norm_inv_smul_self hz) (norm_pos_iff.2 hz)).le]

/-- A radial map is injective on the punctured plane. -/
theorem radialMap_injOn (hpos : ∀ u r, ‖u‖ = 1 → 0 < r → 0 < φ u r)
    (hmono : ∀ u, ‖u‖ = 1 → StrictMonoOn (φ u) (Ioi 0)) :
    InjOn (radialMap φ) {0}ᶜ := by
  intro z hz w hw h
  replace hz : z ≠ 0 := hz
  replace hw : w ≠ 0 := hw
  have hn := congrArg norm h
  rw [norm_radialMap hpos hz, norm_radialMap hpos hw] at hn
  have hu : ‖z‖⁻¹ • z = ‖w‖⁻¹ • w := by
    rw [radialMap_eq, radialMap_eq, ← hn] at h
    exact smul_right_injective ℂ
      (hpos _ _ (norm_inv_smul_self hz) (norm_pos_iff.2 hz)).ne' h
  rw [← hu] at hn
  have hr : ‖z‖ = ‖w‖ := (hmono _ (norm_inv_smul_self hz)).injOn (norm_pos_iff.2 hz)
    (norm_pos_iff.2 hw) hn
  rw [← hr] at hu
  exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hz)) hu

/-- A radial map is smooth away from the origin. -/
theorem contDiffAt_radialMap
    (hsm : ∀ u r, ‖u‖ = 1 → 0 < r → ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => φ q.1 q.2) (u, r))
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (radialMap φ) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
  have hu : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) z :=
    (hn.inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  have hφ := hsm (‖z‖⁻¹ • z) ‖z‖ (norm_inv_smul_self hz) (norm_pos_iff.2 hz)
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => φ (‖w‖⁻¹ • w) ‖w‖) z := by
    have h' := hφ.comp z (hu.prodMk hn)
    exact h'
  exact (h.div hn (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- The determinant of the linear map `h ↦ g • h + s h • z` of the plane. -/
theorem det_smul_id_add_smulRight (g : ℝ) (s : ℂ →L[ℝ] ℝ) (z : ℂ) :
    (g • ContinuousLinearMap.id ℝ ℂ + s.smulRight z).det = g * (g + s z) := by
  have hsz : s z = z.re * s 1 + z.im * s Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, ← Complex.real_smul, ← mul_one (z.re : ℂ), ← Complex.real_smul, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, hsz]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  ring

/-- A radial map has positive Jacobian away from the origin. -/
theorem det_fderiv_radialMap_pos (hpos : ∀ u r, ‖u‖ = 1 → 0 < r → 0 < φ u r)
    (hsm : ∀ u r, ‖u‖ = 1 → 0 < r → ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => φ q.1 q.2) (u, r))
    (hder : ∀ u r, ‖u‖ = 1 → 0 < r → ∃ d, 0 < d ∧ HasDerivAt (φ u) d r)
    {z : ℂ} (hz : z ≠ 0) : 0 < (fderiv ℝ (radialMap φ) z).det := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hu := norm_inv_smul_self hz
  set F : ℂ → ℝ := fun w => φ (‖w‖⁻¹ • w) ‖w‖ / ‖w‖ with hFdef
  have hF : ContDiffAt ℝ ∞ F z := by
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hu' : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) z :=
      (hn.inv hr.ne').smul contDiffAt_id
    have h' := (hsm (‖z‖⁻¹ • z) ‖z‖ hu hr).comp z (hu'.prodMk hn)
    exact h'.div hn hr.ne'
  have hFd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hM : HasFDerivAt (radialMap φ)
      (F z • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ F z).smulRight z) z :=
    hFd.smul (hasFDerivAt_id z)
  rw [hM.fderiv, det_smul_id_add_smulRight]
  obtain ⟨d, hd, hφd⟩ := hder _ _ hu hr
  -- the derivative along the ray
  have hline : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have h1 : HasDerivAt (fun t : ℝ => F (t • z)) (fderiv ℝ F z z) 1 := by
    have h' : HasFDerivAt F (fderiv ℝ F z) ((fun t : ℝ => t • z) 1) := by simpa using hFd
    exact h'.comp_hasDerivAt 1 hline
  have h2 : HasDerivAt (fun t : ℝ => F (t • z)) (d - F z) 1 := by
    have hin : HasDerivAt (fun t : ℝ => t * ‖z‖) ‖z‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖z‖
    have hnum : HasDerivAt (fun t : ℝ => φ (‖z‖⁻¹ • z) (t * ‖z‖)) (d * ‖z‖) 1 := by
      have h' : HasDerivAt (φ (‖z‖⁻¹ • z)) d ((fun t : ℝ => t * ‖z‖) 1) := by simpa using hφd
      exact h'.comp 1 hin
    refine ((hnum.div hin (by simpa using hr.ne')).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [hFdef, one_mul]
      field_simp
    · filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
      show φ (‖t • z‖⁻¹ • t • z) ‖t • z‖ / ‖t • z‖ = _
      rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ ht.ne', one_mul]
      rfl
  rw [h1.unique h2]
  have hFz : 0 < F z := div_pos (hpos _ _ hu hr) hr
  exact mul_pos hFz (by linarith)

end Clasper
