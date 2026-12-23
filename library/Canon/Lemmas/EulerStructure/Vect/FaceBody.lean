/-
The triangle as a star-shaped image of the disc.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# A parametrisation of the triangle by the disc

The barycentric coordinates `1/3 - (x + y)`, `1/3 + x`, `1/3 + y` of a triangle are all
non-negative exactly on a star-shaped neighbourhood of `0`, whose gauge rescales the unit disc.

## Main definitions and results

* `EulerVect.triangleGauge`, `EulerVect.triangleMap`: the gauge and the rescaling.
* `EulerVect.bijOn_triangleMap`: the disc is mapped bijectively to the triangle.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace EulerVect

/-- The gauge of the triangle with centre `0`. -/
def triangleGauge (w : ℂ) : ℝ :=
  max (max (-3 * w.re) (-3 * w.im)) (3 * (w.re + w.im))

/-- The gauge dominates the norm. -/
theorem norm_le_triangleGauge (w : ℂ) : ‖w‖ ≤ 2 * triangleGauge w := by
  have h1 : -3 * w.re ≤ triangleGauge w := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : -3 * w.im ≤ triangleGauge w := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : 3 * (w.re + w.im) ≤ triangleGauge w := le_max_right _ _
  refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
  rcases le_total 0 w.re with hr | hr <;> rcases le_total 0 w.im with hi | hi <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hr, hi] <;> linarith

/-- The gauge is positively homogeneous. -/
theorem triangleGauge_smul {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    triangleGauge (t • w) = t * triangleGauge w := by
  simp only [triangleGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
  ring_nf

/-- The gauge is positive off the centre. -/
theorem triangleGauge_pos {w : ℂ} (hw : w ≠ 0) : 0 < triangleGauge w := by
  have := norm_le_triangleGauge w
  have := norm_pos_iff.2 hw
  linarith

/-- The rescaling of the disc to the triangle. -/
def triangleMap (w : ℂ) : ℂ :=
  (‖w‖ / triangleGauge w) • w

/-- The rescaling fixes the centre. -/
theorem triangleMap_zero : triangleMap 0 = 0 := by simp [triangleMap]

/-- The rescaling carries the norm to the gauge. -/
theorem triangleGauge_triangleMap (w : ℂ) : triangleGauge (triangleMap w) = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [triangleMap, triangleGauge]
  · rw [triangleMap, triangleGauge_smul (div_nonneg (norm_nonneg _) (triangleGauge_pos hw).le),
      div_mul_cancel₀ _ (triangleGauge_pos hw).ne']

/-- The rescaling is continuous. -/
theorem continuous_triangleMap : Continuous triangleMap := by
  have hg : Continuous triangleGauge := by unfold triangleGauge; fun_prop
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, triangleMap_zero]
    refine squeeze_zero_norm (fun x => ?_) (a := fun x : ℂ => 2 * ‖x‖) ?_
    · have h := norm_le_triangleGauge (triangleMap x)
      rwa [triangleGauge_triangleMap] at h
    · exact (continuous_const.mul continuous_norm).tendsto' (0 : ℂ) 0 (by simp)
  · exact (continuous_norm.continuousAt.div hg.continuousAt (triangleGauge_pos hw).ne').smul
      continuousAt_id

/-- The rescaling is a bijection of the disc with the triangle. -/
theorem bijOn_triangleMap :
    BijOn triangleMap (closedBall 0 1) {w | triangleGauge w ≤ 1} := by
  refine ⟨fun w hw => ?_, fun w _ w' _ h => ?_, fun u hu => ?_⟩
  · show triangleGauge (triangleMap w) ≤ 1
    rw [triangleGauge_triangleMap]
    exact mem_closedBall_zero_iff.1 hw
  · have hn : ‖w‖ = ‖w'‖ := by
      rw [← triangleGauge_triangleMap w, h, triangleGauge_triangleMap]
    rcases eq_or_ne w 0 with rfl | hw
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    have hw' : w' ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hw)
    have hc := div_pos (norm_pos_iff.2 hw) (triangleGauge_pos hw)
    have hc' := div_pos (norm_pos_iff.2 hw') (triangleGauge_pos hw')
    have h1 := congrArg norm h
    rw [triangleMap, triangleMap, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hc, abs_of_pos hc', ← hn] at h1
    have h2 : ‖w‖ / triangleGauge w = ‖w'‖ / triangleGauge w' := by
      rw [← hn]; exact mul_right_cancel₀ (norm_ne_zero_iff.2 hw) h1
    rw [triangleMap, triangleMap, ← h2] at h
    exact smul_right_injective ℂ hc.ne' h
  · rcases eq_or_ne u 0 with rfl | hu0
    · exact ⟨0, mem_closedBall_self zero_le_one, triangleMap_zero⟩
    · have hg := triangleGauge_pos hu0
      have hn := norm_pos_iff.2 hu0
      refine ⟨(triangleGauge u / ‖u‖) • u, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hn),
          div_mul_cancel₀ _ hn.ne']
        exact hu
      · rw [triangleMap, triangleGauge_smul (div_nonneg hg.le hn.le), norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hg hn), div_mul_cancel₀ _ hn.ne', smul_smul,
          show triangleGauge u / (triangleGauge u / ‖u‖ * triangleGauge u) *
            (triangleGauge u / ‖u‖) = 1 by field_simp, one_smul]

end EulerVect
