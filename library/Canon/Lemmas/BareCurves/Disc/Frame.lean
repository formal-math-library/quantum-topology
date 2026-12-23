/-
The data of the conormal of a plane circle.
-/
import Canon.Lemmas.BareCurves.PlaneCircle

/-!
# The frame of a plane circle

The downward normal and the outward normal are a frame of the unit circle in the plane, and the
covectors of the shifted conormal are not small.

## Main result

* `BareCurves.isConormalFrame_planeCircle`
-/

open KnotContact
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

theorem planeCircle_apply (t : ℝ) : planeCircle 0 t = !₂[Real.cos t, Real.sin t, 0] := by
  simp [planeCircle, ovalKnot_apply, ovalCurve]

theorem deriv_planeCircle (t : ℝ) : deriv (planeCircle 0) t = !₂[-Real.sin t, Real.cos t, 0] := by
  simpa [planeCircle, ovalKnot_apply] using (hasDerivAt_ovalCurve 1 0 t).deriv

/-- The outward normal at a point of the circle is the point. -/
theorem circleRadius_eq : circleRadius = planeCircle 0 :=
  funext fun t => (planeCircle_apply t).symm

/-- **The data of the circle**: the frame, the parameter, the lengths, and the height. -/
theorem isConormalFrame_planeCircle {β : ℝ} (hβ : 0 < β) :
    IsConormalFrame planeCircle (fun _ => β) 1 circleNormal circleRadius ∧
      IsParameter planeCircle (fun _ => β) id planeCircle β ∧ (∀ t, ‖planeCircle 0 t‖ = 1) ∧
      (∀ q ∈ knotConormal planeCircle fun _ => β, q.1 2 = 0 ∧ β ≤ ‖q.2‖) ∧
      ∀ t c c' : ℝ, let η : Space := !₂[0, 0, 1]
        ⟪η, deriv (planeCircle 0) t + c • deriv circleNormal t + c' • deriv circleRadius t⟫ = 0 ∧
          ⟪η, circleNormal t⟫ = -1 ∧ ⟪η, circleRadius t⟫ = 0 := by
  have h1 (t : ℝ) : ‖planeCircle 0 t‖ = 1 := by
    rw [planeCircle_apply]
    exact norm_vec_eq_one (by linarith [Real.cos_sq_add_sin_sq t])
  have h2 (t : ℝ) : ‖deriv (planeCircle 0) t‖ = 1 := by
    rw [deriv_planeCircle]
    exact norm_vec_eq_one (by linarith [Real.cos_sq_add_sin_sq t])
  have h3 (t : ℝ) : deriv circleNormal t = 0 := deriv_const t _
  rw [circleRadius_eq]
  refine ⟨⟨⟨⟨contDiff_const, planeCircle.contDiff 0⟩, ⟨fun _ => rfl, planeCircle.periodic 0⟩,
    fun t => orthonormal_vecCons_iff.2 ⟨norm_vec_eq_one (by norm_num), fun i => ?_,
      orthonormal_vecCons_iff.2 ⟨h1 t, finZeroElim, ?_⟩⟩, fun t => ?_⟩,
    ⟨contDiff_const, contDiff_const⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨hβ, one_pos⟩,
      fun t => ?_⟩, ⟨hβ, contDiff_id, fun t => by simp, fun _ => rfl, fun t => by simp,
        fun _ => rfl⟩, h1, ?_, fun t c c' => ?_⟩
  · fin_cases i
    simp [circleNormal, planeCircle_apply, inner_vec]
  · exact ⟨finZeroElim, fun i => i.elim0⟩
  · rw [deriv_planeCircle, planeCircle_apply, circleNormal, inner_vec, inner_vec]
    exact ⟨by ring, by ring⟩
  · rw [Module.Basis.det_apply, Matrix.det_fin_three, deriv_planeCircle, planeCircle_apply]
    simp [Module.Basis.toMatrix_apply, circleNormal]
    linarith [Real.cos_sq_add_sin_sq t]
  · rintro q ⟨t, ht, hq⟩
    refine ⟨by simp [← ht, planeCircle_apply], ?_⟩
    exact hq.symm.trans_le ((real_inner_le_norm _ _).trans_eq (by rw [h2, mul_one]))
  · rw [h3, deriv_planeCircle, planeCircle_apply]
    simp [circleNormal, inner_add_right, inner_smul_right, inner_vec]

end BareCurves
