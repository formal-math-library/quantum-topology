/-
Faces and upper sides at a crossing of marked links.
-/
import Canon.Bridge.Proofs.Skein.Marked.SameFace
import Canon.Bridge.Proofs.Skein.Marked.VerticalNormal

/-!
# Faces and upper sides

A vector is on the upper side at a point of a ball exactly when its face is that of the vertical
of the ball, and the vertical has one face throughout the ball.  Hence strands with the same face
are both on the upper side or both on the lower one.

## Main results

* `Skein.MarkedBridge.isUpAt_iff`: upper sides by faces.
* `Skein.MarkedBridge.isUpAt_iff_of_faceVol_mul_pos`: strands with the same face.
-/

noncomputable section

open Set Function Module Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F)
  {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- The face of the vertical of a ball is not zero. -/
theorem faceVol_axis_ne_zero (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (q : EuclideanSpace ℝ (Fin 3)) :
    faceVol o φ q (mfderiv (𝓡 3) thickeningModel φ q (axisVec 2)) ≠ 0 := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ q
  show vol o (φ q).1 (D (axisVec 0)) (D (axisVec 1)) (D (axisVec 2)) ≠ 0
  refine mul_ne_zero (chartSign_ne_zero o _) (det3_ne_zero_of_linearIndependent ?_)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← map_smul, ← map_add] at hg
  have h0 := hφd q (hg.trans (map_zero D).symm)
  intro i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h0
  fin_cases i <;> simpa [axisVec] using this

/-- A vector is on the upper side exactly when its face is that of the vertical. -/
theorem isUpAt_iff (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (q : EuclideanSpace ℝ (Fin 3)) (u : Vec3) :
    IsUpAt φ q u ↔
      0 < faceVol o φ q (mfderiv (𝓡 3) thickeningModel φ q (axisVec 2)) * faceVol o φ q u := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ q
  have key : ∀ v, faceVol o φ q (D v) = v 2 * faceVol o φ q (D (axisVec 2)) := fun v => by
    have hv : v = v 0 • axisVec 0 + v 1 • axisVec 1 + v 2 • axisVec 2 := by
      ext i
      fin_cases i <;> simp [axisVec]
    conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
    show vol o (φ q).1 (D (axisVec 0)) (D (axisVec 1)) _ = _
    rw [vol_add_combination, vol_smul_right]
    rfl
  have hK : 0 < faceVol o φ q (D (axisVec 2)) * faceVol o φ q (D (axisVec 2)) :=
    mul_self_pos.2 (faceVol_axis_ne_zero o hφd q)
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, rfl, hv⟩
    show 0 < faceVol o φ q (D (axisVec 2)) * faceVol o φ q (D v)
    rw [key v, mul_left_comm]
    exact mul_pos hv hK
  · have hs : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Vec3)) (by simp)).1 (hφd q)
    obtain ⟨v, rfl⟩ := hs u
    refine ⟨v, rfl, ?_⟩
    change 0 < faceVol o φ q (D (axisVec 2)) * faceVol o φ q (D v) at h
    rw [key v, mul_left_comm] at h
    exact (pos_iff_pos_of_mul_pos h).2 hK

/-- The vertical has one face throughout a ball. -/
theorem faceVol_axis_mul_pos (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    (p q : EuclideanSpace ℝ (Fin 3)) :
    0 < faceVol o φ p (mfderiv (𝓡 3) thickeningModel φ p (axisVec 2)) *
      faceVol o φ q (mfderiv (𝓡 3) thickeningModel φ q (axisVec 2)) := by
  have hfield : ∀ v : EuclideanSpace ℝ (Fin 3), ContinuousOn (fun x =>
      (⟨φ x, mfderiv (𝓡 3) thickeningModel φ x v⟩ : FramedPoint F)) univ := by
    intro v
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
        (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (x, v) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact ((hφ.continuous_tangentMap (by simp)).comp h1).continuousOn
  exact vol_mul_pos_of_isPreconnected o isPreconnected_univ (hfield (axisVec 0))
    (hfield (axisVec 1)) (hfield (axisVec 2)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x _ => faceVol_axis_ne_zero o hφd x) (mem_univ p) (mem_univ q)

/-- Vectors at two points of a ball with the same face are both on the upper side or both not. -/
theorem isUpAt_iff_of_faceVol_mul_pos (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    {p q : EuclideanSpace ℝ (Fin 3)} {u u' : Vec3}
    (h : 0 < faceVol o φ p u * faceVol o φ q u') : IsUpAt φ p u ↔ IsUpAt φ q u' := by
  have h' := mul_pos h (faceVol_axis_mul_pos o hφ hφd p q)
  rw [mul_mul_mul_comm] at h'
  rw [isUpAt_iff o hφd, isUpAt_iff o hφd]
  rw [mul_comm (faceVol o φ p u), mul_comm (faceVol o φ q u')] at h'
  exact pos_iff_pos_of_mul_pos h'

end Skein.MarkedBridge
