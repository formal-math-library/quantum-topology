import Canon.Lemmas.CobordismLow.FramingHomotopy
import Canon.Lemmas.CobordismLow.Rotation

/-!
# Rotated framings

A framing can be rotated by a smooth angle. The rotations by angles multiply by adding the
angles, and a whole number of turns is the identity.
-/

open Set Topology Filter Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A rotation has determinant one. -/
@[simp]
theorem det2_rotation2 (t : ℝ) : det2 (rotation2 t) = 1 := by
  simp [det2, rotation2, ← sq]

/-- The rotation by zero is the identity. -/
@[simp]
theorem rotation2_zero : rotation2 0 = one2 := by
  simp [rotation2, one2]

/-- Rotations compose by adding the angles. -/
theorem mul2_rotation2 (a b : ℝ) : mul2 (rotation2 a) (rotation2 b) = rotation2 (a + b) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul2, rotation2, Fin.sum_univ_two, cos_add, sin_add] <;> ring

/-- The rotation by a whole number of turns is the identity. -/
theorem rotation2_int (n : ℤ) : rotation2 (n * (2 * π)) = one2 := by
  have h : sin ((n : ℝ) * (2 * π)) = 0 := Real.sin_eq_zero_iff.2 ⟨n * 2, by push_cast; ring⟩
  simp [rotation2, one2, Real.cos_int_mul_two_pi, h]

/-- Rotating before an array adds to its angle. -/
theorem IsAngle.mul_rotation2 {A : Fin 2 → Fin 2 → ℝ} {φ : ℝ} (h : IsAngle A φ) (a : ℝ) :
    IsAngle (mul2 A (rotation2 a)) (φ + a) := by
  obtain ⟨r, hr, h0, h1⟩ := h
  refine ⟨r, hr, ?_, ?_⟩
  · simp [mul2, rotation2, Fin.sum_univ_two, h0, h1, cos_add]
    ring
  · simp [mul2, rotation2, Fin.sum_univ_two, h0, h1, sin_add]
    ring

/-- A smooth angle gives a smooth rotation. -/
theorem contDiffOn_rotation2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {χ : E → ℝ} (hχ : ContDiffOn ℝ ∞ χ s) : ContDiffOn ℝ ∞ (fun x ↦ rotation2 (χ x)) s :=
  contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ by
    fin_cases i <;> fin_cases j
    exacts [hχ.cos, hχ.sin, hχ.sin.neg, hχ.cos]

namespace FramedSurface

variable {S T : FramedSurface} {K : Set (ℝ × ℝ)} {χ : SurfaceSpace → ℝ}

/-- The framed surface with its framing rotated by a smooth angle. -/
def rotateFrame (T : FramedSurface) (χ : SurfaceSpace → ℝ) (hχ : ContDiffOn ℝ ∞ χ T.carrier) :
    FramedSurface :=
  T.reframe (fun p ↦ rotation2 (χ p)) (contDiffOn_rotation2 hχ) fun _ _ ↦ by simp

/-- The rotated framing. -/
theorem frame_rotateFrame (T : FramedSurface) (hχ : ContDiffOn ℝ ∞ χ T.carrier)
    (p : SurfaceSpace) :
    (T.rotateFrame χ hχ).frame p = recombine (rotation2 (χ p)) (T.frame p) :=
  rfl

/-- Where the angle is a whole number of turns the framing is unchanged. -/
theorem frame_rotateFrame_eq (T : FramedSurface) (hχ : ContDiffOn ℝ ∞ χ T.carrier)
    {p : SurfaceSpace} {n : ℤ} (h : χ p = n * (2 * π)) :
    (T.rotateFrame χ hχ).frame p = T.frame p := by
  rw [frame_rotateFrame, h, rotation2_int, recombine_one2]

end FramedSurface

end CobordismLow
