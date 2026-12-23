/-
The motion of the unit ball on the unit sphere.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Moves
import Canon.Bridge.Proofs.CGP.State.UnitBallMotion

/-!
# The motion of the ball on the sphere

On the unit sphere the motion of the ball is the map of the marked spheres which the moves of the
pants give, seen in the mirror `y ↦ -y`.

## Main results

* `CGP.UnitBall.toArcBall_eq_secondMirror_turnFamily`
-/

open Set Real Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP.UnitBall

open CGP.PantsMoves (secondMirror turnFamily topStretch verticalScale secondMirror_turnFamily_one)
open CGP.SphereAdaptor (spaceTurn turnAboutVertical turnAboutFirst normalScale verticalBoost)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem vStretch_eq_topStretch {u : E3} (hu : normSq3 u = 1) :
    vStretch (1 / 8) u = topStretch u := by
  have h : ‖verticalScale (1 / 8) u‖ = √(vStretchFactor (1 / 8) u) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three, verticalScale, vStretchFactor, normSq3] at hu ⊢
    linear_combination hu
  rw [topStretch, h]
  rfl

theorem rotateVertical_pi (p : E3) : Canon.rotateVertical π p = !₂[-p 0, -p 1, p 2] := by
  ext i
  fin_cases i <;> simp [Canon.rotateVertical]

theorem rotate_turn_eq_twist (v : E3) :
    turnAboutFirst (π / 2 * turnAboutVertical (π * (1 + (secondMirror v) 2 ^ 2 / 2))
          (secondMirror v) 0 ^ 2)
        (turnAboutVertical (π * (1 + (secondMirror v) 2 ^ 2 / 2)) (secondMirror v)) =
      Canon.rotateVertical π (axisTwist 1 (mirrorTwist v)) := by
  have hθ : π * (1 + v 2 ^ 2 / 2) = π + verticalAngle v := by
    rw [verticalAngle]
    ring
  have hw : turnAboutVertical (π * (1 + (secondMirror v) 2 ^ 2 / 2)) (secondMirror v) =
      !₂[-(mirrorTwist v) 0, -(mirrorTwist v) 1, (mirrorTwist v) 2] := by
    ext i
    fin_cases i <;>
      simp [turnAboutVertical, secondMirror, mirrorTwist, hθ, Real.cos_add, Real.sin_add] <;> ring
  rw [hw, rotateVertical_pi]
  ext i
  fin_cases i <;> simp [turnAboutFirst, axisTwist, axisAngle] <;> ring

theorem normalScale_rotate {q : E3} (hq : normSq3 q = 1) :
    normalScale (1 + 1) (Canon.rotateVertical π q) = Canon.rotateVertical π (stretch 2 q) := by
  have h : stretchFactor 2 q = q 0 ^ 2 + (1 + 1) ^ 2 * (q 1 ^ 2 + q 2 ^ 2) := by
    simp [stretchFactor, normSq3] at hq ⊢
    linear_combination -hq
  rw [stretch, h, rotateVertical_pi, rotateVertical_pi]
  ext i
  fin_cases i <;> simp [normalScale] <;> norm_num

theorem verticalBoost_rotate {q : E3} (hq : normSq3 q = 1) :
    Canon.rotateVertical π (verticalBoost (3 * 1 / 5) (Canon.rotateVertical π q)) = raise 1 q := by
  have h25 : √(1 - (3 * (1 : ℝ) / 5) ^ 2) = 4 / 5 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have h3 := three_le_raiseDen (ε := 1) (by norm_num) hq.le
  simp only [raiseDen, mul_one] at h3
  rw [hq] at h3
  have hne : 5 + q 2 * 3 ≠ 0 := by linarith
  rw [rotateVertical_pi, rotateVertical_pi, verticalBoost, h25, raise, raiseDen, hq]
  have h10 : (9 + 6 * 1 * q 2 + 1)⁻¹ = (5 + q 2 * 3)⁻¹ / 2 := by
    rw [div_eq_mul_inv, ← mul_inv]
    ring_nf
  ext i
  fin_cases i <;> simp only [h10] <;> simp <;> field_simp <;> ring

/-- On the unit sphere the motion of the ball is the map of the moves seen in the mirror. -/
theorem toArcBall_eq_secondMirror_turnFamily {u : E3} (hu : ‖u‖ = 1) :
    toArcBall u = secondMirror (turnFamily 1 u) := by
  have hn := normSq3_eq_one_iff.2 hu
  rw [secondMirror_turnFamily_one hu, ← vStretch_eq_topStretch hn, spaceTurn]
  simp only [smoothTransition.one, one_mul]
  rw [rotate_turn_eq_twist, normalScale_rotate ((normSq3_axisTwist (by norm_num) _).trans
    ((normSq3_mirrorTwist _).trans (normSq3_vStretch_eq (by norm_num) hn))),
    verticalBoost_rotate (normSq3_stretch_eq (stretchFactor_two_pos _)
      ((normSq3_axisTwist (by norm_num) _).trans
        ((normSq3_mirrorTwist _).trans (normSq3_vStretch_eq (by norm_num) hn))))]
  rfl

end CGP.UnitBall

end
