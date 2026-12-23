/-
How the spinors of a field and of its twist along a knot turn against each other.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.EulerStructure.ExteriorSpinor
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Topology.TwistPairing

/-!
# The pairing of a field with its twist turns once around the knot

In the quaternion frame a field `-∂/∂θ` and its twist `cos (π|r|) ∂/∂θ + sin (π|r|) ∂/∂r` of the
tube of a knot have spinors whose pairing vanishes on the knot alone.  On a meridian circle it is,
up to a factor without zeros on the disc, a real linear function of the disc coordinate, so it
turns once when the tube preserves the orientation of the sphere.

## Main results

* `Manifold3.ChargeDetermined.pairing_twist_ne_zero`: the pairing vanishes on the knot alone.
* `Manifold3.ChargeDetermined.winds_pairing_twist`: it turns once.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Metric PoleDegree

noncomputable section

namespace Manifold3.ChargeDetermined

variable {l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (V : Knot.Tube l)

/-- The differential of a tube, in the quaternion frame. -/
def tubeCoord (p : ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
  (fieldCoord (V 0 p)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) p).toLinearMap

/-- The two manifold structures of `ℝ × ℂ` give the same differential in the frame. -/
theorem tubeCoord_eq (p v : ℝ × ℂ) :
    fieldCoord (V 0 p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) p v) = tubeCoord V p v := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  rfl

/-- The differential of a tube is injective in the frame. -/
theorem tubeCoord_injective (p : ℝ × ℂ) : Function.Injective (tubeCoord V p) := by
  intro v w h
  rw [← sub_eq_zero, ← map_sub] at h
  exact sub_eq_zero.1 ((V.mfderiv_self_injective 0 p)
    ((fieldCoord_eq_zero_iff.1 h).trans (map_zero _).symm))

/-- The differential of a tube in the frame is continuous in the point. -/
theorem continuous_tubeCoord (v : ℝ × ℂ) : Continuous fun p => tubeCoord V p v := by
  rw [← continuousOn_univ]
  refine continuousOn_fieldCoord (γ := fun p => V 0 p)
    (v := fun p => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) p v)
    (V.contMDiff 0).continuous.continuousOn ?_
  refine ((((V.contDiff_coe 0).continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).continuousOn).congr fun p _ => ?_
  exact (Manifold.fderiv_coe_sphere_comp
    ((V.contMDiff_self 0).mdifferentiableAt (by simp)) v).symm

/-- The determinant of three products of a quaternion with imaginary quaternions. -/
theorem det_quatMul (y : EuclideanSpace ℝ (Fin 4)) (a b c : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun (i j : Fin 4) =>
      (![y, Manifold.quatMul y a, Manifold.quatMul y b, Manifold.quatMul y c] i) j).det =
      (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 2 * det₃ (pairOf a) (pairOf b) (pairOf c) := by
  rw [Knot.Tube.det_rows]
  simp [det₃, pairOf, Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one,
    Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]
  ring

/-- A tube which preserves the orientation has positive determinants in the quaternion frame. -/
theorem det₃_tubeCoord_pos (hV : V.PreservesOrientation (Manifold.sphereOrientation 3))
    (p : ℝ × ℂ) :
    0 < det₃ (tubeCoord V p (1, 0)) (tubeCoord V p (0, 1)) (tubeCoord V p (0, Complex.I)) := by
  have h := (V.preservesOrientation_sphere_iff).1 hV 0 p
  have hv : ∀ v, fderiv ℝ (fun y => (V 0 y : EuclideanSpace ℝ (Fin 4))) p v =
      Manifold.quatMul (V 0 p : EuclideanSpace ℝ (Fin 4))
        ((Manifold.quatFrame (V 0 p)).symm (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) p v)) := fun v => by
    rw [Manifold.fderiv_coe_sphere_comp ((V.contMDiff_self 0).mdifferentiableAt (by simp)),
      ← Manifold.mvfderiv_coe_quatFrame, LinearEquiv.apply_symm_apply]
  rw [hv, hv, hv, det_quatMul, Manifold.sum_sq_of_mem_sphere_fin_four, one_pow, one_mul] at h
  exact h

/-- The pairing of spinors of the two fields vanishes on the knot alone. -/
theorem pairing_twist_ne_zero {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) {s s' : ℂ × ℂ}
    (hs : IsSpinor (tubeCoord V (t, w) (-1, 0)) s) (hs0 : s ≠ 0)
    (hs' : IsSpinor (tubeCoord V (t, w) (twistVector w)) s') (hs0' : s' ≠ 0) :
    pairing s s' ≠ 0 :=
  PoleDegree.pairing_twist_ne_zero (tubeCoord_injective V _) hw h0 hs hs0 hs' hs0'

/-- On a meridian circle of a positive tube the pairing turns once. -/
theorem winds_pairing_twist (hV : V.PreservesOrientation (Manifold.sphereOrientation 3))
    {so st : ℂ → ℂ × ℂ} {b : ℂ → ℝ × ℂ} (hso : ContinuousOn so (closedBall 0 1))
    (hst : ContinuousOn st (closedBall 0 1)) (hb : ContinuousOn b (closedBall 0 1))
    (hbe : ∀ w ∈ closedBall (0 : ℂ) 1, b w = tubeCoord V (0, w) (twistVector w))
    (hsox : ∀ w ∈ closedBall (0 : ℂ) 1,
      IsSpinor (tubeCoord V (0, w) (-1, 0)) (so w) ∧ so w ≠ 0)
    (hstx : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b w) (st w) ∧ st w ≠ 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Winds (fun θ => pairing (so (r * rim θ)) (st (r * rim θ))) 1 :=
  PoleDegree.winds_pairing_twist (A := fun w => tubeCoord V (0, w))
    (fun v => ((continuous_tubeCoord V v).comp (by fun_prop)).continuousOn)
    (fun w => tubeCoord_injective V (0, w)) (fun w _ => det₃_tubeCoord_pos V hV (0, w)) hso hst hb
    hbe hsox hstx hr

end Manifold3.ChargeDetermined
