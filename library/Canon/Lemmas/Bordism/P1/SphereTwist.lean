/-
The quaternion framing of the three-sphere turned by the inclusion into the quaternions.
-/
import Canon.Lemmas.Bordism.P1.QuaternionCube
import Canon.Lemmas.Bordism.P1.TwistDefect
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame

/-!
# The twisted quaternion framing of the three-sphere

The inclusion `q` of the three-sphere into the quaternions has `q⁻¹ dq = i, j, k` on the quaternion
frame, so `1 / 24π²` times the integral of `tr (q⁻¹ dq)³` is minus one.
-/

open Metric Manifold FurtherProofs.KuperbergFramed Manifold3.KKT
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace BordismB

/-- A point of the three-sphere as a unit quaternion. -/
def sphereQuaternion (p : RoundThree) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4))

theorem norm_sphereQuaternion (p : RoundThree) : ‖sphereQuaternion p‖ = 1 :=
  (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans (norm_eq_of_mem_sphere p)

theorem contMDiff_sphereQuaternion : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ sphereQuaternion := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff
    (n := ∞)).contMDiff.comp contMDiff_coe_sphere

/-- The Maurer–Cartan form of the inclusion is constant on the quaternion frame. -/
theorem quaternionForm_sphereQuaternion (p : RoundThree) (a : EuclideanSpace ℝ (Fin 3)) :
    quaternionForm sphereQuaternion p (quatFrame p a) = imag a := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) p
  have h1 : mvfderiv (𝓡 3) sphereQuaternion p (quatFrame p a) =
      Quaternion.linearIsometryEquivTuple.symm (quatMul (p : EuclideanSpace ℝ (Fin 4)) a) := by
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
      Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
    refine (mvfderiv_comp_of_hasFDerivAt hp L.hasFDerivAt _).trans ?_
    exact congrArg _ (mvfderiv_coe_quatFrame p a)
  have h2 : Quaternion.linearIsometryEquivTuple.symm (quatMul (p : EuclideanSpace ℝ (Fin 4)) a) =
      sphereQuaternion p * imag a := by
    have hr : (sphereQuaternion p).re = (p : EuclideanSpace ℝ (Fin 4)) 0 := by
      simp [sphereQuaternion]
    have hi : (sphereQuaternion p).imI = (p : EuclideanSpace ℝ (Fin 4)) 1 := by
      simp [sphereQuaternion]
    have hj : (sphereQuaternion p).imJ = (p : EuclideanSpace ℝ (Fin 4)) 2 := by
      simp [sphereQuaternion]
    have hk : (sphereQuaternion p).imK = (p : EuclideanSpace ℝ (Fin 4)) 3 := by
      simp [sphereQuaternion]
    ext <;> simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three, hr,
      hi, hj, hk] <;> ring
  rw [quaternionForm, h1, h2, ← mul_assoc, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, norm_sphereQuaternion]
  simp

/-- The integral of the cube of the Maurer–Cartan form. -/
theorem integral_cubeForm_sphereQuaternion :
    integral (𝓡 3) (sphereOrientation 3) (cubeForm fun p => unitEnd (sphereQuaternion p)) =
      -(24 * Real.pi ^ 2) := by
  rw [integral_eq_of_quatTriple (c := -12) fun p => ?_]
  · ring
  · let f : Fin 3 → Fin 3 → Fin 3 → ℤ := fun i j k =>
      if j = i + 1 ∧ k = j + 1 then -1 else if i = j + 1 ∧ j = k + 1 then 1 else 0
    have hf (i j k : Fin 3) : i ≠ j → j ≠ k → i ≠ k → (imag (EuclideanSpace.single i 1) *
        imag (EuclideanSpace.single j 1) * imag (EuclideanSpace.single k 1)).re = f i j k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [f]
    have hs : ∑ e : Equiv.Perm (Fin 3), (Equiv.Perm.sign e : ℤ) * f (e 0) (e 1) (e 2) = -6 := by
      decide +kernel
    have hv (i : Fin 3) : quatTriple p i = quatFrame p (EuclideanSpace.single i 1) := by
      fin_cases i <;> rfl
    have hl (i : Fin 3) : leftForm (fun p => unitEnd (sphereQuaternion p)) p (quatTriple p i) =
        quaternionEnd (imag (EuclideanSpace.single i 1)) := by
      rw [leftForm_unitEnd (contMDiff_sphereQuaternion.mdifferentiable (by simp) p)
        norm_sphereQuaternion, hv, quaternionForm_sphereQuaternion]
    refine (cubeForm_apply _ p _).trans ?_
    have h : ∀ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) * reTrace 3
        (leftForm (fun p => unitEnd (sphereQuaternion p)) p (quatTriple p (e 0)) *
          leftForm (fun p => unitEnd (sphereQuaternion p)) p (quatTriple p (e 1)) *
          leftForm (fun p => unitEnd (sphereQuaternion p)) p (quatTriple p (e 2))) =
        2 * ((Equiv.Perm.sign e : ℤ) * f (e 0) (e 1) (e 2) : ℤ) := fun e => by
      rw [hl, hl, hl, ← quaternionEnd_mul, ← quaternionEnd_mul, reTrace_quaternionEnd,
        hf _ _ _ (by simp) (by simp) (by simp)]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun e _ => h e, ← Finset.mul_sum, ← Int.cast_sum, hs]
    norm_num

/-- The matrix with a one and the unit quaternion `p` in `SU(2)` along the diagonal. -/
def sphereMatrix (p : RoundThree) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (p : EuclideanSpace ℝ (Fin 4)) 0 + (p : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I,
      (p : EuclideanSpace ℝ (Fin 4)) 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I;
    0, -(p : EuclideanSpace ℝ (Fin 4)) 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I,
      (p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I]

theorem sphereMatrix_eq (p : RoundThree) : sphereMatrix p =
    Gauge.firstRowBlock (Pi.single 0 1) (Quaternion.toMatrix (sphereQuaternion p)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem contMDiff_sphereMatrix (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun p => sphereMatrix p i j := by
  simp_rw [sphereMatrix_eq]
  cases i using Fin.cases with
  | zero => exact contMDiff_const
  | succ i => cases j using Fin.cases with
    | zero => exact contMDiff_const
    | succ j => exact (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ i j).comp
        Quaternion.toMatrix.toLinearMap)).contMDiff.comp contMDiff_sphereQuaternion

/-- **The quaternion framing turned by the unit quaternions** has a defect smaller by one. -/
theorem exists_isHirzebruchDefect_twist_quatFrame {s : ℝ}
    (hs : IsFramingNumber (sphereOrientation 3) quatFrame s) :
    ∃ α : P1Lift (sphereOrientation 3) 0, (∀ p a, α.toFun p (0, quatFrame p a) =
      (sphereMatrix p).mulVec fun i => (a i : ℂ)) ∧ IsHirzebruchDefect α (s - 1) := by
  have hd (p : RoundThree) : P1Lift.HasPosDet (sphereMatrix p) := by
    rw [sphereMatrix_eq]
    exact (P1Lift.quaternionBlock
      ⟨sphereQuaternion p, mem_sphere_zero_iff_norm.2 (norm_sphereQuaternion p)⟩).2
  refine ⟨(P1Lift.ofFraming hs.1).twist sphereMatrix
    (continuous_matrix fun i j => (contMDiff_sphereMatrix i j).continuous) hd, fun p a => ?_, ?_⟩
  · rw [P1Lift.twist_toFun]
    congr 1
    funext i
    rw [P1Lift.ofFraming_toFun, LinearEquiv.symm_apply_apply]
  · have h := isHirzebruchDefect_twist_ofFraming hs
      (continuous_matrix fun i j => (contMDiff_sphereMatrix i j).continuous) hd
      contMDiff_sphereMatrix
    have hu : (fun p => matrixEnd 3 (sphereMatrix p)) = fun p => unitEnd (sphereQuaternion p) :=
      funext fun p => by rw [sphereMatrix_eq, unitEnd]
    rw [hu, integral_cubeForm_sphereQuaternion] at h
    convert h using 1
    field_simp
    ring

end BordismB

end
