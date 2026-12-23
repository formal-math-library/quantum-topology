import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Basic
import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing

/-!
# Rotations of the coordinates of linear combinations of points

The coordinates of the points of a sphere can be permuted. For linear combinations of points this is
the action of a permutation matrix on the Eilenberg–MacLane spectrum.

## Main definitions

* `ComplementaryLemmas.LinearSphere.rotation`: the rotation of the coordinates, with `coeff_rotation`.
-/

open OrthogonalSpectrum

noncomputable section

namespace ComplementaryLemmas.LinearSphere

variable {A : Type} [AddCommGroup A] {n : ℕ}

/-- The matrix of the rotation of the coordinates. -/
def rotationMatrix (n : ℕ) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨(finRotate (n + 1)).permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]⟩

theorem continuous_act (B : Matrix.orthogonalGroup (Fin n) ℝ) :
    Continuous ((reducedLinearization A).act n B) := by
  have h : Continuous fun f : (reducedLinearization A).X n => (B, f) :=
    continuous_const.prodMk continuous_id
  have h' := ((reducedLinearization A).continuous_act n).comp h
  exact h'

variable (A n) in
/-- The rotation of the coordinates of the points. -/
def rotation : LinearSphere A (n + 1) ≃ₜ LinearSphere A (n + 1) where
  toFun := (reducedLinearization A).act (n + 1) (rotationMatrix n)
  invFun := (reducedLinearization A).act (n + 1) (star (rotationMatrix n))
  left_inv f := by
    rw [← (reducedLinearization A).act_mul, Unitary.star_mul_self]
    exact (reducedLinearization A).act_one _ f
  right_inv f := by
    rw [← (reducedLinearization A).act_mul, Unitary.mul_star_self]
    exact (reducedLinearization A).act_one _ f
  continuous_toFun := continuous_act _
  continuous_invFun := continuous_act _

theorem coeff_rotation (f : LinearSphere A (n + 1)) (x : Fin (n + 1) → ℝ) :
    coeff (rotation A n f) x = coeff f (Fin.cons (x (Fin.last n)) (Fin.init x)) := by
  have h : (rotationMatrix n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec
      (Fin.cons (x (Fin.last n)) (Fin.init x)) = x := by
    refine (Matrix.permMatrix_mulVec (R := ℝ) (finRotate (n + 1))).trans (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.init]
  have h' := LinearSphereRing.value_act (rotationMatrix n) f
    (Fin.cons (x (Fin.last n)) (Fin.init x))
  rw [h] at h'
  exact h'

end ComplementaryLemmas.LinearSphere
