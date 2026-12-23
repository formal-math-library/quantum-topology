/-
The adjoint action of SL₂ on traceless matrices.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The adjoint action of `SL₂` is not commutative

## Main results

* `HopfAlgebra.SpecialLinearFunctions.tangentMatrix_adjoint_point`: on matrices a point acts by
  conjugation.
* `HopfAlgebra.SpecialLinearFunctions.exists_adjoint_noncommuting`: two points whose adjoint
  actions do not commute, and a point that moves a tangent vector otherwise than its inverse.
-/

noncomputable section

open Coalgebra

namespace HopfAlgebra.SpecialLinearFunctions

/-- The matrix of an adjoint image is the conjugate of the matrix. -/
theorem tangentMatrix_adjoint_point {n : ℕ}
    (g : SpecialLinearFunctions ℂ n →ₐ[ℂ] ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n)) :
    tangentMatrix (PointDerivation.adjoint g ξ) =
      g.mapMatrix (generic ℂ n) * tangentMatrix ξ * (g.mapMatrix (generic ℂ n)).adjugate := by
  have hinv : (g.mapMatrix (generic ℂ n)).adjugate = (pointInv g).mapMatrix (generic ℂ n) := by
    rw [← AlgHom.map_adjugate]
    exact (Matrix.ext fun i j ↦ congrArg g (antipodeAlg_entry ℂ n i j)).symm
  rw [hinv]
  ext i j
  have hc : ∀ i j, comul (R := ℂ) (entry ℂ n i j) = ∑ l, entry ℂ n i l ⊗ₜ[ℂ] entry ℂ n l j :=
    comulAlg_entry ℂ n
  rw [tangentMatrix_apply, PointDerivation.adjoint_apply, pointConjugation, AlgHom.comp_apply]
  simp [rightShift, leftShift, hc, map_sum, Matrix.mul_apply, tangentMatrix_apply, Finset.mul_sum,
    generic, Matrix.map_apply, mul_comm, mul_left_comm]

/-- In `SL₂` the point `diag(2, 1/2)` and an upper triangular one act on the Lie algebra by
maps that do not commute, and the first moves `e` otherwise than its inverse. -/
theorem exists_adjoint_noncommuting :
    ∃ (g h : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
      (ξ η : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)),
      PointDerivation.adjoint g (PointDerivation.adjoint h ξ) ≠
          PointDerivation.adjoint h (PointDerivation.adjoint g ξ) ∧
        PointDerivation.adjoint g η ≠ PointDerivation.adjoint (pointInv g) η := by
  have hA : (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [Matrix.det_fin_two]
  have hB : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [Matrix.det_fin_two]
  let g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ := lift (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) hA
  let h : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ :=
    lift (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) hB
  have hg : g.mapMatrix (generic ℂ 2) = !![2, 0; 0, 1 / 2] :=
    Matrix.ext fun i j ↦ lift_entry _ hA i j
  have hh : h.mapMatrix (generic ℂ 2) = !![1, 1; 0, 1] :=
    Matrix.ext fun i j ↦ lift_entry _ hB i j
  obtain ⟨ξ, hξ⟩ := exists_tangent (k := ℂ) (M := !![1, 0; 0, -1]) (by simp [Matrix.trace_fin_two])
  obtain ⟨η, hη⟩ := exists_tangent (k := ℂ) (M := !![0, 1; 0, 0]) (by simp [Matrix.trace_fin_two])
  refine ⟨g, h, ξ, η, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have := congrArg tangentMatrix heq
    simp only [tangentMatrix_adjoint_point, hg, hh, hξ, Matrix.adjugate_fin_two_of] at this
    have := congrFun (congrFun this 0) 1
    norm_num at this
  · have h3 := congrArg (fun v ↦ tangentMatrix (PointDerivation.adjoint g v)) heq
    simp only [PointDerivation.adjoint_adjoint g (pointInv g), toConv_pointInv, mul_inv_cancel,
      PointDerivation.adjoint_one] at h3
    simp only [tangentMatrix_adjoint_point, hg, hη, Matrix.adjugate_fin_two_of] at h3
    have := congrFun (congrFun h3 0) 1
    norm_num at this

end HopfAlgebra.SpecialLinearFunctions

end
