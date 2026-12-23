import Canon.Export.Knot.SeifertMatrixCongr.Statements
import Canon.Lemmas.Export.Knot.SeifertCongruence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Seifert matrices of one surface are congruent: proof
-/

open scoped Manifold

namespace Export

/-- Two Seifert matrices of one oriented surface are congruent by a unimodular integer matrix.

Route: change of basis (`Knot.exists_matrix_eventually_curveLinkingNumber_eq_sum`, bilinearity of
the linking number with push-offs in homology classes), collected in
`Export.exists_congr_of_onSurface`. -/
theorem exists_congr_of_isSurfaceSeifertMatrix_proved {n r r' : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSurfaceSeifertMatrix L F ν S) (hS' : IsSurfaceSeifertMatrix L F ν S') :
    ∃ (P : Matrix (Fin r) (Fin r') ℤ) (Q : Matrix (Fin r') (Fin r) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ S' = P.transpose * S * P ∧
        ∃ h : r = r', IsUnit (P.submatrix id (Fin.cast h)).det := by
  obtain ⟨h, P, Q, hPQ, hQP, hS''⟩ := exists_congr_of_onSurface hS.1 hS.2 hS'.2
  subst h
  refine ⟨P, Q, hPQ, hQP, hS'', rfl, ?_⟩
  refine IsUnit.of_mul_eq_one Q.det ?_
  simp only [Fin.cast_refl, Matrix.submatrix_id_id]
  rw [← Matrix.det_mul, hPQ, Matrix.det_one]

end Export
