import Canon.Export.Knot.SurfaceSeifertMatrix

/-!
# Seifert matrices of one surface are congruent
-/

open scoped Manifold

namespace Export

/-- Two Seifert matrices `S`, `S'` of one oriented surface, of sizes `r` and `r'`, differ by an
integral change of basis `P` with inverse `Q`: `S' = Pᵀ S P`.  In particular the sizes agree and,
read as a square matrix, `P` has determinant a unit.

Catalogue: qt-thm-w-export-isseifertmatrix-exists-congr
Convention: the surface lies in `ℝ³`, the 3-sphere minus a point off it, with its orientation given by its unit normal field `ν`. -/
theorem exists_congr_of_isSurfaceSeifertMatrix {n r r' : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSurfaceSeifertMatrix L F ν S) (hS' : IsSurfaceSeifertMatrix L F ν S') :
    ∃ (P : Matrix (Fin r) (Fin r') ℤ) (Q : Matrix (Fin r') (Fin r) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ S' = P.transpose * S * P ∧
        ∃ h : r = r', IsUnit (P.submatrix id (Fin.cast h)).det := sorry

end Export
