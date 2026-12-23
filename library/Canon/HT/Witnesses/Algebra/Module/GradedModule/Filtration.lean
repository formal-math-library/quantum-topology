import Canon.Algebra.Module.GradedModule.Filtration
import Canon.Algebra.Module.GradedModule.Filtration.Sanity

open GradedModule GradedModule.Filtration GradedModule.Filtration.Sanity

namespace HT.Witnesses.Algebra.Module.GradedModule.Filtration

/-- The degree filtration is nondegenerate: in degree `0` it is `0` at `p = -1` and all of `ℤ` at
`p = 0`, so the inclusion `F_{-1} ⊆ F_0` is strict. -/
theorem degFiltration_piece_neg_one_lt_zero :
    degFiltration.piece (-1) 0 = ⊥ ∧ degFiltration.piece 0 0 = ⊤ := by
  simp [degFiltration]

/-- The degree filtration is exhaustive: in every degree `n`, the union of the `F_p` is `ℤ`. -/
theorem degFiltration_exhaustive (n : ℤ) : (⨆ p, degFiltration.piece p n) = ⊤ :=
  eq_top_iff.2 (le_iSup_of_le n (by simp [degFiltration]))

end HT.Witnesses.Algebra.Module.GradedModule.Filtration

