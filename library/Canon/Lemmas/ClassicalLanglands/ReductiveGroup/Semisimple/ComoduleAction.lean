/-
Functions as matrix coefficients of finite-dimensional comodules.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.CoeffSpan

/-!
# Functions as matrix coefficients

Every function on an affine group scheme lies in a finite-dimensional stable subspace, so it is a
matrix coefficient of a finite-dimensional comodule.

## Main results

* `FDComod.exists_mem_coeffSpan`: every function is a matrix coefficient.
-/

noncomputable section

open HopfAlgebra

universe u v

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- Every function is a matrix coefficient of some comodule. -/
theorem exists_mem_coeffSpan (b : H) : ∃ M : FDComod k H, b ∈ coeffSpan M := by
  obtain ⟨W, hb, hfin, hst⟩ := (RightComodule.self k H).exists_finite_stable b
  obtain ⟨n, c, hc, hle⟩ := exists_comatrix_of_isStable hst
  refine ⟨ofMatrix c hc, ?_⟩
  rw [coeffSpan_eq_span_of_basis _ (Pi.basisFun k (Fin n)) c fun j ↦ ?_]
  · exact hle hb
  · simp only [Pi.basisFun_apply]
    exact ofMatrix_coact_single c hc j

end FDComod
