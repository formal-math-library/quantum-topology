/-
A matrix model of a connected reductive group.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.MatrixModel
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral

/-!
# Matrix models of connected reductive groups

A connected reductive group over an algebraically closed field of characteristic zero has a
generating comatrix and a normalised integral, so its trivialised torsors are lattices.

## Main results

* `HopfAlgebra.IsReductive.nonempty_matrixModel`: a matrix model exists.
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **A connected reductive group has a matrix model.** -/
theorem IsReductive.nonempty_matrixModel (hH : IsReductive k H) : Nonempty (MatrixModel k H) := by
  obtain ⟨n, c, hc, hgen⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  exact ⟨⟨n, c, hc, hgen, μ, hμ⟩⟩

end HopfAlgebra
