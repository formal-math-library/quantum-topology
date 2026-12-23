import Canon.Lemmas.ComplementaryLemmas.VertexModes.EnvelopingModules
import Canon.Lemmas.ComplementaryLemmas.VertexModes.WeightGrading
import Canon.Lemmas.Vertex.BosonAlgebra

/-!
# The energy of a free boson in its enveloping algebra

The normally ordered square of the current of a free boson has the coefficient `2 L₀`, which is not
zero in the enveloping algebra, as it multiplies the first excited state by two.
-/

open VertexOperator BosonFock MvPolynomial

namespace ComplementaryLemmas.VertexModes

/-- The operator `2 L₀` multiplies the first excited state by two. -/
theorem square_current_apply :
    ((chiralAlgebra.toVertexAlgebra.Y (((chiralAlgebra.toVertexAlgebra.Y (X 0))[[-1]])
      (X 0)))[[1]]) (X 0) = (2 : ℂ) • (X 0 : Fock) := by
  have h0 : ((chiralAlgebra.toVertexAlgebra.Y (X 0))[[-1]]) (X 0) =
      (2 : ℂ) • conformalVector := by
    change ((stateField (X 0))[[-1]]) (X 0) = _
    have h := mode_neg 0 0 (X 0)
    rw [Nat.cast_zero, neg_zero, zero_sub] at h
    rw [stateField_X_zero, ncoeff_current, h, conformalVector, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [h0]
  change ((stateField ((2 : ℂ) • conformalVector))[[1]]) (X 0) = _
  have h := ncoeff_conformalVector_mode 1 (-1) 1
  rw [mode_neg_one_one, ncoeff_conformalVector_one zero_le_one, map_zero, zero_sub, neg_smul,
    neg_neg, one_smul, show (1 : ℤ) + -1 - 1 = -1 by norm_num, mode_neg_one_one] at h
  rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, h]

/-- The operator `2 L₀` of a free boson is not zero in the enveloping algebra. -/
theorem envelopingMode_square_current_ne_zero :
    VertexAlgebra.envelopingMode (weightGrading chiralAlgebra)
      (((chiralAlgebra.toVertexAlgebra.Y (X 0))[[-1]]) (X 0)) 1 ≠ 0 := by
  obtain ⟨f, -, hf⟩ := VertexAlgebra.exists_hom_adjoint (weightGrading chiralAlgebra) (K := 0)
    fun m hm => weightPiece_of_neg chiralAlgebra hm
  intro h
  have h1 := hf (((chiralAlgebra.toVertexAlgebra.Y (X 0))[[-1]]) (X 0)) 1
  rw [h, map_zero] at h1
  have h2 := (LinearMap.congr_fun h1 (X 0)).trans square_current_apply
  exact smul_ne_zero two_ne_zero (X_ne_zero 0) h2.symm

end ComplementaryLemmas.VertexModes
