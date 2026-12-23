import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve

/-!
# Charts over an algebra are finite over the polynomials in the coordinate

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.finite_aeval_tensor`: the finiteness.
-/

universe u

open Polynomial TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- A chart over `R` is finite over the polynomials in the coordinate. -/
theorem finite_aeval_tensor {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {t : A}
    (hfin : (aeval t : k[X] →ₐ[k] A).toRingHom.Finite) (ht : Transcendental k t) :
    (aeval ((1 : R) ⊗ₜ[k] t) : R[X] →ₐ[R] R ⊗[k] A).toRingHom.Finite := by
  let := (aeval (R := R) ((1 : R) ⊗ₜ[k] t)).toRingHom.toAlgebra
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_aeval_tensor hfin ht R
  exact Module.Finite.of_basis b

end ClassicalLanglands.Picard.TwoChartCurve

end
