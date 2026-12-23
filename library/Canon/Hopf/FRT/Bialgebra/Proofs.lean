/-
Proof of the statement on the coquasitriangular structure of an FRT bialgebra.
-/
import Canon.Hopf.FRT.Bialgebra.Statements
import Canon.Lemmas.Hopf.FRT.Coquasitriangular
import Canon.Lemmas.Hopf.FRT.QuantumEquation

/-!
# The FRT bialgebra of a Yang–Baxter solution: proof

The pairing extends the values on the generators by the equation, its inverse comes from the
solution `(R⁻¹)₂₁`, and a form with the multiplicativity laws is fixed by its values on the
generators.
-/

open scoped TensorProduct

open Bialgebra Bialgebra.FRT

universe u

namespace FRTBialgebra

variable {k : Type u} [Field k]

/-- The FRT bialgebra of an invertible solution has exactly one coquasitriangular form with the
given values on the generators.

Route: the page draws the laws of the form for one solution, in the stated skein algebra of the
bigon, from its height exchange relation. Departure: for every solution they follow from the
relations of the algebra and the Yang–Baxter equation, the form of `R⁻¹` being the inverse
(`Bialgebra.FRT.exists_coquasitriangular`); uniqueness is `Bialgebra.FRT.coquasitriangular_unique`.
-/
theorem existsUnique_isCoquasitriangular_proved {n : ℕ} (hn : 1 ≤ n)
    (R : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) (hR : IsUnit R)
    (hYB : IsQuantumYangBaxter R) :
    let e := (Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))
    let M : Matrix (Fin n × Fin n) (Fin n × Fin n) k := LinearMap.toMatrix e e R
    ∃! r : FRTBialgebra M →ₗ[k] FRTBialgebra M →ₗ[k] k,
      HopfAlgebra.IsCoquasitriangular r ∧
        ∀ i j c d, r (gen M i j) (gen M c d) = M (i, c) (j, d) := by
  intro e M
  have hM : IsUnit M := hR.map (LinearMap.toMatrixAlgEquiv e)
  have hT : IsComatrix (k := k) (gen M) := ⟨comul_gen M, counit_gen M⟩
  obtain ⟨r, hr, hu, hcomm, hval⟩ := exists_coquasitriangular isUniversal hT
    (IsQYBE.of_isQuantumYangBaxter (Pi.basisFun k (Fin n)) hYB) hM
  exact ⟨r, ⟨⟨hu, hr.mul_right, hr.mul_left, hcomm⟩, hval⟩, fun r' h' =>
    coquasitriangular_unique isUniversal hT h'.1.isUnit hu h'.1.apply_mul_right
      h'.1.apply_mul_left hr.mul_right hr.mul_left fun i j c d => by rw [h'.2, hval]⟩

end FRTBialgebra
