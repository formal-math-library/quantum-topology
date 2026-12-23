/-
Proof: the coproduct of the Drinfeld element of a quasitriangular Hopf algebra.
-/
import Canon.Export.Category.ComulDrinfeldElementMul.Statements
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The coproduct of the Drinfeld element: proof

The product formula is the library's lemma on the Drinfeld element; the monodromy is a product of
two invertible elements, so the formula can be solved for `Δ u`.
-/

open TensorProduct

namespace Export

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Proof of `Export.comul_drinfeldElement_mul`.

Route: Drinfeld's formula is `Hopf.IsUniversalRMatrix.comul_drinfeldElement_mul`; invertibility of the monodromy
follows from that of `R` because the flip is a ring map, and the second form by cancelling. -/
theorem comul_drinfeldElement_mul_proved {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) * (TensorProduct.comm k H H R * R) =
        Hopf.drinfeldElement k R ⊗ₜ[k] Hopf.drinfeldElement k R ∧
      ∃ hQ : IsUnit (TensorProduct.comm k H H R * R),
        Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) =
          (Hopf.drinfeldElement k R ⊗ₜ[k] Hopf.drinfeldElement k R) *
            (↑hQ.unit⁻¹ : H ⊗[k] H) := by
  have hu : IsUnit (TensorProduct.comm k H H R) :=
    hR.isUnit.map (Algebra.TensorProduct.comm k H H).toAlgHom
  refine ⟨hR.comul_drinfeldElement_mul, hu.mul hR.isUnit, ?_⟩
  rw [← hR.comul_drinfeldElement_mul, mul_assoc, IsUnit.mul_val_inv, mul_one]

end Export
