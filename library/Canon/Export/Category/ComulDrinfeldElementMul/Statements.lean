/-
Statement: the coproduct of the Drinfeld element of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.Algebra.Field.Defs

/-!
# The coproduct of the Drinfeld element

For a universal R-matrix `R` with Drinfeld element `u`, the product of `Δ u` with the monodromy
`R₂₁ R` is `u ⊗ u`.
-/

open TensorProduct

namespace Export

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- For a universal R-matrix `R` of a Hopf algebra over a field, with Drinfeld element `u`, one
has `Δ(u) (R₂₁ R) = u ⊗ u`; the monodromy `R₂₁ R` is invertible and `Δ(u)` equals
`(u ⊗ u) (R₂₁ R)⁻¹`.

Catalogue: qt-thm-w-export-comul-drinfeldelement-mul -/
theorem comul_drinfeldElement_mul {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) * (TensorProduct.comm k H H R * R) =
        Hopf.drinfeldElement k R ⊗ₜ[k] Hopf.drinfeldElement k R ∧
      ∃ hQ : IsUnit (TensorProduct.comm k H H R * R),
        Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) =
          (Hopf.drinfeldElement k R ⊗ₜ[k] Hopf.drinfeldElement k R) * (↑hQ.unit⁻¹ : H ⊗[k] H) :=
  sorry

end Export
