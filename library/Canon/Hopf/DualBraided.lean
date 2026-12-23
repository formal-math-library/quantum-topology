/-
The dual braided Hopf algebra `U` of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.LMinus

/-!
# The dual braided Hopf algebra `U`

Let `A` be a Hopf algebra over a field with a universal R-matrix `R`; a ribbon Hopf algebra is
one. The module `A` with the adjoint action becomes a Hopf algebra in the braided category of
`A`-modules, dual to the braided Hopf algebra of functions on `A`: its product and counit are
those of `A`, while the comultiplication and the antipode are twisted by `R`.

## Main definitions

* `Hopf.dualBraidedHopf hR`: the five operations of `U`.
-/

namespace Hopf

universe u v

open TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The dual braided Hopf algebra `U` of a Hopf algebra `A` with universal R-matrix
`R = ∑ R'ᵢ ⊗ R''ᵢ`: the space `A` with, in this order,

* the adjoint action `a ▷ x = ∑ a₁ x S(a₂)`;
* the product of `A`;
* the comultiplication `∇x = ∑ (R''ᵢ ▷ x₂) ⊗ R'ᵢ x₁`;
* the counit of `A`;
* the antipode `γ_U(x) = u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`, where `u = ∑ S(R''ᵢ) R'ᵢ` is the Drinfeld
  element.

The unit is that of `A`. The equality of `∇` with `∑ x₁ S(R''ᵢ) ⊗ (R'ᵢ ▷ x₂)`, the counit laws
and the antipode law follow from the axioms of `R`, so they are not part of the definition.

Convention: `R` is any universal R-matrix; neither the ribbon element nor separation of `A` by its finite-dimensional modules is used. In a ribbon Hopf algebra with `ν⁻¹ = (∑ R'ᵢ S(R''ᵢ)) κ` and `ν⁻² = u S(u)` the element `ν κ⁻¹` is `u⁻¹`, so `γ_U` is `x ↦ ν κ⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`.

See more: lyubashenko-invariants-mcg p.15
See more: lyubashenko-invariants-mcg p.14 -/
noncomputable def dualBraidedHopf (_hR : IsUniversalRMatrix k R) :
    (A →ₗ[k] A →ₗ[k] A) × (A →ₗ[k] A →ₗ[k] A) × (A →ₗ[k] A ⊗[k] A) × (A →ₗ[k] k) ×
      (A →ₗ[k] A) :=
  (adjoint k, LinearMap.mul k A, dualBraidedComul R, Coalgebra.counit (R := k) (A := A),
    dualBraidedAntipode R)

end Hopf
