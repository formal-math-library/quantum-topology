/-
The quantum double of a finite-dimensional Hopf algebra together with its R-matrix.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra

/-!
# The quantum double with its R-matrix

For a finite-dimensional Hopf algebra `H` over a field `k`, the Drinfeld double `D(H)` is the
Hopf algebra `Hopf.DrinfeldDouble k H` on `H* ⊗ H`. It carries the two-tensor
`R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)`, written in a basis `eᵢ` of `H` with dual basis `eⁱ`. This file packs
the two into one object, the quasitriangular Hopf algebra `(D(H), R)`.

## Main definitions

* `Hopf.quantumDouble k H`: the pair `(D(H), R)`.
-/

open TensorProduct

namespace Hopf

universe u v

/-- The quantum double of a finite-dimensional Hopf algebra `H` over a field `k`, with its
R-matrix: the pair `(D(H), R)`. Its first component is the Drinfeld double
`D(H) = Hopf.DrinfeldDouble k H`, the Hopf algebra on `H* ⊗ H` with unit `ε ⊗ 1`, product
`(f ⊗ a) (g ⊗ b) = ∑ f g(S⁻¹ a₃ · a₁) ⊗ a₂ b`, coproduct `Δ (f ⊗ a) = ∑ (f₂ ⊗ a₁) ⊗ (f₁ ⊗ a₂)`,
counit `ε (f ⊗ a) = f(1) ε(a)` and antipode `S (f ⊗ a) = (ε ⊗ S a) (f ∘ S⁻¹ ⊗ 1)`. Its second
component is the element `R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` of `D(H) ⊗ D(H)`, where `eᵢ` is a basis of
`H` and `eⁱ` the dual basis of `H*`, the coordinate forms of `eᵢ`; the unit `1` of the dual `H*`
is the counit `ε` of `H`.

See more: standard textbooks
Convention: `R` is written in the basis `Module.finBasis k H` of `H`; it is the same element in every basis, and it is `Hopf.DrinfeldDouble.rMatrix k H`. -/
noncomputable def quantumDouble (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : (D : HopfAlgCat.{max u v} k) × (D ⊗[k] D) :=
  ⟨DrinfeldDouble k H,
    ∑ i, ((1 : Dual k H) ⊗ₜ[k] Module.finBasis k H i) ⊗ₜ[k]
      ((Dual.linearEquiv k H).symm ((Module.finBasis k H).coord i) ⊗ₜ[k] (1 : H))⟩

end Hopf
