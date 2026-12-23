/-
The coproduct of the double braiding of a hexagon pair.
-/
import Canon.Export.FiniteType.HexagonPair
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The double braiding of a hexagon pair

The first two legs of the double braiding, split by the coproduct: the third leg makes a full
twist round them, one after the other, conjugated by the associator.
-/

open scoped TensorProduct

namespace Export

/-- Let `A` be an algebra with an algebra map `Δ : A → A ⊗ A`, let `R` be in `A ⊗ A` and `Φ`
invertible in `A ⊗ A ⊗ A`, and suppose that `(R, Φ)` satisfies the two hexagon axioms.  With
the index strings placing the factors of a tensor in the listed slots,
`(Δ ⊗ id)(R₂₁ R₁₂) = Φ⁻¹ R₃₂ Φ₁₃₂ R₃₁ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ`.

Catalogue: qt-thm-w-export-ishexagonpair-doublebraiding -/
theorem isHexagonPair_doubleBraiding {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    (Δ : A →ₐ[k] A ⊗[k] A) (R : A ⊗[k] A) (Φ : ((A ⊗[k] A) ⊗[k] A)ˣ)
    (h : IsHexagonPair Δ R Φ) :
    let R₂₁ : A ⊗[k] A := Algebra.TensorProduct.comm k A A R
    let slots13 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A)
    let slots23 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A)
    let slots132 : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
      (((Algebra.TensorProduct.assoc k k k A A A).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm k A A))).trans
        (Algebra.TensorProduct.assoc k k k A A A).symm).toAlgHom
    Algebra.TensorProduct.map Δ (AlgHom.id k A) (R₂₁ * R) =
      Φ⁻¹.val * slots23 R₂₁ * slots132 Φ.val * (slots13 R₂₁ * slots13 R) * slots132 Φ⁻¹.val *
        slots23 R * Φ.val :=
  sorry

end Export
