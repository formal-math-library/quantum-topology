/-
The two hexagon axioms of a pair of an R-element and an associator.
-/
import Canon.Lemmas.Hopf.TensorSwap

/-!
# Hexagon pairs

For an algebra `A` with an algebra map `Δ : A → A ⊗ A`, a hexagon pair is an element `R` of
`A ⊗ A` and an invertible element `Φ` of `A ⊗ A ⊗ A` subject to Drinfeld's two hexagon axioms.
These are the two laws that make a quasi-bialgebra with `R Δ = Δᵒᵖ R` quasitriangular; they are
used here alone, without coassociativity up to `Φ`, pentagon or counit.

## Main definitions

* `Export.IsHexagonPair Δ R Φ`: the two hexagon axioms for `(R, Φ)`.
-/

open scoped TensorProduct

namespace Export

/-- The pair of an element `R` of `A ⊗ A` and an invertible element `Φ` of `A ⊗ A ⊗ A` satisfies
the two hexagon axioms of a quasitriangular quasi-Hopf algebra for the algebra map
`Δ : A → A ⊗ A`, in Drinfeld's form:

* `(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ`,
* `(id ⊗ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`.

An index string places the factors of the tensor in the slots it lists, in that order, and puts
`1` in a slot that is not listed.

See more: standard textbooks
Convention: only the two hexagon axioms are asked: `R` need not be invertible and nothing else is assumed of `Δ`; the triple tensor power is bracketed to the left. The tensor products are the algebraic ones, so a formal series such as `exp (ħ t / 2)` is taken modulo a power of `ħ`. -/
structure IsHexagonPair {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    (Δ : A →ₐ[k] A ⊗[k] A) (R : A ⊗[k] A) (Φ : ((A ⊗[k] A) ⊗[k] A)ˣ) : Prop where
  /-- `(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ`. -/
  hexagon_fst : Algebra.TensorProduct.map Δ (AlgHom.id k A) R =
    Hopf.swapLast k A (Hopf.swapFirst k A Φ.val) *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) R *
      Hopf.swapLast k A Φ⁻¹.val *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) R * Φ.val
  /-- `(id ⊗ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`. -/
  hexagon_snd : Hopf.comulLast A Δ R =
    Hopf.swapFirst k A (Hopf.swapLast k A Φ⁻¹.val) *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) R *
      Hopf.swapFirst k A Φ.val *
      (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) R * Φ⁻¹.val

end Export
