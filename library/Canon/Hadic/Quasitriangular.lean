/-
Universal R-matrices for topological coproducts over a power series ring.
-/
import Canon.Hadic.Completion

/-!
# Topological universal R-matrices

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`, with a coproduct
`Δ : A → A ⊗̂ A` into the completed tensor square, as for a topological Hopf algebra. A
universal R-matrix is an invertible element `R` of `A ⊗̂ A` that intertwines `Δ` with the
opposite coproduct and satisfies `(Δ ⊗̂ id) R = R₁₃ R₂₃` and `(id ⊗̂ Δ) R = R₁₃ R₁₂`.

## Main definitions

* `Hadic.IsUniversalRMatrix k Δ R`: `R` is a universal R-matrix for the coproduct `Δ`.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- A universal R-matrix for an algebra `A` over `k⟦X⟧` with a coproduct
`Δ : A → A ⊗̂ A` into the completed tensor square: an invertible element `R` of `A ⊗̂ A` with
`R Δ(x) = Δᵒᵖ(x) R` for all `x` (that is, `R Δ(x) R⁻¹ = Δᵒᵖ(x)`, where `Δᵒᵖ` is `Δ` followed
by the flip), `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` in `(A ⊗̂ A) ⊗̂ A` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂` in
`A ⊗̂ (A ⊗̂ A)`.

See more: habiro-le-unified-simple-lie p.15
See more: lyubashenko-invariants-mcg p.22
Convention: the two hexagon identities are read in the two bracketings of the triple completed tensor product, so that no associativity isomorphism is needed; the Hopf algebra axioms for `Δ` are not part of the predicate. -/
structure IsUniversalRMatrix (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (R : completedTensor k A A) : Prop where
  /-- `R` is invertible in the algebra `A ⊗̂ A`. -/
  isUnit : IsUnit R
  /-- `R Δ(x) = Δᵒᵖ(x) R`. -/
  mul_comul : ∀ x : A, R * Δ x = completedTensorComm k A A (Δ x) * R
  /-- `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` in `(A ⊗̂ A) ⊗̂ A`, where `R₁₃` and `R₂₃` are the images of `R`
  under `a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b` and `a ⊗̂ b ↦ (1 ⊗̂ a) ⊗̂ b`. -/
  comul_fst : completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) R =
    completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R *
      completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R
  /-- `(id ⊗̂ Δ)(R) = R₁₃ R₁₂` in `A ⊗̂ (A ⊗̂ A)`, where `R₁₃` and `R₁₂` are the images of `R`
  under `a ⊗̂ b ↦ a ⊗̂ (1 ⊗̂ b)` and `a ⊗̂ b ↦ a ⊗̂ (b ⊗̂ 1)`. -/
  comul_snd : completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ R =
    completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) R *
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) R

end Hadic
