/-
Arrows of Rouquier's category `B` appended to the right of a second red strand.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Injective.AppendInjective
import Canon.Bridge.Proofs.KLR.ToOtherHalf

/-!
# Arrows of `B` to the right of the last red strand

In each degree, when the label of the last red strand is large, an arrow of Rouquier's category
`B` is zero if it gives zero appended to the right of this strand.

## Main statements

* `KacMoody.exists_appendBlack_halfOther_injective`: the independence.
-/

noncomputable section

universe u v

open scoped TensorProduct
open Canon.TensorProductAlgebra (appendBlack appendRed)

namespace KacMoody

variable {I : Type u} {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
  {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : KLR.IsParameterPolynomials C Q)

open scoped Classical in
/-- **Arrows of `B` act injectively in each degree** to the right of a red strand with a large
label. -/
theorem exists_appendBlack_halfOther_injective (n : ℤ) :
    ∃ N : ℕ, ∀ {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ),
      (∀ i ∈ μ.support, N ≤ lam (Fin.last ℓ) i) →
      ∀ {ν₀ : I →₀ ℕ} (a : Canon.TensorProductAlgebra hQ.toOther (Fin.init lam) ν₀),
        appendRed hQ.toOther ν₀ lam a ≠ 0 →
        ∀ {y z : List I}, (y : Multiset I) = ν → ∀ t ∈ halfDegree Q C.pairing y z n,
          appendBlack hQ.toOther lam ν₀ μ
            (appendRed hQ.toOther ν₀ lam a ⊗ₜ halfOther hν hQ y z t) = 0 → t = 0 := by
  obtain ⟨N, hN⟩ :=
    Canon.TensorProductAlgebra.exists_appendBlack_appendRed_injective hQ.toOther μ n
  refine ⟨N, fun lam hlam ν₀ a ha y z hy t ht h0 => ?_⟩
  refine halfOther_injective hν hQ hy ?_
  rw [map_zero]
  exact hN lam hlam a ha _ (halfOther_mem_degreePiece hν hQ ht) h0

end KacMoody
