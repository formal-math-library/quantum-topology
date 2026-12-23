/-
The multiplication of the representation ring of `U_h(sl₂)`.
-/
import Canon.Lemmas.RepresentationRing.Multiplicities
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Multiplication

/-!
# The multiplication of the representation ring

The multiplication that the tensor product of representations induces on the free module on the
symbols `V_n` exists, is unique, and is given by the Clebsch–Gordan rule.

## Main results

* `ComparisonTheorems.RepresentationRing.isRepresentationRingMul_iff`: the Clebsch–Gordan rule.
* `ComparisonTheorems.RepresentationRing.exists_isRepresentationRingMul_iff`: existence and uniqueness.
-/

noncomputable section

namespace ComparisonTheorems.RepresentationRing

variable {A : Type*} [CommRing A]

/-- **The multiplication of the representation ring** is given by the Clebsch–Gordan rule. -/
theorem isRepresentationRingMul_iff {μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A)} :
    IsRepresentationRingMul μ ↔ ∀ m n, μ (.single m 1) (.single n 1) =
      ∑ j ∈ Finset.range (min m n + 1), .single (Nat.dist m n + 2 * j) 1 := by
  have key : ∀ m n, (∑ j ∈ Finset.range (min m n + 1),
      Finsupp.single (Nat.dist m n + 2 * j) 1).sum (fun k a => a • Finsupp.single k (1 : A)) =
      ∑ j ∈ Finset.range (min m n + 1), Finsupp.single (Nat.dist m n + 2 * j) (1 : A) :=
    fun m n => by
      rw [← Finsupp.sum_finsetSum_index (h := fun k a => a • Finsupp.single k (1 : A))
        (fun _ => zero_smul ℕ _) fun _ _ _ => add_smul _ _ _]
      refine Finset.sum_congr rfl fun j _ => (Finsupp.sum_single_index
        (h := fun k a => a • Finsupp.single k (1 : A)) (zero_smul ℕ _)).trans (one_smul ℕ _)
  refine forall₂_congr fun m n => ⟨fun h => ?_, fun h c hc => ?_⟩
  · rw [h _ (isIsomorphic_tensor_irrep m n), key]
  · obtain ⟨Φ⟩ := isIsomorphic_directSum_iff.1 hc
    obtain ⟨Ψ⟩ := isIsomorphic_directSum_iff.1 (isIsomorphic_tensor_irrep m n)
    rw [h, multiplicities_unique Φ Ψ, key]

variable (A) in
/-- The multiplication of the representation ring exists and is unique. -/
theorem exists_isRepresentationRingMul_iff :
    ∃ μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A), ∀ ν, IsRepresentationRingMul ν ↔ ν = μ := by
  let μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) := Finsupp.linearCombination A fun m =>
    Finsupp.linearCombination A fun n =>
      ∑ j ∈ Finset.range (min m n + 1), .single (Nat.dist m n + 2 * j) 1
  have hμ : IsRepresentationRingMul μ := isRepresentationRingMul_iff.2 fun m n => by
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  refine ⟨μ, fun ν => ⟨fun hν => ?_, fun h => h ▸ hμ⟩⟩
  refine Finsupp.basisSingleOne.ext fun m => Finsupp.basisSingleOne.ext fun n => ?_
  rw [Finsupp.coe_basisSingleOne, isRepresentationRingMul_iff.1 hν,
    isRepresentationRingMul_iff.1 hμ]

end ComparisonTheorems.RepresentationRing

end
