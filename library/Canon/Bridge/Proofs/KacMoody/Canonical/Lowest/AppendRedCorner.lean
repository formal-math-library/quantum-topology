/-
Idempotents of `T^(λ₁,…,λ_ℓ)` with a further red strand appended.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Components
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedDimension
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Tail
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Factor

/-!
# Idempotents with a red strand appended

Appending a red strand keeps scalar corners.

* `Canon.TensorProductAlgebra.exists_eq_smul_appendRed`: the corner stays scalar.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

open Stendhal QuantumGroup QuantumGroup.HighestWeightTensor

universe u v

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin (ℓ + 1) → I → ℕ) {ν : I →₀ ℕ}

/-- A scalar corner stays scalar with a red strand appended. -/
theorem exists_eq_smul_appendRed {ε : TensorProductAlgebra P (Fin.init lam) ν}
    (hε : IsIdempotentElem ε) (hend : ∀ a, ε * a * ε = a → ∃ c : k, a = c • ε)
    {y : TensorProductAlgebra P lam ν}
    (hy : appendRed P ν lam ε * y * appendRed P ν lam ε = y) :
    ∃ c : k, y = c • appendRed P ν lam ε := by
  obtain ⟨b, hb⟩ := redTail_mul_mem_range P lam ν y
  rw [← appendRed_one] at hb
  obtain ⟨c, hc⟩ := hend (ε * b * ε) (by
    rw [← mul_assoc, ← mul_assoc, hε.eq, mul_assoc _ ε ε, hε.eq])
  refine ⟨c, ?_⟩
  rw [← map_smul, ← hc, map_mul, map_mul, hb, ← mul_assoc, ← mul_assoc,
    ← map_mul, mul_one, mul_assoc _ (appendRed P ν lam 1), ← map_mul, one_mul, hy]

end Canon.TensorProductAlgebra

end
