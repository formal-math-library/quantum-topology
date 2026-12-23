import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section

namespace FreeAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

abbrev augmentationIdeal : Ideal (FreeAlgebra R X) := RingHom.ker (algebraMapInv (R := R) (X := X))

abbrev Truncation (n : ℕ) : Type _ := FreeAlgebra R X ⧸ augmentationIdeal R X ^ n

def completion : Subalgebra R (∀ n : ℕ, Truncation R X n) where
  carrier := {f | ∀ n, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (f (n + 1)) = f n}
  mul_mem' {f g} hf hg n := by
    simp only [Set.mem_ofPred_eq] at hf hg; simp only [Pi.mul_apply, map_mul, hf n, hg n]
  add_mem' {f g} hf hg n := by
    simp only [Set.mem_ofPred_eq] at hf hg; simp only [Pi.add_apply, map_add, hf n, hg n]
  algebraMap_mem' r n := Ideal.Quotient.factor_mk _ _

scoped notation:max R "⟨⟨" X "⟩⟩" => Subtype (· ∈ FreeAlgebra.completion R X)

@[simp] theorem mem_completion {f : ∀ n : ℕ, Truncation R X n} : f ∈ completion R X ↔
    ∀ n, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (f (n + 1)) = f n := Iff.rfl

end FreeAlgebra

end
