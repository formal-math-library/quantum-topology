/-
Induction on the Artin generators of a braid group.
-/
import Canon.Lemmas.Braid.Basic

/-!
# Induction on the Artin generators of a braid group
-/

namespace Braid

namespace BraidGroup

variable {s n N : ℕ}

/-- To prove a property of all braids it is enough to prove it for the trivial braid and the
Artin generators, and that it passes to products and inverses. -/
theorem induction_σ {C : BraidGroup n → Prop} (b : BraidGroup n) (one : C 1)
    (gen : ∀ i : Fin (n - 1), C (σ i)) (mul : ∀ x y, C x → C y → C (x * y))
    (inv : ∀ x, C x → C x⁻¹) : C b := by
  have hb : b ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact gen i
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy
  | inv x _ hx => exact inv x hx

end BraidGroup

end Braid
