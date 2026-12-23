/-
The sum of the loops at a cut circle.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The loops at a cut

In a linear category let loops `A g` of an object `b` compose as the elements of a finite group,
let `σ : j ⟶ b` with retraction `r` be fixed by them, let every map from `b` to `j` be a multiple
of `r` and let every endomorphism of `b` which the loops fix factor through `σ`. Then the loops
fix `r` too and their sum is `|G| • (r ≫ σ)`. So an endomorphism through `j` is a multiple of the
sum of all loops, which is the equation of a 1-handle, and endomorphisms of `j` are scalars.

## Main results

* `FusionFieldTheory.Handles.sum_loops_eq_smul`: the sum of the loops.
* `FusionFieldTheory.Handles.exists_smul_sum_of_comp`: **the equation of a 1-handle.**
-/

open CategoryTheory

namespace FusionFieldTheory.Handles

variable {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k] [Linear k C]
  {G : Type*} {b j : C} {A : G → (b ⟶ b)} {σ : j ⟶ b} {r : b ⟶ j}
  (hr : σ ≫ r = 𝟙 j) (hline : ∀ v : b ⟶ j, ∃ a : k, v = a • r) (hfix : ∀ g, σ ≫ A g = σ)

include hr hline hfix in
/-- The loops fix the retraction. -/
theorem loop_comp_retraction (g : G) : A g ≫ r = r := by
  obtain ⟨a, ha⟩ := hline (A g ≫ r)
  have h : a • 𝟙 j = 𝟙 j := by rw [← hr, ← Linear.comp_smul, ← ha, reassoc_of% (hfix g)]
  rw [ha, ← Category.comp_id (a • r), Linear.smul_comp, ← Linear.comp_smul, h, Category.comp_id]

include hr hline in
/-- The endomorphisms of `j` are scalars. -/
theorem exists_eq_smul_id (f : j ⟶ j) : ∃ a : k, f = a • 𝟙 j := by
  obtain ⟨a, ha⟩ := hline (r ≫ f)
  exact ⟨a, by rw [← Category.id_comp f, ← hr, Category.assoc, ha, Linear.comp_smul]⟩

variable [Group G] [Fintype G] (hmul : ∀ g h, A g ≫ A h = A (g * h))
  (huniq : ∀ τ : b ⟶ b, (∀ g, τ ≫ A g = τ) → ∃ ρ : b ⟶ j, ρ ≫ σ = τ)

include hr hline hfix hmul huniq in
/-- **The sum of the loops** is the order of the group times the idempotent of `j`. -/
theorem sum_loops_eq_smul : ∑ g, A g = (Fintype.card G : k) • (r ≫ σ) := by
  obtain ⟨ρ, hρ⟩ := huniq (∑ g, A g) fun h => by
    rw [Preadditive.sum_comp]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulRight h) A
  obtain ⟨a, rfl⟩ := hline ρ
  have h : σ ≫ (∑ g, A g) = (Fintype.card G : k) • σ := by
    simp [Preadditive.comp_sum, hfix, Nat.cast_smul_eq_nsmul]
  rw [← hρ, Linear.smul_comp, Linear.comp_smul, reassoc_of% hr] at h
  rw [← hρ, Linear.smul_comp, ← Linear.comp_smul, h, Linear.comp_smul]

include hr hline hfix hmul huniq in
/-- **The equation of a 1-handle.** An endomorphism through `j` is a multiple of the sum of all
loops. -/
theorem exists_smul_sum_of_comp (hG : (Fintype.card G : k) ≠ 0) (f : b ⟶ j) (f' : j ⟶ b)
    (hf' : ∀ g, f' ≫ A g = f') : ∃ c : k, f ≫ f' = c • ∑ g, A g := by
  obtain ⟨e, rfl⟩ := hline f
  obtain ⟨ρ, hρ⟩ := huniq (r ≫ f') fun g => by rw [Category.assoc, hf']
  obtain ⟨e', rfl⟩ := hline ρ
  refine ⟨e * e' / (Fintype.card G : k), ?_⟩
  rw [sum_loops_eq_smul hr hline hfix hmul huniq, smul_smul, div_mul_cancel₀ _ hG,
    Linear.smul_comp, ← hρ, Linear.smul_comp, smul_smul]

end FusionFieldTheory.Handles
