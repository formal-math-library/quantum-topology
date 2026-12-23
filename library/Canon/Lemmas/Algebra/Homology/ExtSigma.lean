import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Extensions out of a coproduct

In an abelian category with enough injectives, objects without higher extensions by anything in
a class closed under cokernels of embeddings into injectives form a class closed under coproducts.

## Main results

* `CategoryTheory.Abelian.Ext.subsingleton_sigma`: the statement.
-/

universe w t v u

noncomputable section

namespace CategoryTheory.Abelian.Ext

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {ι : Type t} (P : ι → C) [HasCoproduct P]

/-- If no `P i` has higher extensions by `N`, neither has their coproduct. -/
theorem subsingleton_sigma (n : ℕ) (N : C)
    (h : ∀ i m, Subsingleton (Ext (P i) N (m + 1))) : Subsingleton (Ext (∐ P) N (n + 1)) := by
  induction n generalizing N with
  | zero =>
    let S : ShortComplex C :=
      ShortComplex.mk (Injective.ι N) (cokernel.π (Injective.ι N)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel S.f) }
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have : Injective S.X₂ := Injective.injective_under N
    obtain ⟨β, rfl⟩ := covariant_sequence_exact₁ _ hS α (eq_zero_of_injective _) (zero_add 1)
    obtain ⟨f, rfl⟩ := (mk₀_bijective _ _).2 β
    have hl (i : ι) : ∃ g : P i ⟶ S.X₂, g ≫ S.g = Sigma.ι P i ≫ f := by
      obtain ⟨x, hx⟩ := covariant_sequence_exact₃ _ hS (mk₀ (Sigma.ι P i ≫ f)) (zero_add 1)
        ((h i 0).elim _ _)
      obtain ⟨g, rfl⟩ := (mk₀_bijective _ _).2 x
      rw [mk₀_comp_mk₀] at hx
      exact ⟨g, (mk₀_bijective _ _).1 hx⟩
    choose g hg using hl
    have hf : Sigma.desc g ≫ S.g = f := Sigma.hom_ext _ _ fun i => by
      rw [Sigma.ι_desc_assoc, hg]
    rw [← hf, ← mk₀_comp_mk₀, comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega),
      hS.comp_extClass, comp_zero]
  | succ n ih =>
    let S : ShortComplex C :=
      ShortComplex.mk (Injective.ι N) (cokernel.π (Injective.ι N)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel S.f) }
    have : Injective S.X₂ := Injective.injective_under N
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ := covariant_sequence_exact₁ _ hS α (eq_zero_of_injective _) rfl
    have := ih S.X₃ fun i m => subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨y, rfl⟩ := covariant_sequence_exact₃ (P i) hS x (n₁ := m + 1 + 1) rfl
        ((h i (m + 1)).elim _ _)
      rw [eq_zero_of_injective y, zero_comp]
    rw [Subsingleton.elim β 0, zero_comp]

end CategoryTheory.Abelian.Ext

end
