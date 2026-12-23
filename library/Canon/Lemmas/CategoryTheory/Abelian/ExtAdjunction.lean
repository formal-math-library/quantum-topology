/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughInjectives.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Vanishing of Ext across an adjunction

Let a functor preserving monomorphisms be left adjoint to an exact functor, with enough injective
objects in its target. The positive `Ext` groups out of its values then vanish when those across
the adjunction do, by dimension shifting.

## Main results

* `CategoryTheory.subsingleton_ext_leftAdjoint`.
-/

universe w w' v v' u u'

namespace CategoryTheory

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {D : Type u'} [Category.{v'} D]
  [Abelian D] [HasExt.{w'} D] [EnoughInjectives D] {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
  [L.PreservesMonomorphisms] [G.Additive]

include adj in
/-- If `Ext^{n+1}(X, G Y)` vanishes then so does `Ext^{n+1}(L X, Y)`, for a functor `L` preserving
monomorphisms and left adjoint to an exact functor `G`. -/
theorem subsingleton_ext_leftAdjoint
    (hG : ∀ {S : ShortComplex D}, S.ShortExact → (S.map G).ShortExact) (X : C) (n : ℕ) :
    ∀ Y, Subsingleton (Ext.{w} X (G.obj Y) (n + 1)) →
      Subsingleton (Ext.{w'} (L.obj X) Y (n + 1)) := by
  induction n with
  | zero =>
    intro Y hY
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι Y))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ :=
      Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    obtain ⟨γ, hγ⟩ := Ext.covariant_sequence_exact₃ _ (hG hS) (Ext.mk₀ (adj.homEquiv _ _ f))
      (zero_add 1) (hY.elim _ _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X (G.obj S.X₂)).2 γ
    have hg : g ≫ G.map S.g = adj.homEquiv _ _ f :=
      (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hγ)
    have hf : (adj.homEquiv _ _).symm g ≫ S.g = f := by
      rw [← adj.homEquiv_naturality_right_symm, hg, Equiv.symm_apply_apply]
    rw [← hf, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega), hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro Y hY
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι Y))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Subsingleton (Ext.{w} X (G.obj S.X₃) (n + 1)) := by
      refine subsingleton_of_forall_eq 0 fun β => ?_
      obtain ⟨γ, rfl⟩ := Ext.covariant_sequence_exact₃ _ (hG hS) β rfl (hY.elim _ _)
      have : Injective (G.obj S.X₂) := adj.map_injective _ inferInstance
      have hγ : γ = 0 := Ext.eq_zero_of_injective (I := G.obj S.X₂) γ
      subst hγ
      exact Ext.zero_comp X (n + 1) (Ext.mk₀ (G.map S.g)) _ (add_zero _)
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) rfl
    rw [(ih _ this).elim β 0, Ext.zero_comp]

end CategoryTheory
