/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Retractions along filtrations of the ends of an extension

An extension of `B` by `A` in an abelian category splits when its restriction to a subobject of
`B` splits and the quotient by the lift of this subobject splits, and its retraction onto a
quotient of `A` may be found on the pushed out extension.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_retraction_of_extension`
* `CategoryTheory.ShortComplex.ShortExact.exists_comp_eq_of_pushout`
-/

universe v u

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] {A M B : C} {i : A ⟶ M} {q : M ⟶ B}
  {w : i ≫ q = 0}

/-- An extension of `B` by `A` splits when those of a subobject of `B` by `A` inside it and of
the quotient by `A` onto which it maps split. -/
theorem exists_retraction_of_extension (hS : (ShortComplex.mk i q w).ShortExact) {B₁ B₃ : C}
    {b : B₁ ⟶ B} {c : B ⟶ B₃} {wb : b ≫ c = 0} (hB : (ShortComplex.mk b c wb).ShortExact)
    (h₁ : ∀ (M₁ : C) (κ : M₁ ⟶ M) (i₁ : A ⟶ M₁) (q₁ : M₁ ⟶ B₁) (w₁ : i₁ ≫ q₁ = 0), Mono κ →
      q₁ ≫ b = κ ≫ q → (ShortComplex.mk i₁ q₁ w₁).ShortExact → ∃ r, i₁ ≫ r = 𝟙 A)
    (h₃ : ∀ (M₃ : C) (π : M ⟶ M₃) (i₃ : A ⟶ M₃) (q₃ : M₃ ⟶ B₃) (w₃ : i₃ ≫ q₃ = 0), Epi π →
      π ≫ q₃ = q ≫ c → (ShortComplex.mk i₃ q₃ w₃).ShortExact → ∃ r, i₃ ≫ r = 𝟙 A) :
    ∃ r : M ⟶ A, i ≫ r = 𝟙 A := by
  have : Mono i := hS.mono_f
  have : Epi q := hS.epi_g
  have : Mono b := hB.mono_f
  have : Epi c := hB.epi_g
  let i₁ : A ⟶ pullback q b := pullback.lift i 0 (by rw [w, zero_comp])
  have hi₁ : i₁ ≫ pullback.fst q b = i := pullback.lift_fst _ _ _
  have hi₁' : i₁ ≫ pullback.snd q b = 0 := pullback.lift_snd _ _ _
  have : Mono i₁ := mono_of_mono_fac hi₁
  have h₁S : (ShortComplex.mk i₁ (pullback.snd q b) hi₁').ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _
        (KernelFork.IsLimit.ofι' _ hi₁' fun t ht => by
          obtain ⟨(l : _ ⟶ A), (hl : l ≫ i = _)⟩ := KernelFork.IsLimit.lift' hS.fIsKernel
            (t ≫ pullback.fst q b) (by
              change (t ≫ pullback.fst q b) ≫ q = 0
              rw [Category.assoc, pullback.condition, ← Category.assoc, ht, zero_comp])
          refine ⟨l, pullback.hom_ext ?_ ?_⟩
          · rw [Category.assoc, hi₁, hl]
          · rw [Category.assoc, hi₁', comp_zero, ht]) }
  obtain ⟨r₁, hr₁⟩ := h₁ _ _ i₁ _ hi₁' inferInstance pullback.condition.symm h₁S
  let sp := ShortComplex.Splitting.ofExactOfRetraction _ h₁S.exact r₁ hr₁ h₁S.epi_g
  let σ : B₁ ⟶ M := sp.s ≫ pullback.fst q b
  have hσ : σ ≫ q = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ b) sp.s_g).trans (Category.id_comp b)
  have : Mono σ := mono_of_mono_fac hσ
  let q₃ : cokernel σ ⟶ B₃ := cokernel.desc σ (q ≫ c) (by rw [← Category.assoc, hσ, wb])
  have hq₃ : cokernel.π σ ≫ q₃ = q ≫ c := cokernel.π_desc _ _ _
  have : Epi q₃ := epi_of_epi_fac hq₃
  have w₃ : (i ≫ cokernel.π σ) ≫ q₃ = 0 := by
    rw [Category.assoc, hq₃, ← Category.assoc, w, zero_comp]
  have : Mono (i ≫ cokernel.π σ) := Preadditive.mono_of_cancel_zero _ fun {T} t ht => by
    obtain ⟨(l : T ⟶ B₁), (hl : l ≫ σ = t ≫ i)⟩ := KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel σ)) (t ≫ i) (by
        change (t ≫ i) ≫ cokernel.π σ = 0
        rw [Category.assoc, ht])
    have hl0 : l = 0 := (cancel_mono b).1 (by
      rw [zero_comp, ← hσ, ← Category.assoc, hl, Category.assoc, w, comp_zero])
    exact (cancel_mono i).1 (by rw [zero_comp, ← hl, hl0, zero_comp])
  have h₃S : (ShortComplex.mk _ q₃ w₃).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _
        (CokernelCofork.IsColimit.ofπ' _ w₃ fun g hg => by
          obtain ⟨(g' : B ⟶ _), (hg' : q ≫ g' = _)⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel
            (cokernel.π σ ≫ g) (by rw [← Category.assoc]; exact hg)
          obtain ⟨(g'' : B₃ ⟶ _), (hg'' : c ≫ g'' = g')⟩ := CokernelCofork.IsColimit.desc'
            hB.gIsCokernel g' (by
              change b ≫ g' = 0
              rw [← hσ, Category.assoc, hg', ← Category.assoc, cokernel.condition, zero_comp])
          refine ⟨g'', (cancel_epi (cokernel.π σ)).1 ?_⟩
          rw [← Category.assoc, hq₃, Category.assoc, hg'', hg']) }
  obtain ⟨r₃, hr₃⟩ := h₃ _ _ _ q₃ w₃ inferInstance hq₃ h₃S
  exact ⟨cokernel.π σ ≫ r₃, by rw [← Category.assoc, hr₃]⟩

/-- A map from the first term of an extension to a quotient of it extends when the pushed out
extension splits. -/
theorem exists_comp_eq_of_pushout (hS : (ShortComplex.mk i q w).ShortExact) {A' : C} (π : A ⟶ A')
    [Epi π]
    (h : ∀ (M' : C) (p : M ⟶ M') (i' : A' ⟶ M') (q' : M' ⟶ B) (w' : i' ≫ q' = 0), Epi p →
      (ShortComplex.mk i' q' w').ShortExact → ∃ r, i' ≫ r = 𝟙 A') :
    ∃ r : M ⟶ A', i ≫ r = π := by
  have : Mono i := hS.mono_f
  have : Epi q := hS.epi_g
  let q' : pushout i π ⟶ B := pushout.desc q 0 (by rw [w, comp_zero])
  have hq₁ : pushout.inl i π ≫ q' = q := pushout.inl_desc _ _ _
  have hq₂ : pushout.inr i π ≫ q' = 0 := pushout.inr_desc _ _ _
  have : Epi q' := epi_of_epi_fac hq₁
  have hS' : (ShortComplex.mk _ q' hq₂).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _
        (CokernelCofork.IsColimit.ofπ' _ hq₂ fun g hg => by
          obtain ⟨(g' : B ⟶ _), (hg' : q ≫ g' = _)⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel
            (pushout.inl i π ≫ g) (by
              change i ≫ pushout.inl i π ≫ g = 0
              rw [← Category.assoc, pushout.condition, Category.assoc, hg, comp_zero])
          refine ⟨g', pushout.hom_ext ?_ ?_⟩
          · rw [← Category.assoc, hq₁, hg']
          · rw [← Category.assoc, hq₂, zero_comp, hg]) }
  obtain ⟨r, hr⟩ := h _ (pushout.inl i π) _ q' hq₂ inferInstance hS'
  exact ⟨pushout.inl i π ≫ r, by
    rw [← Category.assoc, pushout.condition, Category.assoc, hr, Category.comp_id]⟩

end CategoryTheory.ShortComplex.ShortExact
