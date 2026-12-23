/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Simple objects from a restriction functor

Let `res : C ⥤ D` be an exact functor of abelian categories (restriction to an open piece). Let
`φ : A ⟶ B` restrict to an isomorphism, where no non-zero epimorphism leaves `A` for,
and no non-zero map enters `B` from, an object with zero restriction (as for `A = j_! L`, `B = j_* L`), and where `res B` has no proper
non-zero subobject that is itself a restriction. Then the image of `φ` is simple, and it is the
only simple object mapping to `B` by a map that is non-zero on the piece.

Only exactness of `res` enters, so the target category may be that of all sheaves of modules on
the open piece.

## Main results

* `CategoryTheory.simple_image_of_isIso_map`: the image is simple.
* `CategoryTheory.nonempty_iso_image_of_simple`: the uniqueness.
-/

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D] [Abelian D]
  {res : C ⥤ D} [res.PreservesZeroMorphisms] [res.PreservesMonomorphisms]
  [res.PreservesEpimorphisms] {A B : C} (φ : A ⟶ B) [IsIso (res.map φ)]

omit [res.PreservesZeroMorphisms] [res.PreservesEpimorphisms] in
/-- If a map restricts to an isomorphism then both parts of its image factorisation do. -/
theorem isIso_map_image_parts :
    IsIso (res.map (factorThruImage φ)) ∧ IsIso (res.map (image.ι φ)) := by
  have hι : IsIso (res.map (image.ι φ)) := by
    have h : res.map (factorThruImage φ) ≫ res.map (image.ι φ) = res.map φ := by
      rw [← res.map_comp, image.fac]
    have : Epi (res.map (factorThruImage φ) ≫ res.map (image.ι φ)) := h ▸ inferInstance
    have := epi_of_epi (res.map (factorThruImage φ)) (res.map (image.ι φ))
    exact isIso_of_mono_of_epi _
  refine ⟨?_, hι⟩
  have : IsIso (res.map (factorThruImage φ) ≫ res.map (image.ι φ)) := by
    rw [← res.map_comp, image.fac]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (res.map (image.ι φ))

/-- **The image of `φ` is simple.** -/
theorem simple_image_of_isIso_map (hne : ¬ IsZero (res.obj B))
    (hS : ∀ (K : C) (s : res.obj K ⟶ res.obj B) [Mono s], s ≠ 0 → Epi s)
    (hA : ∀ (K : C) (f : A ⟶ K) [Epi f], IsZero (res.obj K) → f = 0)
    (hB : ∀ (K : C) (f : K ⟶ B), IsZero (res.obj K) → f = 0) : Simple (image φ) := by
  obtain ⟨he, hι⟩ := isIso_map_image_parts (res := res) φ
  refine ⟨fun {K} k hk => ⟨fun _ h0 => ?_, fun hk0 => ?_⟩⟩
  · subst h0
    exact hne ((res.map_isZero (IsZero.of_epi_eq_zero (0 : K ⟶ image φ) rfl)).of_iso
      (asIso (res.map (image.ι φ))).symm)
  · have hs : res.map (k ≫ image.ι φ) ≠ 0 := fun h => hk0 <| by
      rw [← cancel_mono (image.ι φ), zero_comp]
      refine hB K _ ?_
      exact IsZero.of_mono_eq_zero (res.map (k ≫ image.ι φ)) h
    have : Epi (res.map k ≫ res.map (image.ι φ)) := by
      rw [← res.map_comp]
      exact hS K _ hs
    have : Epi (res.map k) := by
      have h2 : res.map k = (res.map k ≫ res.map (image.ι φ)) ≫ inv (res.map (image.ι φ)) := by
        simp
      rw [h2]
      infer_instance
    -- the cokernel of `k` has zero restriction, so `A` maps to it by zero
    have hq : res.map (cokernel.π k) = 0 := by
      rw [← cancel_epi (res.map k), comp_zero, ← res.map_comp, cokernel.condition, res.map_zero]
    have hzero : IsZero (res.obj (cokernel k)) :=
      IsZero.of_epi_eq_zero (res.map (cokernel.π k)) hq
    have h0 : cokernel.π k = 0 := by
      rw [← cancel_epi (factorThruImage φ), comp_zero]
      exact hA _ _ hzero
    have : Epi k := Preadditive.epi_of_isZero_cokernel k (IsZero.of_epi_eq_zero _ h0)
    exact isIso_of_mono_of_epi k

omit [res.PreservesEpimorphisms] in
/-- **The image of `φ` is the only simple object** with a map to `B` that is non-zero on the
piece. -/
theorem nonempty_iso_image_of_simple (M : C) [Simple M] [Simple (image φ)] (b : M ⟶ B)
    (hb : res.map b ≠ 0) : Nonempty (M ≅ image φ) := by
  obtain ⟨-, hι⟩ := isIso_map_image_parts (res := res) φ
  have hres : res.map (cokernel.π (image.ι φ)) = 0 := by
    rw [← cancel_epi (res.map (image.ι φ)), comp_zero, ← res.map_comp, cokernel.condition,
      res.map_zero]
  have hbπ : b ≫ cokernel.π (image.ι φ) = 0 := by
    by_contra hne
    have : Mono (b ≫ cokernel.π (image.ι φ)) := by
      rw [Preadditive.mono_iff_isZero_kernel]
      exact IsZero.of_mono_eq_zero _ (kernel_zero_of_nonzero_from_simple hne)
    have h0 : res.map (b ≫ cokernel.π (image.ι φ)) = 0 := by rw [res.map_comp, hres, comp_zero]
    exact hb ((IsZero.of_mono_eq_zero _ h0).eq_of_src _ _)
  obtain ⟨g, hg⟩ : ∃ g : M ⟶ image φ, g ≫ image.ι φ = b :=
    ⟨_, (KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (image.ι φ))) b hbπ).2⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    refine hb ?_
    rw [← hg, zero_comp, res.map_zero]
  have : Mono g := by
    rw [Preadditive.mono_iff_isZero_kernel]
    exact IsZero.of_mono_eq_zero _ (kernel_zero_of_nonzero_from_simple hg0)
  have : IsIso g := isIso_of_mono_of_nonzero hg0
  exact ⟨asIso g⟩

end CategoryTheory
