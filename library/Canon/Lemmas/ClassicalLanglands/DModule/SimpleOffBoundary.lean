/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleOnCover

/-!
# Simplicity from a cover off the boundary

A quasi-coherent D-module without non-zero maps from or to modules vanishing on an open `W` is
simple if `W` is covered by affine opens on which its sections are zero or simple, any two of
them where it is non-zero meeting where it is non-zero. This is the criterion for intermediate
extensions, `W` being the complement of the boundary, and for `W = ⊤` for connections.

## Main results

* `ClassicalLanglands.isSimpleDModule_of_cover`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **Simplicity from a cover of the complement of the boundary.** -/
theorem isSimpleDModule_of_cover {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) {W : X.left.Opens} {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hUW : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i)
    (hsimple : ∀ i, Nontrivial (sectionsModule X M (U i)) →
      IsSimpleModule (differentialOperatorsOn X (U i)) (sectionsModule X M (U i)))
    (hmeet : ∀ i j, Nontrivial (sectionsModule X M (U i)) →
      Nontrivial (sectionsModule X M (U j)) →
      ∃ V ≤ U i ⊓ U j, Nontrivial (sectionsModule X M V))
    (hne : ∃ i, Nontrivial (sectionsModule X M (U i)))
    (hedge : ∀ N, isQuasicoherentDModule X N → IsZeroOn N W →
      (∀ f : N ⟶ M, f = 0) ∧ ∀ g : M ⟶ N, g = 0) :
    IsSimpleDModule M := by
  refine ⟨hM, ⟨fun {K} f hf => ⟨?_, fun hne' => ?_⟩⟩⟩
  · intro _ h0
    subst h0
    obtain ⟨i, hi⟩ := hne
    obtain ⟨a, b, hab⟩ := exists_pair_ne (sectionsModule X M (U i))
    have hzero : 𝟙 (⟨M, hM⟩ : DModule X) = 0 := by
      rw [← IsIso.inv_hom_id (0 : K ⟶ _), comp_zero]
    exact hab <| congr(($hzero).hom.val.app (op (U i)) a).trans
      congr(($hzero).hom.val.app (op (U i)) b).symm
  · have : Mono f.hom := (isQuasicoherentDModule X).ι.map_mono f
    let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) W
    have : Mono (F.map f.hom) := F.map_mono f.hom
    by_cases hs : F.map f.hom = 0
    · refine absurd (ObjectProperty.hom_ext _ ?_) hne'
      exact (hedge K.obj K.property ((SheafOfModules.isZero_over_iff K.obj).1
        (IsZero.of_mono_eq_zero _ hs))).1 f.hom
    have : Epi (F.map f.hom) := epi_of_forall_isSimpleModule (F.map f.hom) K.property hM U hU hUW
      hcov hsimple hmeet hs
    have : Epi (F.map (cokernel.π f.hom)) := F.map_epi _
    have hπ : F.map (cokernel.π f.hom) = 0 := by
      rw [← cancel_epi (F.map f.hom), ← F.map_comp, cokernel.condition, F.map_zero, comp_zero]
    have hπ0 : cokernel.π f.hom = 0 :=
      (hedge _ (isQuasicoherentDModule_cokernel f.hom K.property hM)
        ((SheafOfModules.isZero_over_iff _).1 (IsZero.of_epi_eq_zero _ hπ))).2 _
    have : Epi f.hom := Preadditive.epi_of_cancel_zero _ fun g hg => by
      rw [← cokernel.π_desc f.hom g hg, hπ0, zero_comp]
    have : IsIso ((isQuasicoherentDModule X).ι.map f) := isIso_of_mono_of_epi f.hom
    exact isIso_of_reflects_iso f (isQuasicoherentDModule X).ι

end ClassicalLanglands

end
