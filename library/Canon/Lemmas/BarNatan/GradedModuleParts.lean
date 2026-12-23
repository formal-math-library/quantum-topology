/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.FurtherTheory.DirectSumGrading

/-!
# Graded modules as collections of modules

## Main results

* `BarNatan.GradedModuleCatB.isCollection`: graded modules are the same as collections of modules,
  one for every degree.
-/

namespace BarNatan.GradedModuleCatB

open DirectSum

variable {R : Type} [CommRing R]

/-- **A graded module `BarNatan.GradedModuleCatB` is the same as a collection of modules**, one for
every degree: every collection is that of the parts of a graded module, and homomorphisms between
the parts of two graded modules, one for every degree, are given by exactly one linear map. -/
theorem isCollection :
    (∀ A : ℤ → ModuleCat.{0} R, ∃ G : GradedModuleCatB R, ∀ j, Nonempty (G.part j ≃ₗ[R] A j)) ∧
      ∀ (G G' : GradedModuleCatB R) (e : ∀ j, G.part j →ₗ[R] G'.part j),
        ∃! f : G.carrier →ₗ[R] G'.carrier, ∀ (j : ℤ) (x : G.part j), f x = e j x := by
  refine ⟨fun A => ⟨⟨ModuleCat.of R (⨁ j, A j), _, FurtherTheory.isInternal_range_lof fun j => A j⟩,
    fun j => ⟨(LinearEquiv.ofInjective _ (of_injective (β := fun j => A j) j)).symm⟩⟩,
    fun G G' e => ?_⟩
  have hlof (j : ℤ) (x : G.part j) :
      LinearEquiv.ofBijective (coeLinearMap G.part) G.isInternal (lof R ℤ _ j x) = x :=
    coeLinearMap_lof G.part j x
  refine ⟨toModule R ℤ _ (fun j => (G'.part j).subtype ∘ₗ e j) ∘ₗ
    (LinearEquiv.ofBijective (coeLinearMap G.part) G.isInternal).symm.toLinearMap, fun j x => ?_,
    fun f hf => ?_⟩
  · simp [(LinearEquiv.symm_apply_eq _).2 (hlof j x).symm]
  · rw [← LinearEquiv.comp_toLinearMap_symm_eq]
    refine linearMap_ext R fun j => LinearMap.ext fun x => ?_
    simpa [hlof] using hf j x

end BarNatan.GradedModuleCatB
