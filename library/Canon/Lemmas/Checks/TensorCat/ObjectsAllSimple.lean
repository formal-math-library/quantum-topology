/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.TensorCat.SemisimpleSpherical

/-!
# Categories in which every object is simple

A linear category all of whose objects are simple, in the sense `CategoryTheory.IsSimpleObject`
of spherical categories, has no sum of two objects and no kernel of an identity.  The category
`TensorCat.Pointed c` of an abelian group over a field is of this kind, and it is semisimple
spherical for the pivotal structure of a character with values `±1`.  So a category can satisfy
`CategoryTheory.IsSemisimpleSpherical` without having direct sums or kernels.

## Main results

* `Checks.isEmpty_of_hasBinaryBiproducts`, `Checks.isEmpty_of_hasKernels`: the general statements.
* `Checks.not_hasBinaryBiproducts_pointed`, `Checks.not_hasKernels_pointed`: the pointed category.
-/

open CategoryTheory Limits TensorCat

universe w v u

namespace Checks

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A linear category with sums of two objects, all of whose objects are simple, has no
objects. -/
theorem isEmpty_of_hasBinaryBiproducts (h : ∀ X : C, IsSimpleObject k X)
    [HasBinaryBiproducts C] : IsEmpty C := by
  refine ⟨fun X => ?_⟩
  have h0 : 𝟙 X ≠ 0 := id_ne_zero_of_bijective_algebraMap (h X)
  obtain ⟨a, ha⟩ := exists_smul_id_eq (h (X ⊞ X)) (biprod.fst ≫ biprod.inl)
  have h1 := congrArg (fun f => biprod.inr ≫ f ≫ biprod.snd) ha
  have h2 := congrArg (fun f => biprod.inl ≫ f ≫ biprod.fst) ha
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc,
    biprod.inr_snd, biprod.inl_fst, biprod.inl_snd, biprod.inl_fst_assoc, comp_zero] at h1 h2
  rcases smul_eq_zero.1 h1 with rfl | h3
  · rw [zero_smul] at h2
    exact h0 h2.symm
  · exact h0 h3

/-- A linear category with kernels, all of whose objects are simple, has no objects. -/
theorem isEmpty_of_hasKernels (h : ∀ X : C, IsSimpleObject k X) [HasKernels C] : IsEmpty C := by
  refine ⟨fun X => id_ne_zero_of_bijective_algebraMap (h (kernel (𝟙 X)))
    ((cancel_mono (kernel.ι (𝟙 X))).1 ?_)⟩
  rw [Category.id_comp, zero_comp, ← Category.comp_id (kernel.ι (𝟙 X)), kernel.condition]

end General

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)

/-- The pointed category of an abelian group over a field does not have sums of two objects. -/
theorem not_hasBinaryBiproducts_pointed : ¬ HasBinaryBiproducts (Pointed c) := fun _ =>
  (isEmpty_of_hasBinaryBiproducts k fun x : Pointed c => x.bijective_algebraMap_end).false ⟨0⟩

/-- The pointed category of an abelian group over a field does not have kernels. -/
theorem not_hasKernels_pointed : ¬ HasKernels (Pointed c) := fun _ =>
  (isEmpty_of_hasKernels k fun x : Pointed c => x.bijective_algebraMap_end).false ⟨0⟩

end Pointed

end Checks
