import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Quotients and torsion for a number

Let `N` be a number. Two classes of morphisms in an abelian category belong to it: the morphisms
`X ⟶ Y` that are the quotient `X ⟶ X / N`, and those that vanish on the elements of `X` that `N`
kills. An exact and faithful functor preserves and reflects both classes.

## Main definitions

* `CategoryTheory.Abelian.quotientMaps N`
* `CategoryTheory.Abelian.torsionMaps N`
-/

open CategoryTheory Limits

namespace CategoryTheory.Abelian

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (N : ℕ)

/-- The morphisms that are the quotient of their source by a number. -/
def quotientMaps : MorphismProperty A := fun X _ π ↦
  ∃ h : (N • 𝟙 X) ≫ π = 0, Nonempty (IsColimit (CokernelCofork.ofπ π h))

/-- The morphisms that vanish on the part of their source that a number kills. -/
def torsionMaps : MorphismProperty A := fun X _ π ↦
  ∀ ⦃Z : A⦄ (f : Z ⟶ X), N • f = 0 → f ≫ π = 0

instance : (quotientMaps N : MorphismProperty A).RespectsIso where
  precomp e he f := fun ⟨_, ⟨hf⟩⟩ ↦
    have := he
    ⟨_, ⟨CokernelCofork.isColimitOfIsColimitOfIff hf (N • 𝟙 _) (asIso e) fun W φ ↦ by
      rw [Preadditive.nsmul_comp, Preadditive.nsmul_comp, Category.id_comp, Category.id_comp,
        ← Preadditive.comp_nsmul, asIso_hom, Preadditive.IsIso.comp_left_eq_zero]⟩⟩
  postcomp e he f := fun ⟨_, ⟨hf⟩⟩ ↦
    have := he
    ⟨_, ⟨IsCokernel.cokernelIso _ _ hf (asIso e) rfl⟩⟩

instance : (torsionMaps N : MorphismProperty A).RespectsIso where
  precomp e _ f hf Z g hg := by
    rw [← Category.assoc]
    exact hf _ (by rw [← Preadditive.nsmul_comp, hg, zero_comp])
  postcomp e _ f hf Z g hg := by
    rw [← Category.assoc, hf g hg, zero_comp]

variable {N} (G : A ⥤ B) [G.Additive] [G.Faithful] {X Y : A} {π : X ⟶ Y}

/-- An exact and faithful functor preserves and reflects quotients by a number. -/
theorem quotientMaps_map_iff [PreservesFiniteColimits G] :
    quotientMaps N (G.map π) ↔ quotientMaps N π := by
  have h : N • 𝟙 (G.obj X) = G.map (N • 𝟙 X) := by rw [G.map_nsmul, G.map_id]
  have h' : G.map (N • 𝟙 X) ≫ G.map π = 0 ↔ (N • 𝟙 X) ≫ π = 0 := by
    rw [← G.map_comp, G.map_eq_zero_iff]
  have := reflectsColimit_of_reflectsIsomorphisms (parallelPair (N • 𝟙 X) 0) G
  rw [quotientMaps, h]
  exact ⟨fun ⟨w, ⟨hw⟩⟩ ↦ ⟨h'.1 w, ⟨isColimitOfReflects G
    ((CokernelCofork.isColimitMapCoconeEquiv _ G).symm hw)⟩⟩,
    fun ⟨w, ⟨hw⟩⟩ ↦ ⟨h'.2 w, ⟨CokernelCofork.mapIsColimit _ hw G⟩⟩⟩

/-- An exact and faithful functor preserves and reflects the morphisms that vanish on the part of
their source that a number kills. -/
theorem torsionMaps_map_iff [PreservesFiniteLimits G] :
    torsionMaps N (G.map π) ↔ torsionMaps N π := by
  refine ⟨fun h Z f hf ↦ G.map_injective ?_, fun h Z f hf ↦ ?_⟩
  · rw [G.map_comp, G.map_zero]
    exact h _ (by rw [← G.map_nsmul, hf, G.map_zero])
  · obtain ⟨l, rfl⟩ := KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _
      (kernelIsKernel (N • 𝟙 X)) G) f (by
        rw [G.map_nsmul, G.map_id, Preadditive.comp_nsmul, Category.comp_id, hf])
    have h' := h (kernel.ι (N • 𝟙 X)) (by
      rw [← Category.comp_id (kernel.ι _), ← Preadditive.comp_nsmul, kernel.condition])
    exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) ((G.map_comp _ _).symm.trans
      ((congrArg G.map h').trans (G.map_zero _ _)))).trans comp_zero)

end CategoryTheory.Abelian
