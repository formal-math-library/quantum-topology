/-
Morphisms between objects in one degree of a derived category.
-/
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Morphisms between objects concentrated in degree zero

There are no morphisms from an object of an abelian category to a negative shift of another, those
to the other itself are the morphisms of the abelian category, and the connecting morphism of a
short exact sequence vanishes only if the sequence splits.

## Main results

* `DerivedCategory.single_hom_shift_eq_zero`
* `DerivedCategory.single_hom_eq_zero`, `DerivedCategory.isIso_of_single_end`
* `CategoryTheory.ShortComplex.ShortExact.nonempty_splitting_of_singleδ_eq_zero`
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

/-- No morphisms go to a negative shift. -/
theorem single_hom_shift_eq_zero {M N : C} {k : ℤ} (hk : k < 0)
    (f : (singleFunctor C 0).obj N ⟶ ((singleFunctor C 0).obj M)⟦k⟧) : f = 0 := by
  have : TStructure.t.IsGE (((singleFunctor C 0).obj M)⟦k⟧) (-k) :=
    TStructure.t.isGE_shift _ 0 k (-k) (by omega)
  exact TStructure.t.zero f 0 (-k) (by omega)

/-- Morphisms in degree zero vanish if those of the abelian category do. -/
theorem single_hom_eq_zero {M N : C} (h : ∀ g : N ⟶ M, g = 0)
    (f : (singleFunctor C 0).obj N ⟶ (singleFunctor C 0).obj M) : f = 0 := by
  obtain ⟨g, rfl⟩ := (singleFunctor C 0).map_surjective f
  rw [h g, Functor.map_zero]

/-- Nonzero endomorphisms in degree zero are invertible if those of the abelian category are. -/
theorem isIso_of_single_end {N : C} (h : ∀ g : N ⟶ N, g ≠ 0 → IsIso g)
    (f : (singleFunctor C 0).obj N ⟶ (singleFunctor C 0).obj N) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨g, rfl⟩ := (singleFunctor C 0).map_surjective f
  have := h g fun hg => hf (by rw [hg, Functor.map_zero])
  infer_instance

end DerivedCategory

/-- If the connecting morphism vanishes the sequence splits. -/
theorem CategoryTheory.ShortComplex.ShortExact.nonempty_splitting_of_singleδ_eq_zero
    {S : ShortComplex C} (hS : S.ShortExact) (h : hS.singleδ = 0) : Nonempty S.Splitting := by
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished
    (𝟙 ((singleFunctor C 0).obj S.X₃)) ((id_comp _).trans h)
  obtain ⟨g, rfl⟩ := (singleFunctor C 0).map_surjective s
  have := hS.mono_f
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact g
    ((singleFunctor C 0).map_injective (by
      rw [Functor.map_comp, Functor.map_id]; exact hs.symm)) inferInstance⟩
