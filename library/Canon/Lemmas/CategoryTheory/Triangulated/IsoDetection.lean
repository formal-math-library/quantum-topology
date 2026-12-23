import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Isomorphisms detected by a family of objects

In a pretriangulated category a morphism is invertible if composition with it is bijective on the
morphisms out of a family of objects that is closed under desuspension and suspension and detects
zero objects: its cone then receives no nonzero morphism from the family.

## Main results

* `CategoryTheory.Triangulated.isIso_of_bijective_of_detects`
-/

namespace CategoryTheory.Triangulated

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Isomorphisms are detected by a family detecting zero objects.** If the family `G` is closed
under shifts up to isomorphism, detects zero objects and composition with `f` is bijective on
morphisms out of its members, then `f` is invertible. -/
theorem isIso_of_bijective_of_detects {ι : Type*} (G : ι → C)
    (hshift : ∀ (i : ι) (n : ℤ), ∃ j, Nonempty (G j ≅ (G i)⟦n⟧))
    (hdet : ∀ Z : C, (∀ (i : ι) (φ : G i ⟶ Z), φ = 0) → IsZero Z)
    {X Y : C} (f : X ⟶ Y) (hf : ∀ i, Function.Bijective fun γ : G i ⟶ X => γ ≫ f) : IsIso f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hdet Z fun i φ => ?_)
  have hδ : φ ≫ δ = 0 := by
    obtain ⟨j, ⟨e⟩⟩ := hshift i (-1)
    let s : (G i)⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ G i :=
      (shiftFunctorCompIsoId C (-1 : ℤ) 1 (neg_add_cancel 1)).app (G i)
    obtain ⟨ψ, hψ⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (s.hom ≫ φ ≫ δ)
    have h₀ : δ ≫ (shiftFunctor C (1 : ℤ)).map f = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have hψf : ψ ≫ f = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, hψ, Category.assoc, Category.assoc, h₀, comp_zero, comp_zero,
        Functor.map_zero])
    have hψ₀ : e.hom ≫ ψ = 0 := (hf j).1 (show (e.hom ≫ ψ) ≫ f = 0 ≫ f by
      rw [Category.assoc, hψf, comp_zero, zero_comp])
    have : ψ = 0 := by rw [← cancel_epi e.hom, hψ₀, comp_zero]
    rw [this, Functor.map_zero] at hψ
    rw [← cancel_epi s.hom, ← hψ, comp_zero]
  obtain ⟨γ, rfl⟩ := Triangle.coyoneda_exact₃ _ hT φ hδ
  obtain ⟨α, rfl⟩ := (hf i).2 γ
  have h₁ : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  exact (Category.assoc α f g).trans ((congrArg (fun t => α ≫ t) h₁).trans comp_zero)

end CategoryTheory.Triangulated
