import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra

universe v₁ u₁

namespace CategoryTheory.RightMod

open MonoidalCategory Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- In an abelian monoidal category `C`, the tensor product `M ⊗_A N` of a right `A`-module
`(M, p)` and a left `A`-module `(N, q)` is the cokernel of the difference
`p ⊗ 1_N - (1_M ⊗ q) ∘ α` of the two maps `(M ⊗ A) ⊗ N → M ⊗ N`. More precisely, some
isomorphism `M ⊗_A N ≅ coker(p ⊗ 1_N - (1_M ⊗ q) ∘ α)` takes the projection
`M ⊗ N → M ⊗_A N` of the coequalizer to the projection of the cokernel.
Catalogue: qt-def-tensor-product-over-an-algebra. -/
theorem relTensor_iso_cokernel [Abelian C] (M : RightMod C A) (N : Mod C A) :
    ∃ e : M.relTensor N ≅
        cokernel (M.act ▷ N.X - (α_ M.X A N.X).hom ≫ M.X ◁ ModObj.smul (M := A) (X := N.X)),
      coequalizer.π (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ ModObj.smul (M := A) (X := N.X)) ≫
          e.hom =
        cokernel.π (M.act ▷ N.X - (α_ M.X A N.X).hom ≫ M.X ◁ ModObj.smul (M := A) (X := N.X)) := by
  have key : ∀ {X Y : C} (f g : X ⟶ Y), ∃ e : coequalizer f g ≅ cokernel (f - g),
      coequalizer.π f g ≫ e.hom = cokernel.π (f - g) := by
    intro X Y f g
    have w : f ≫ cokernel.π (f - g) = g ≫ cokernel.π (f - g) := by
      rw [← sub_eq_zero, ← Preadditive.sub_comp, cokernel.condition]
    have w' : (f - g) ≫ coequalizer.π f g = 0 := by
      rw [Preadditive.sub_comp, coequalizer.condition, sub_self]
    refine ⟨{ hom := coequalizer.desc _ w
              inv := cokernel.desc _ _ w'
              hom_inv_id := ?_
              inv_hom_id := ?_ }, coequalizer.π_desc _ _⟩
    · apply coequalizer.hom_ext
      simp only [coequalizer.π_desc_assoc, cokernel.π_desc, Category.comp_id]
    · apply coequalizer.hom_ext
      simp only [cokernel.π_desc_assoc, coequalizer.π_desc, Category.comp_id]
  exact key _ _

end CategoryTheory.RightMod
