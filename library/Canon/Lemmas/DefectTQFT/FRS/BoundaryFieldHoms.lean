import Canon.DefectTQFT.FRS.BoundaryFields

/-!
# Boundary fields are morphisms of left modules

For a left module `M` of an algebra `A` and an object `U` the algebra acts on the first factor of
`M ⊗ U`.  The labels of boundary fields of type `U` are the morphisms of left modules from `M ⊗ U`.

## Main results

* `DefectTQFT.mem_boundaryFields_iff_exists_hom`
-/

universe w v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory
open scoped MonObj ModObj

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {A : C} [MonObj A]

/-- The left module `M ⊗ U`, with the algebra acting on the first factor. -/
abbrev tensorRightModule (M : Mod C A) (U : C) : Mod C A where
  X := M.X ⊗ U
  mod :=
    { smul := (α_ A M.X U).inv ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U
      one_smul := by
        have h : η[A] ▷ M.X ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) = (λ_ M.X).hom :=
          ModObj.one_smul (M := A) M.X
        change η[A] ▷ (M.X ⊗ U) ≫ (α_ A M.X U).inv ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U =
          (λ_ (M.X ⊗ U)).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
        monoidal
      mul_smul := by
        have h : μ[A] ▷ M.X ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) =
            (α_ A A M.X).hom ≫ A ◁ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ≫ γ[A, M.X] :=
          ModObj.mul_smul (M := A) M.X
        change μ[A] ▷ (M.X ⊗ U) ≫ (α_ A M.X U).inv ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U =
          (α_ A A (M.X ⊗ U)).hom ≫ A ◁ ((α_ A M.X U).inv ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U) ≫
            (α_ A M.X U).inv ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
        monoidal }

/-- **The boundary fields between `M` and `N` are the morphisms of left modules from `M ⊗ U` to
`N`.** -/
theorem mem_boundaryFields_iff_exists_hom {M N : Mod C A} {U : C} {ψ : M.X ⊗ U ⟶ N.X} :
    ψ ∈ boundaryFields k M N U ↔ ∃ f : tensorRightModule M U ⟶ N, f.hom = ψ := by
  constructor
  · intro h
    exact ⟨Mod.Hom.mk' (M := tensorRightModule M U) (N := N) ψ
      ((Category.assoc _ _ _).trans (h : A ◁ ψ ≫ _ = _).symm), rfl⟩
  · rintro ⟨f, rfl⟩
    exact f.isModHom.smul_hom.symm.trans (Category.assoc (α_ A M.X U).inv ((γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U) f.hom)

end DefectTQFT
