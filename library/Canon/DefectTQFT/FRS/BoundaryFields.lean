import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Spaces of field labels

For an algebra `A` in a linear monoidal category a boundary field between the boundary conditions
`M` and `N`, two left `A`-modules, is a morphism of left modules `M ⊗ U ⟶ N`, and in a braided
category a bulk field is a morphism of bimodules `U ⊗⁺ A ⊗⁻ V ⟶ A`.

## Main definitions

* `DefectTQFT.boundaryFields k M N U`: the morphisms of left modules `M ⊗ U ⟶ N`.
* `DefectTQFT.bulkFields k A U V`: the morphisms of bimodules `U ⊗⁺ A ⊗⁻ V ⟶ A`.
-/

universe w v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory
open scoped MonObj ModObj

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]

/-- The labels of boundary fields of type `U` between the left modules `M`, incoming, and `N`,
outgoing: the morphisms `M ⊗ U ⟶ N` that commute with the left action of the algebra, which acts
on the first factor of `M ⊗ U`.

See more: ffrs-tft-construction-rcft p.52 ; ffrs-tft-construction-rcft p.51
Convention: stated for a monoid object of any linear monoidal category, the source's being a special symmetric Frobenius algebra in a modular category; the object `U` need not be simple. -/
def boundaryFields {A : C} [MonObj A] (M N : Mod C A) (U : C) : Submodule k (M.X ⊗ U ⟶ N.X) where
  carrier := {ψ | A ◁ ψ ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) =
    (α_ A M.X U).inv ≫ (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ▷ U ≫ ψ}
  zero_mem' := by simp
  add_mem' hf hg := by simp only [Set.mem_ofPred] at *; simp [hf, hg]
  smul_mem' r f hf := by simp only [Set.mem_ofPred] at *; simp [hf]

/-- The labels of bulk fields of type `(U, V)`: the morphisms of bimodules `U ⊗⁺ A ⊗⁻ V ⟶ A`,
the left action crossing `U` by `c_{U,A}⁻¹` and the right one crossing `V` by `c_{A,V}⁻¹`.

See more: ffrs-tft-construction-rcft p.52 ; ffrs-tft-construction-rcft p.51
Convention: stated for a monoid object of any linear braided category and any two objects; the source takes simple ones. -/
def bulkFields [BraidedCategory C] (A : C) [MonObj A] (U V : C) :
    Submodule k ((U ⊗ A) ⊗ V ⟶ A) :=
  ((BimoduleStructure.self A).induce false true U V).homSubmodule k (BimoduleStructure.self A)

end DefectTQFT
