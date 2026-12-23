import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.TensorCat.Nilpotent
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Bimodules in a multitensor category

The monoidal category `BimodCatB A` of bimodules over an algebra `A` needs coequalizers in the
ambient category, preserved by the tensor product in each variable. A multitensor category
has them: it is abelian, and tensoring with an object that has a dual is a left adjoint.

* `TensorCat.IsMultitensor.hasCoequalizers`, `TensorCat.IsMultitensor.preservesColimits_tensorLeft`,
  `TensorCat.IsMultitensor.preservesColimits_tensorRight`: these facts.
* `TensorCat.IsSpecialFrobenius A`: the algebra `A` has a form and a central copairing, inverse
  to each other, the copairing splitting the multiplication.
* `TensorCat.HasSolvableAlgebra k C`: some special Frobenius algebra of `C` has a category of
  bimodules that is a cyclically nilpotent fusion category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

section Ambient

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A multitensor category has coequalizers. -/
theorem IsMultitensor.hasCoequalizers [IsMultitensor k C] : HasCoequalizers C :=
  letI := IsLocallyFinite.toAbelian k C
  inferInstance

variable {C}

/-- In a multitensor category tensoring on the left with a fixed object preserves colimits:
it is a left adjoint. -/
theorem IsMultitensor.preservesColimits_tensorLeft [IsMultitensor k C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  letI := IsMultitensor.rigidCategory k C
  (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits

/-- In a multitensor category tensoring on the right with a fixed object preserves colimits:
it is a left adjoint. -/
theorem IsMultitensor.preservesColimits_tensorRight [IsMultitensor k C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  letI := IsMultitensor.rigidCategory k C
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

end Ambient

/-- An algebra `A` of a monoidal category is a special Frobenius algebra when there are a form
`ε : A ⟶ 𝟙` and a copairing `b : 𝟙 ⟶ A ⊗ A` such that `(1 ⊗ ε) b = η = (ε ⊗ 1) b` (the pairing
`ε ∘ μ` and `b` are inverse to each other), `b` is central (`a b = b a`), and `μ b = η`: the
copairing splits the multiplication, so that `A` is separable. -/
def IsSpecialFrobenius {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] :
    Prop :=
  ∃ (ε : A ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ A ⊗ A),
    b ≫ A ◁ ε = η[A] ≫ (ρ_ A).inv ∧ b ≫ ε ▷ A = η[A] ≫ (λ_ A).inv ∧
      (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
        (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A ∧
      b ≫ μ[A] = η[A]

/-- A `k`-linear monoidal category `C` has a solvable algebra when its tensor product is
bilinear and right exact enough for bimodules to be tensored, and some special Frobenius
algebra `B` of `C` has a category of `B`-`B`-bimodules that is a cyclically nilpotent fusion
category. -/
def HasSolvableAlgebra (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ (_ : MonoidalPreadditive C) (_ : MonoidalLinear k C) (_ : HasCoequalizers C)
    (_ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)) (B : Mon C),
    IsSpecialFrobenius B.X ∧ IsFusion k (BimodCatB B) ∧ IsCyclicallyNilpotent k (BimodCatB B)

end TensorCat
