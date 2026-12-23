import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Central endomorphisms of the unit

An isolated vertex may change the region in which it lies without changing values of graphs in
discs when every endomorphism of the unit acts on each object in the same way from both sides.
This holds when these endomorphisms are scalars.

## Main definitions and results

* `BordismPresentation.StringNets.IsUnitCentral`: the property.
* `BordismPresentation.StringNets.isUnitCentral_of_surjective`: it holds when the endomorphisms
  of the unit are scalars.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory

universe w v u

/-- An endomorphism of the unit acts on every object in the same way from the left and from the
right. -/
def IsUnitCentral (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  ∀ (f : 𝟙_ C ⟶ 𝟙_ C) (X : C),
    (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom

/-- Scalar endomorphisms of the unit are central. -/
theorem isUnitCentral_of_surjective (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : Function.Surjective (algebraMap k (End (𝟙_ C)))) : IsUnitCentral C := by
  intro f X
  obtain ⟨a, rfl⟩ := h f
  have e : (algebraMap k (End (𝟙_ C)) a : 𝟙_ C ⟶ 𝟙_ C) = a • 𝟙 (𝟙_ C) :=
    Algebra.algebraMap_eq_smul_one a
  simp [e, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

end BordismPresentation.StringNets
