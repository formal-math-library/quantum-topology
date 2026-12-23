import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The regular one-sided modules of an algebra

An algebra `A` of a monoidal category is a right module and a left module over itself. In
Mathlib's bicategory of algebras and bimodules these are morphisms between `A` and the trivial
algebra:

* `Bimod.rightRegular A : Bimod (Mon.trivial C) A` and
  `Bimod.leftRegular A : Bimod A (Mon.trivial C)`;
* `Bimod.regularTensor A`: their composite `A ⊗ A`, an `A`-`A`-bimodule, the tensor product
  of the left and the right regular module over the trivial algebra;
* `Bimod.regularProj A : Bimod.regularTensor A ⟶ Bimod.regular A`: the multiplication of `A`;
* `Bimod.regularSection σ hl hr`: a section `σ` of the multiplication that commutes with both
  actions of `A`, as a morphism of bimodules `Bimod.regular A ⟶ Bimod.regularTensor A`, with
  `Bimod.regularSection_regularProj`: it is a section of `Bimod.regularProj A`.

So for a separable algebra `A` the identity of `A` in the bicategory of bimodules is a retract
of the composite of the two regular modules.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : Mon C)

/-- An algebra `A` as a right module over itself: a bimodule over the trivial algebra and
`A`. -/
@[simps]
def rightRegular : Bimod (Mon.trivial C) A where
  X := A.X
  actLeft := (λ_ A.X).hom
  actRight := μ
  one_actLeft := by
    change (𝟙 (𝟙_ C)) ▷ A.X ≫ (λ_ A.X).hom = (λ_ A.X).hom
    simp
  left_assoc := by
    change (λ_ (𝟙_ C)).hom ▷ A.X ≫ (λ_ A.X).hom =
      (α_ (𝟙_ C) (𝟙_ C) A.X).hom ≫ 𝟙_ C ◁ (λ_ A.X).hom ≫ (λ_ A.X).hom
    monoidal
  actRight_one := by simp
  right_assoc := by simp
  middle_assoc := by
    change (λ_ A.X).hom ▷ A.X ≫ μ = (α_ (𝟙_ C) A.X A.X).hom ≫ 𝟙_ C ◁ μ ≫ (λ_ A.X).hom
    monoidal

/-- An algebra `A` as a left module over itself: a bimodule over `A` and the trivial
algebra. -/
@[simps]
def leftRegular : Bimod A (Mon.trivial C) where
  X := A.X
  actLeft := μ
  actRight := (ρ_ A.X).hom
  one_actLeft := by simp
  left_assoc := by simp
  actRight_one := by
    change A.X ◁ (𝟙 (𝟙_ C)) ≫ (ρ_ A.X).hom = (ρ_ A.X).hom
    simp
  right_assoc := by
    change A.X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ A.X).hom =
      (α_ A.X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ A.X).hom ▷ 𝟙_ C ≫ (ρ_ A.X).hom
    monoidal
  middle_assoc := by
    change μ ▷ 𝟙_ C ≫ (ρ_ A.X).hom = (α_ A.X A.X (𝟙_ C)).hom ≫ A.X ◁ (ρ_ A.X).hom ≫ μ
    monoidal

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product over the trivial algebra of the two regular one-sided modules of `A`:
the bimodule `A ⊗ A`. -/
noncomputable abbrev regularTensor : Bimod A A := (leftRegular A).tensorBimod (rightRegular A)

/-- The projection from `A ⊗ A` to the tensor product over the trivial algebra of the two
regular one-sided modules. -/
noncomputable def regularπ : A.X ⊗ A.X ⟶ (regularTensor A).X :=
  coequalizer.π ((leftRegular A).actRight ▷ (rightRegular A).X)
    ((α_ (leftRegular A).X (Mon.trivial C).X (rightRegular A).X).hom ≫
      (leftRegular A).X ◁ (rightRegular A).actLeft)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
theorem regular_condition :
    (leftRegular A).actRight ▷ (rightRegular A).X ≫ μ[A.X] =
      ((α_ _ _ _).hom ≫ (leftRegular A).X ◁ (rightRegular A).actLeft) ≫ μ[A.X] := by
  change (ρ_ A.X).hom ▷ A.X ≫ μ = ((α_ A.X (𝟙_ C) A.X).hom ≫ A.X ◁ (λ_ A.X).hom) ≫ μ
  monoidal

/-- The multiplication of `A`, on the tensor product over the trivial algebra of the two
regular one-sided modules. -/
noncomputable def regularDesc : (regularTensor A).X ⟶ A.X :=
  coequalizer.desc μ[A.X] (regular_condition A)

@[reassoc (attr := simp)]
theorem regularπ_regularDesc : regularπ A ≫ regularDesc A = μ[A.X] :=
  coequalizer.π_desc _ _

instance epi_whiskerLeft_regularπ : Epi (A.X ◁ regularπ A) :=
  map_π_epi (tensorLeft A.X) ((leftRegular A).actRight ▷ (rightRegular A).X)
    ((α_ (leftRegular A).X (Mon.trivial C).X (rightRegular A).X).hom ≫
      (leftRegular A).X ◁ (rightRegular A).actLeft)

instance epi_regularπ_whiskerRight : Epi (regularπ A ▷ A.X) :=
  map_π_epi (tensorRight A.X) ((leftRegular A).actRight ▷ (rightRegular A).X)
    ((α_ (leftRegular A).X (Mon.trivial C).X (rightRegular A).X).hom ≫
      (leftRegular A).X ◁ (rightRegular A).actLeft)

@[reassoc]
theorem whiskerLeft_regularπ_actLeft :
    A.X ◁ regularπ A ≫ (regularTensor A).actLeft =
      (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X ≫ regularπ A :=
  TensorBimod.whiskerLeft_π_actLeft (leftRegular A) (rightRegular A)

@[reassoc]
theorem regularπ_whiskerRight_actRight :
    regularπ A ▷ A.X ≫ (regularTensor A).actRight =
      (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ regularπ A :=
  TensorBimod.π_tensor_id_actRight (leftRegular A) (rightRegular A)

/-- The multiplication of `A`, as a morphism of bimodules from the tensor product over the
trivial algebra of the two regular one-sided modules to the regular bimodule. -/
noncomputable def regularProj : regularTensor A ⟶ regular A where
  hom := regularDesc A
  left_act_hom := by
    change (regularTensor A).actLeft ≫ regularDesc A = A.X ◁ regularDesc A ≫ μ[A.X]
    rw [← cancel_epi (A.X ◁ regularπ A), whiskerLeft_regularπ_actLeft_assoc,
      regularπ_regularDesc, ← whiskerLeft_comp_assoc, regularπ_regularDesc, MonObj.mul_assoc,
      Iso.inv_hom_id_assoc]
  right_act_hom := by
    change (regularTensor A).actRight ≫ regularDesc A = regularDesc A ▷ A.X ≫ μ[A.X]
    rw [← cancel_epi (regularπ A ▷ A.X), regularπ_whiskerRight_actRight_assoc,
      regularπ_regularDesc, ← comp_whiskerRight_assoc, regularπ_regularDesc, MonObj.mul_assoc]

variable {A}

/-- A section of the multiplication of `A` that commutes with the left and the right action of
`A`, as a morphism of bimodules from the regular bimodule to the tensor product over the
trivial algebra of the two regular one-sided modules. -/
noncomputable def regularSection (σ : A.X ⟶ A.X ⊗ A.X)
    (hl : A.X ◁ σ ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X = μ[A.X] ≫ σ)
    (hr : σ ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] = μ[A.X] ≫ σ) :
    regular A ⟶ regularTensor A where
  hom := σ ≫ regularπ A
  left_act_hom := by
    change μ[A.X] ≫ σ ≫ regularπ A = A.X ◁ (σ ≫ regularπ A) ≫ (regularTensor A).actLeft
    rw [whiskerLeft_comp, Category.assoc, whiskerLeft_regularπ_actLeft, ← reassoc_of% hl]
  right_act_hom := by
    change μ[A.X] ≫ σ ≫ regularπ A = (σ ≫ regularπ A) ▷ A.X ≫ (regularTensor A).actRight
    rw [comp_whiskerRight, Category.assoc, regularπ_whiskerRight_actRight, ← reassoc_of% hr]

theorem regularSection_regularProj (σ : A.X ⟶ A.X ⊗ A.X)
    (hl : A.X ◁ σ ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X = μ[A.X] ≫ σ)
    (hr : σ ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] = μ[A.X] ≫ σ)
    (hσ : σ ≫ μ[A.X] = 𝟙 A.X) : regularSection σ hl hr ≫ regularProj A = 𝟙 (regular A) := by
  ext
  change (σ ≫ regularπ A) ≫ regularDesc A = 𝟙 A.X
  rw [Category.assoc, regularπ_regularDesc, hσ]

end Bimod
