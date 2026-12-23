import Canon.Lemmas.Bimod.Free
import Canon.TensorCat.SeparableAlgebra

/-!
# Bimodules over separable algebras are retracts of free bimodules

Let `A`, `B` be separable algebras of a monoidal category and `M` an `A`-`B`-bimodule. With
`p = η ≫ s` the image of the unit of `A` under a bimodule section `s` of its multiplication,
and `q` that of `B`, the morphism `m ↦ p' ⊗ (p'' · m · q') ⊗ q''` is a morphism of bimodules
from `M` to the free bimodule `A ⊗ (M ⊗ B)` and a section of the action map
`a ⊗ m ⊗ b ↦ a · m · b`.

* `TensorCat.unit_comp_section_mul_right`, `TensorCat.unit_comp_section_mul_left`: the element
  `p` is central.
* `TensorCat.Bimod.exists_section_actLeft`, `TensorCat.Bimod.exists_section_actRight`: the left
  and the right action map of a bimodule over separable algebras have linear sections.
* `TensorCat.Bimod.exists_retract_free`: `M` is a retract of the free bimodule on its
  underlying object.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The image `p = η ≫ s` of the unit under a section `s` of the multiplication that is a
morphism of bimodules is central: `p' ⊗ p'' a = s a`. -/
theorem unit_comp_section_mul_right {A : C} [MonObj A] {s : A ⟶ A ⊗ A}
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    (λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = s := by
  rw [comp_whiskerRight, Category.assoc, hr, one_mul_assoc, Iso.inv_hom_id_assoc]

/-- The image `p = η ≫ s` of the unit under a section `s` of the multiplication that is a
morphism of bimodules is central: `a p' ⊗ p'' = s a`. -/
theorem unit_comp_section_mul_left {A : C} [MonObj A] {s : A ⟶ A ⊗ A}
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = s := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, mul_one_assoc,
    Iso.inv_hom_id_assoc]

/-- A separable algebra `A` acting on the left of a bimodule `M`: the action map
`A ⊗ M ⟶ M` has a section that commutes with the left action of `A` on the first factor and
with the right action on `M`. -/
theorem Bimod.exists_section_actLeft {A B : Mon C} (hA : IsSeparableAlgebra A.X)
    (M : Bimod A B) :
    ∃ i : M.X ⟶ A.X ⊗ M.X, i ≫ M.actLeft = 𝟙 M.X ∧
      M.actLeft ≫ i = A.X ◁ i ≫ (α_ A.X A.X M.X).inv ≫ μ[A.X] ▷ M.X ∧
      M.actRight ≫ i = i ▷ B.X ≫ (α_ A.X M.X B.X).hom ≫ A.X ◁ M.actRight := by
  obtain ⟨s, hs, hl, hr⟩ := hA
  have hM : A.X ◁ M.actLeft ≫ M.actLeft = (α_ A.X A.X M.X).inv ≫ μ[A.X] ▷ M.X ≫ M.actLeft := by
    rw [M.left_assoc, Iso.inv_hom_id_assoc]
  refine ⟨(λ_ M.X).inv ≫ (η[A.X] ≫ s) ▷ M.X ≫ (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft,
    ?_, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← M.left_assoc, ← comp_whiskerRight_assoc, Category.assoc, hs, Category.comp_id,
      M.one_actLeft, Iso.inv_hom_id]
  · trans s ▷ M.X ≫ (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft
    · rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hM]
      conv_rhs => rw [← unit_comp_section_mul_right hr]
      monoidal
    · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
      conv_lhs => rw [← unit_comp_section_mul_left hl]
      monoidal
  · rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      M.middle_assoc]
    monoidal

/-- A separable algebra `B` acting on the right of a bimodule `M`: the action map
`M ⊗ B ⟶ M` has a section that commutes with the right action of `B` on the last factor. -/
theorem Bimod.exists_section_actRight {A B : Mon C} (hB : IsSeparableAlgebra B.X)
    (M : Bimod A B) :
    ∃ i : M.X ⟶ M.X ⊗ B.X, i ≫ M.actRight = 𝟙 M.X ∧
      M.actRight ≫ i = i ▷ B.X ≫ (α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X] := by
  obtain ⟨t, ht, hl, hr⟩ := hB
  have hM : M.actRight ▷ B.X ≫ M.actRight =
      (α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X] ≫ M.actRight := by
    rw [M.right_assoc, Iso.hom_inv_id_assoc]
  refine ⟨(ρ_ M.X).inv ≫ M.X ◁ (η[B.X] ≫ t) ≫ (α_ M.X B.X B.X).inv ≫ M.actRight ▷ B.X,
    ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← M.right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ht,
      Category.comp_id, M.actRight_one, Iso.inv_hom_id]
  · trans M.X ◁ t ≫ (α_ M.X B.X B.X).inv ≫ M.actRight ▷ B.X
    · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight, hM]
      conv_rhs => rw [← unit_comp_section_mul_left hl]
      monoidal
    · simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange]
      conv_lhs => rw [← unit_comp_section_mul_right hr]
      monoidal

/-- **Bimodules over separable algebras are retracts of free bimodules.**  The action
map `A ⊗ (M ⊗ B) ⟶ M` of an `A`-`B`-bimodule `M` has a section that is a morphism of bimodules
when `A` and `B` are separable. -/
theorem Bimod.exists_retract_free {A B : Mon C} (hA : IsSeparableAlgebra A.X)
    (hB : IsSeparableAlgebra B.X) (M : Bimod A B) :
    ∃ (i : M ⟶ Bimod.free A B M.X) (r : Bimod.free A B M.X ⟶ M), i ≫ r = 𝟙 M := by
  obtain ⟨iL, h1, h2, h3⟩ := Bimod.exists_section_actLeft hA M
  obtain ⟨iR, k1, k2⟩ := Bimod.exists_section_actRight hB M
  refine ⟨⟨iL ≫ A.X ◁ iR, ?_, ?_⟩, Bimod.freeLift (𝟙 M.X), ?_⟩
  · change M.actLeft ≫ iL ≫ A.X ◁ iR = A.X ◁ (iL ≫ A.X ◁ iR) ≫
      (α_ A.X A.X (M.X ⊗ B.X)).inv ≫ μ[A.X] ▷ (M.X ⊗ B.X)
    rw [reassoc_of% h2, ← whisker_exchange, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc]
  · change M.actRight ≫ iL ≫ A.X ◁ iR = (iL ≫ A.X ◁ iR) ▷ B.X ≫
      (α_ A.X (M.X ⊗ B.X) B.X).hom ≫ A.X ◁ ((α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X])
    rw [reassoc_of% h3, ← MonoidalCategory.whiskerLeft_comp, k2, comp_whiskerRight,
      Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  · ext
    change (iL ≫ A.X ◁ iR) ≫ A.X ◁ (𝟙 M.X ▷ B.X ≫ M.actRight) ≫ M.actLeft = 𝟙 M.X
    rw [id_whiskerRight, Category.id_comp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, k1, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, h1]

end TensorCat
