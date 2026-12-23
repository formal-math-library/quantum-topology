import Canon.CategoryTheory.Monoidal.Frobenius

/-!
# Frobenius objects from the Frobenius relation

An object with a unit, a multiplication, a comultiplication and a counit that satisfy the unit and
counit laws and the Frobenius relation is a Frobenius object: associativity and coassociativity
follow, since multiplication and comultiplication are determined by the pairing and the copairing.

## Main results

* `CategoryTheory.FrobeniusObj.existsUnique_of_relation`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.FrobeniusObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {η : 𝟙_ C ⟶ X} {μ : X ⊗ X ⟶ X}
  {δ : X ⟶ X ⊗ X} {ε : X ⟶ 𝟙_ C}

section Comul

variable (one_mul : η ▷ X ≫ μ = (λ_ X).hom) (mul_one : X ◁ η ≫ μ = (ρ_ X).hom)
  (h : μ ≫ δ = δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ) (h' : μ ≫ δ = X ◁ δ ≫ (α_ X X X).inv ≫ μ ▷ X)

include one_mul h in
/-- The comultiplication from the copairing, on the left. -/
theorem comul_eq_copairing_left :
    δ = (λ_ X).inv ≫ (η ≫ δ) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ := by
  rw [comp_whiskerRight, Category.assoc, ← h, ← Category.assoc (η ▷ X), one_mul,
    Iso.inv_hom_id_assoc]

include mul_one h' in
/-- The comultiplication from the copairing, on the right. -/
theorem comul_eq_copairing_right :
    δ = (ρ_ X).inv ≫ X ◁ (η ≫ δ) ≫ (α_ X X X).inv ≫ μ ▷ X := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h', ← Category.assoc (X ◁ η), mul_one,
    Iso.inv_hom_id_assoc]

include one_mul mul_one h h' in
/-- The comultiplication may be applied to either leg of the copairing. -/
theorem copairing_comul :
    (η ≫ δ) ≫ δ ▷ X ≫ (α_ X X X).hom = (η ≫ δ) ≫ X ◁ δ := by
  set γ := η ≫ δ with hγ
  have e₁ : δ = (λ_ X).inv ≫ γ ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ := comul_eq_copairing_left one_mul h
  have e₂ : δ = (ρ_ X).inv ≫ X ◁ γ ≫ (α_ X X X).inv ≫ μ ▷ X := comul_eq_copairing_right mul_one h'
  calc γ ≫ δ ▷ X ≫ (α_ X X X).hom
      = γ ≫ ((λ_ X).inv ≫ γ ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ) ▷ X ≫ (α_ X X X).hom := by rw [← e₁]
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ γ ≫ γ ▷ (X ⊗ X)) ⊗≫ X ◁ μ ▷ X := by monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (γ ▷ 𝟙_ C ≫ (X ⊗ X) ◁ γ) ⊗≫ X ◁ μ ▷ X := by rw [whisker_exchange]
    _ = γ ≫ X ◁ ((ρ_ X).inv ≫ X ◁ γ ≫ (α_ X X X).inv ≫ μ ▷ X) := by monoidal
    _ = γ ≫ X ◁ δ := by rw [← e₂]

include one_mul mul_one h h' in
/-- Coassociativity follows from the Frobenius relation. -/
theorem comul_assoc_of_relation : δ ≫ X ◁ δ = δ ≫ δ ▷ X ≫ (α_ X X X).hom := by
  have e : δ = (λ_ X).inv ≫ (η ≫ δ) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ :=
    comul_eq_copairing_left one_mul h
  calc δ ≫ X ◁ δ = ((λ_ X).inv ≫ (η ≫ δ) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ) ≫ X ◁ δ := by rw [← e]
    _ = (λ_ X).inv ≫ (η ≫ δ) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ ≫ δ) := by monoidal
    _ = (λ_ X).inv ≫ ((η ≫ δ) ≫ X ◁ δ) ▷ X ⊗≫ (X ⊗ X) ◁ μ ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = (λ_ X).inv ≫ (η ≫ δ) ▷ X ⊗≫ (δ ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ μ) ⊗≫ 𝟙 _ := by
        rw [← copairing_comul one_mul mul_one h h']; monoidal
    _ = ((λ_ X).inv ≫ (η ≫ δ) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ) ≫ δ ▷ X ≫ (α_ X X X).hom := by
        rw [← whisker_exchange]; monoidal
    _ = δ ≫ δ ▷ X ≫ (α_ X X X).hom := by rw [← e]

end Comul

section Mul

variable (counit_comul : δ ≫ ε ▷ X = (λ_ X).inv) (comul_counit : δ ≫ X ◁ ε = (ρ_ X).inv)
  (h : μ ≫ δ = δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ) (h' : μ ≫ δ = X ◁ δ ≫ (α_ X X X).inv ≫ μ ▷ X)

include counit_comul h' in
/-- The multiplication from the pairing, on the left. -/
theorem mul_eq_pairing_left :
    μ = X ◁ δ ≫ (α_ X X X).inv ≫ (μ ≫ ε) ▷ X ≫ (λ_ X).hom := by
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (α_ X X X).inv,
    ← Category.assoc (X ◁ δ), ← h', Category.assoc, ← Category.assoc δ, counit_comul,
    Iso.inv_hom_id, Category.comp_id]

include comul_counit h in
/-- The multiplication from the pairing, on the right. -/
theorem mul_eq_pairing_right :
    μ = δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ ≫ ε) ≫ (ρ_ X).hom := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (α_ X X X).hom,
    ← Category.assoc (δ ▷ X), ← h, Category.assoc, ← Category.assoc δ, comul_counit,
    Iso.inv_hom_id, Category.comp_id]

include counit_comul comul_counit h h' in
/-- The multiplication may be applied before either argument of the pairing. -/
theorem mul_pairing :
    μ ▷ X ≫ μ ≫ ε = (α_ X X X).hom ≫ X ◁ μ ≫ μ ≫ ε := by
  set β := μ ≫ ε with hβ
  have e₁ : μ = X ◁ δ ≫ (α_ X X X).inv ≫ β ▷ X ≫ (λ_ X).hom := mul_eq_pairing_left counit_comul h'
  have e₂ : μ = δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ β ≫ (ρ_ X).hom := mul_eq_pairing_right comul_counit h
  calc μ ▷ X ≫ β = (X ◁ δ ≫ (α_ X X X).inv ≫ β ▷ X ≫ (λ_ X).hom) ▷ X ≫ β := by rw [← e₁]
    _ = 𝟙 _ ⊗≫ X ◁ δ ▷ X ⊗≫ (β ▷ (X ⊗ X) ≫ 𝟙_ C ◁ β) ≫ (λ_ (𝟙_ C)).hom := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ δ ▷ X ⊗≫ ((X ⊗ X) ◁ β ≫ β ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
        rw [whisker_exchange]
    _ = (α_ X X X).hom ≫ X ◁ (δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ β ≫ (ρ_ X).hom) ≫ β := by monoidal
    _ = (α_ X X X).hom ≫ X ◁ μ ≫ β := by rw [← e₂]

include counit_comul comul_counit h h' in
/-- Associativity follows from the Frobenius relation. -/
theorem mul_assoc_of_relation : μ ▷ X ≫ μ = (α_ X X X).hom ≫ X ◁ μ ≫ μ := by
  have e : μ = δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ ≫ ε) ≫ (ρ_ X).hom :=
    mul_eq_pairing_right comul_counit h
  calc μ ▷ X ≫ μ = μ ▷ X ≫ δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ ≫ ε) ≫ (ρ_ X).hom := by rw [← e]
    _ = (μ ≫ δ) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ ≫ ε) ≫ (ρ_ X).hom := by monoidal
    _ = δ ▷ X ▷ X ⊗≫ X ◁ (μ ▷ X ≫ μ ≫ ε) ≫ (ρ_ X).hom := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (δ ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ μ) ⊗≫ X ◁ (μ ≫ ε) ≫ (ρ_ X).hom := by
        rw [mul_pairing counit_comul comul_counit h h']; monoidal
    _ = (α_ X X X).hom ≫ X ◁ μ ≫ δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ ≫ ε) ≫ (ρ_ X).hom := by
        rw [← whisker_exchange]; monoidal
    _ = (α_ X X X).hom ≫ X ◁ μ ≫ μ := by rw [← e]

end Mul

/-- **Four maps with the Frobenius relation are a Frobenius object.** Let `η`, `μ`, `δ` and `ε`
satisfy the unit laws, the counit laws and the Frobenius relation.  Then `X` has exactly one
structure of a Frobenius object with these maps: associativity and coassociativity need not be
assumed. -/
theorem existsUnique_of_relation (one_mul : η ▷ X ≫ μ = (λ_ X).hom)
    (mul_one : X ◁ η ≫ μ = (ρ_ X).hom) (counit_comul : δ ≫ ε ▷ X = (λ_ X).inv)
    (comul_counit : δ ≫ X ◁ ε = (ρ_ X).inv) (h : μ ≫ δ = δ ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ)
    (h' : μ ≫ δ = X ◁ δ ≫ (α_ X X X).inv ≫ μ ▷ X) :
    ∃! F : FrobeniusObj X, F.one = η ∧ F.mul = μ ∧ F.comul = δ ∧ F.counit = ε := by
  refine ⟨{ one := η, mul := μ, comul := δ, counit := ε, one_mul := one_mul, mul_one := mul_one
            mul_assoc := mul_assoc_of_relation counit_comul comul_counit h h'
            counit_comul := counit_comul, comul_counit := comul_counit
            comul_assoc := comul_assoc_of_relation one_mul mul_one h h'
            mul_comul := h, mul_comul' := h' }, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro @⟨@⟨_, _, _, _, _⟩, @⟨_, _, _, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, rfl⟩
  rfl

end CategoryTheory.FrobeniusObj
