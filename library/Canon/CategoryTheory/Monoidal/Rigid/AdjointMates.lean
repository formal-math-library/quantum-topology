import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Adjoint mates of a morphism

In a rigid monoidal category with chosen duals, a morphism `f : A ⟶ B` has two adjoint mates,
one between the duals on each side, obtained by bending `f` around with the units and counits of
the dualities.

## Main definitions

* `CategoryTheory.MonoidalCategory.adjointMates f`: the pair of adjoint mates of `f`.
-/

open CategoryTheory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]

/-- The two adjoint mates of a morphism `f : A ⟶ B` in a rigid monoidal category with chosen
duals.

The first is the morphism `ᘁB ⟶ ᘁA` between the duals `ᘁX` that come with a unit
`η : 𝟙_ C ⟶ ᘁX ⊗ X` and a counit `ε : X ⊗ ᘁX ⟶ 𝟙_ C`; it is the composite
`ᘁB ≅ 𝟙_ C ⊗ ᘁB ⟶ (ᘁA ⊗ A) ⊗ ᘁB ⟶ (ᘁA ⊗ B) ⊗ ᘁB ≅ ᘁA ⊗ (B ⊗ ᘁB) ⟶ ᘁA ⊗ 𝟙_ C ≅ ᘁA`
of the unit of `A`, then `f`, then the counit of `B`.

The second is the morphism `Bᘁ ⟶ Aᘁ` between the duals `Xᘁ` that come with a unit
`η : 𝟙_ C ⟶ X ⊗ Xᘁ` and a counit `ε : Xᘁ ⊗ X ⟶ 𝟙_ C`; it is the composite
`Bᘁ ≅ Bᘁ ⊗ 𝟙_ C ⟶ Bᘁ ⊗ (A ⊗ Aᘁ) ⟶ Bᘁ ⊗ (B ⊗ Aᘁ) ≅ (Bᘁ ⊗ B) ⊗ Aᘁ ⟶ 𝟙_ C ⊗ Aᘁ ≅ Aᘁ`
of the unit of `A`, then `f`, then the counit of `B`.

Convention: sources differ on which dual is called left and which right; here `ᘁX` has unit `𝟙_ C ⟶ ᘁX ⊗ X` and counit `X ⊗ ᘁX ⟶ 𝟙_ C`, and `Xᘁ` has unit `𝟙_ C ⟶ X ⊗ Xᘁ` and counit `Xᘁ ⊗ X ⟶ 𝟙_ C`, as in Mathlib.

See more: baez-dolan-higher-dimensional-algebra-tqft p.22
See more: egno-tensor-categories p.58 -/
def adjointMates {A B : C} (f : A ⟶ B) : ((ᘁB) ⟶ (ᘁA)) × (Bᘁ ⟶ Aᘁ) :=
  ((λ_ (ᘁB)).inv ≫ η_ (ᘁA) A ▷ (ᘁB) ≫ ((ᘁA) ◁ f) ▷ (ᘁB) ≫ (α_ (ᘁA) B (ᘁB)).hom ≫
      (ᘁA) ◁ ε_ (ᘁB) B ≫ (ρ_ (ᘁA)).hom,
    (ρ_ Bᘁ).inv ≫ Bᘁ ◁ η_ A Aᘁ ≫ Bᘁ ◁ f ▷ Aᘁ ≫ (α_ Bᘁ B Aᘁ).inv ≫ ε_ B Bᘁ ▷ Aᘁ ≫ (λ_ Aᘁ).hom)

end CategoryTheory.MonoidalCategory
