import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Dual
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Canon.Aliases.CategoryB

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

namespace DualSanity

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

end DualSanity


open DualSanity

/-- EGNO's half-braiding `γ_U = β_U⁻¹` of `(X, c(X, -))` in a symmetric category is `c(U, X)`.
Catalogue: qt-def-drinfeld-center. -/
theorem Center.ofBraided_halfBraiding_inv {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [SymmetricCategory C] (X U : C) :
    (((Center.ofBraided C).obj X).2.β U).inv = (β_ U X).hom :=
  (SymmetricCategory.braiding_swap_eq_inv_braiding X U).symm

/-- Degenerate case: the unit of `Z(C)` is `𝟙` with half-braiding `λ_U ≪≫ (ρ_U)⁻¹`, that is EGNO's
`(1, r⁻¹ l)` under `γ = β⁻¹`.
Catalogue: qt-def-drinfeld-center. -/
theorem Center.tensorUnit_halfBraiding {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (U : C) : (𝟙_ (Center C)).1 = 𝟙_ C ∧ (𝟙_ (Center C)).2.β U = λ_ U ≪≫ (ρ_ U).symm :=
  ⟨rfl, rfl⟩

/-- Every object of the centre `Z(Discrete S₃)` lies over the unit `1`: a half-braiding on `⟨z⟩`
gives `z g = g z` for all `g`, and `S₃` has trivial centre. The objects of `Z(C)` are not just
objects of `C`.
Catalogue: qt-def-drinfeld-center. -/
theorem Center.obj_as_eq_one_perm (X : Center (Discrete S3)) : X.1.as = 1 :=
  (by decide : ∀ z : S3, (∀ g, z * g = g * z) → z = 1) _
    fun g => Discrete.eq_of_hom (X.2.β ⟨g⟩).hom

/-- Over a commutative monoid `G` every object `⟨g⟩` of `Discrete G` carries a half-braiding
(`g u = u g`), so it lies under an object of `Z(Discrete G)`. The centre is not just the unit.
Catalogue: qt-def-drinfeld-center. -/
theorem Center.exists_obj_as_of_comm {G : Type u₁} [CommMonoid G] (g : G) :
    ∃ X : Center (Discrete G), X.1.as = g :=
  ⟨⟨⟨g⟩,
    { β := fun U => Discrete.eqToIso (mul_comm g U.as)
      monoidal := fun _ _ => Subsingleton.elim _ _
      naturality := fun _ => Subsingleton.elim _ _ }⟩, rfl⟩

end CategoryTheory

namespace AliasAgreement.CategoryB
open CategoryTheory MonoidalCategory Opposite
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-drinfeld-center. -/
theorem center_agreement :
    (∀ Z : C, Nonempty (HalfBraiding Z) ↔ ∃ γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X,
      (∀ {X X' : C} (g : X ⟶ X'), (g ▷ Z) ≫ (γ X').hom = (γ X).hom ≫ (Z ◁ g)) ∧
      ∀ X Y : C, (γ (X ⊗ Y)).hom =
        (α_ X Y Z).hom ≫ X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom) ∧
    (∀ (A B : Center C) (f : A.1 ⟶ B.1),
      (∃ g : A ⟶ B, g.f = f) ↔ ∀ X : C, (A.2.β X).inv ≫ (f ▷ X) = (X ◁ f) ≫ (B.2.β X).inv) ∧
    (∀ A B : Center C, (A ⊗ B).1 = A.1 ⊗ B.1 ∧ ∀ U : C, ((A ⊗ B).2.β U).inv =
      (α_ U A.1 B.1).inv ≫ (A.2.β U).inv ▷ B.1 ≫ (α_ A.1 U B.1).hom ≫
        A.1 ◁ (B.2.β U).inv ≫ (α_ A.1 B.1 U).inv) ∧
    (∀ {A A' B B' : Center C} (f : A ⟶ A') (g : B ⟶ B'), (f ⊗ₘ g).f = f.f ⊗ₘ g.f) ∧
    (𝟙_ (Center C)).1 = 𝟙_ C ∧
    ∀ X : C, ((𝟙_ (Center C)).2.β X).hom = (λ_ X).hom ≫ (ρ_ X).inv ∧
      ((𝟙_ (Center C)).2.β X).inv = (ρ_ X).hom ≫ (λ_ X).inv := by
  first
  | exact Aliases.CategoryB.center_agreement
  | exact Aliases.CategoryB.center_agreement ..
  | (apply Aliases.CategoryB.center_agreement <;> assumption)

end AliasAgreement.CategoryB
