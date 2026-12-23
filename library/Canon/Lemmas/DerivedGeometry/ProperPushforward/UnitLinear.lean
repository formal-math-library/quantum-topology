import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linearity over endomorphisms of the unit

In a braided preadditive monoidal category a commutative ring acting on the unit acts on every
object, and so makes the category linear monoidal.  For modules over a dg algebra `A` the ring is
the homology `H₀ A`.

## Main definitions and results

* `ProperPushforward.unitScalar ρ X`: the action on `X`.
* `ProperPushforward.unitLinear ρ`, `ProperPushforward.monoidalLinear_unitLinear`: linearity.
* `ProperPushforward.bijective_smul_id_of_bijective`: scalars are the endomorphisms of every
  object tensoring with which is fully faithful on the unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace ProperPushforward

variable {R : Type w} [CommRing R] {M : Type u} [Category.{v} M] [MonoidalCategory M]
  [Preadditive M] [MonoidalPreadditive M] (ρ : R →+* End (𝟙_ M))

/-- A scalar of the unit acting on an object. -/
def unitScalar (X : M) (r : R) : X ⟶ X :=
  (λ_ X).inv ≫ (ρ r : 𝟙_ M ⟶ 𝟙_ M) ▷ X ≫ (λ_ X).hom

omit [MonoidalPreadditive M] in
theorem unitScalar_naturality {X Y : M} (f : X ⟶ Y) (r : R) :
    unitScalar ρ X r ≫ f = f ≫ unitScalar ρ Y r := by
  simp only [unitScalar, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

omit [MonoidalPreadditive M] in
theorem unitScalar_mul (X : M) (r s : R) :
    unitScalar ρ X (r * s) = unitScalar ρ X s ≫ unitScalar ρ X r := by
  simp [unitScalar, End.mul_def]

omit [MonoidalPreadditive M] in
theorem unitScalar_one (X : M) : unitScalar ρ X 1 = 𝟙 X := by
  simp [unitScalar, End.one_def]

theorem unitScalar_add (X : M) (r s : R) :
    unitScalar ρ X (r + s) = unitScalar ρ X r + unitScalar ρ X s := by
  rw [unitScalar, map_add]
  have h := MonoidalPreadditive.add_whiskerRight (X := X) (ρ r : 𝟙_ M ⟶ 𝟙_ M) (ρ s)
  erw [h]
  rw [Preadditive.add_comp, Preadditive.comp_add]
  rfl

theorem unitScalar_zero (X : M) : unitScalar ρ X 0 = 0 := by
  rw [unitScalar, map_zero]
  simp

/-- The linear structure given by scalars of the unit. -/
abbrev unitLinear : Linear R M where
  homModule X Y :=
    { smul := fun r f => unitScalar ρ X r ≫ f
      one_smul := fun f => show unitScalar ρ X 1 ≫ f = f by rw [unitScalar_one, Category.id_comp]
      mul_smul := fun r s f => show unitScalar ρ X (r * s) ≫ f = _ by
        rw [mul_comm, unitScalar_mul, Category.assoc]
        rfl
      smul_zero := fun r => Limits.comp_zero
      smul_add := fun r f g => Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun r s f => show unitScalar ρ X (r + s) ≫ f = _ by
        rw [unitScalar_add, Preadditive.add_comp]
        rfl
      zero_smul := fun f => show unitScalar ρ X 0 ≫ f = 0 by
        rw [unitScalar_zero, Limits.zero_comp] }
  smul_comp X Y Z r f g := Category.assoc _ _ _
  comp_smul X Y Z f r g := by
    change f ≫ unitScalar ρ Y r ≫ g = unitScalar ρ X r ≫ f ≫ g
    rw [← Category.assoc, ← unitScalar_naturality, Category.assoc]

omit [MonoidalPreadditive M] in
theorem unitScalar_whiskerRight (X Z : M) (r : R) :
    unitScalar ρ X r ▷ Z = unitScalar ρ (X ⊗ Z) r := by
  simp [unitScalar]

variable [BraidedCategory M]

omit [MonoidalPreadditive M] in
theorem whiskerLeft_unitScalar (X Z : M) (r : R) :
    X ◁ unitScalar ρ Z r = unitScalar ρ (X ⊗ Z) r := by
  rw [← cancel_mono (β_ X Z).hom, braiding_naturality_right, unitScalar_whiskerRight,
    unitScalar_naturality]

/-- The linear structure is monoidal. -/
theorem monoidalLinear_unitLinear :
    letI := unitLinear ρ
    MonoidalLinear R M :=
  letI := unitLinear ρ
  { whiskerLeft_smul := fun X Y Z r f => by
      change X ◁ (unitScalar ρ Y r ≫ f) = unitScalar ρ (X ⊗ Y) r ≫ X ◁ f
      rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_unitScalar]
    smul_whiskerRight := fun r Y Z f X => by
      change (unitScalar ρ Y r ≫ f) ▷ X = unitScalar ρ (Y ⊗ X) r ≫ f ▷ X
      rw [comp_whiskerRight, unitScalar_whiskerRight] }

omit [BraidedCategory M] in
/-- Scalars are all endomorphisms of `X` if they are so of the unit and tensoring with `X` is
bijective on endomorphisms of the unit. -/
theorem bijective_smul_id_of_bijective (hρ : Function.Bijective ρ) {X : M}
    (hX : Function.Bijective fun f : 𝟙_ M ⟶ 𝟙_ M => f ▷ X) :
    letI := unitLinear ρ
    Function.Bijective fun r : R => r • 𝟙 X := by
  let _ := unitLinear ρ
  have h : (fun r : R => r • 𝟙 X) =
      ((λ_ X).homCongr (λ_ X)) ∘ (fun f : 𝟙_ M ⟶ 𝟙_ M => f ▷ X) ∘ ρ := by
    funext r
    change unitScalar ρ X r ≫ 𝟙 X = _
    simp [unitScalar]
  rw [h]
  exact ((λ_ X).homCongr (λ_ X)).bijective.comp (hX.comp hρ)

end ProperPushforward

end
