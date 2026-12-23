import Canon.Lemmas.CobordismLow.FramedFrobenius
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bending states into co-states

In a rotating Frobenius structure the first output circle of a morphism may be bent down to an
input, by merging it with a circle of the complementary degree and capping. Bending is injective by
the snake identity and is preserved by monoidal functors, so a monoidal functor that is injective on
morphisms from circles to the unit is injective on morphisms from the unit to circles.

## Main definitions

* `CobordismLow.FramedFrobenius.bend`: bending the first output down.
* `CobordismLow.FramedFrobenius.bendAll`: bending every output down.

## Main results

* `CobordismLow.FramedFrobenius.bend_injective`
* `CobordismLow.FramedFrobenius.injective_map_states`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow.FramedFrobenius

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-- The first output circle bent down to an input of the complementary degree. -/
def bend {A P : C} (p : ℤ) (f : A ⟶ F.X p ⊗ P) : F.X (2 - p) ⊗ A ⟶ P :=
  (F.X (2 - p) ◁ f) ≫ (α_ _ _ _).inv ≫
    ((F.mul (show 2 - p + p = 2 by ring) ≫ F.counit) ▷ P) ≫ (λ_ P).hom

/-- A pair whose first circle pairs with a bent circle. -/
def swappedPair (p : ℤ) : 𝟙_ C ⟶ F.X p ⊗ F.X (2 - p) :=
  F.pair (show 2 - p + p = 2 by ring) ≫ (F.spin (2 - p) p ▷ F.X p) ≫ (β_ _ _).hom

/-- Two exchanges of adjacent objects, in two ways. -/
private theorem braiding_tensor_braiding (X Y : C) :
    (β_ (X ⊗ Y) Y).hom ≫ (α_ Y X Y).inv ≫ (β_ (Y ⊗ X) Y).hom =
      ((β_ X Y).hom ▷ Y) ≫ (α_ Y X Y).hom ≫ (Y ◁ (β_ X Y).hom) := by
  simp only [BraidedCategory.braiding_tensor_left_hom, Category.assoc, Iso.hom_inv_id_assoc]
  have hYB := BraidedCategory.yang_baxter X Y Y
  rw [← reassoc_of% hYB]
  simp only [Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc (β_ Y Y).hom, SymmetricCategory.symmetry]
  simp

/-- The other snake identity. -/
theorem snake_swappedPair (p : ℤ) :
    (λ_ (F.X p)).inv ≫ (F.swappedPair p ▷ F.X p) ≫ (α_ _ _ _).hom ≫
      (F.X p ◁ (F.mul (show 2 - p + p = 2 by ring) ≫ F.counit)) ≫ (ρ_ (F.X p)).hom = 𝟙 _ := by
  refine Eq.trans ?_ (F.snake (show 2 - p + p = 2 by ring) (show p + (2 - p) = 2 by ring))
  rw [swappedPair, F.mul_comm (show 2 - p + p = 2 by ring) (show p + (2 - p) = 2 by ring)]
  change _ ≫ _ ≫ _ ≫ (F.X p ◁ ((_ ≫ (F.X p ◁ F.spin (2 - p) (-p)) ≫ _) ≫ _)) ≫ _ = _
  rw [← Category.assoc (β_ _ _).hom,
    ← BraidedCategory.braiding_naturality_left]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc (β_ _ _).hom,
    ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc (F.spin _ p ▷ _), ← comp_whiskerRight (F.spin _ p), spin_spin,
    add_neg_cancel, spin_zero, id_whiskerRight, id_whiskerRight, Category.id_comp,
    ← reassoc_of% braiding_tensor_braiding (F.X (2 - p)) (F.X p)]
  rw [← BraidedCategory.braiding_naturality_left_assoc (F.mul _),
    ← BraidedCategory.braiding_naturality_left_assoc F.counit, braiding_rightUnitor,
    BraidedCategory.braiding_naturality_left_assoc (F.pair _), ← Category.assoc (λ_ _).inv,
    leftUnitor_inv_braiding]

/-- Bending is injective. -/
theorem bend_injective {A P : C} (p : ℤ) :
    Function.Injective (F.bend p : (A ⟶ F.X p ⊗ P) → (F.X (2 - p) ⊗ A ⟶ P)) := by
  have key : ∀ f : A ⟶ F.X p ⊗ P,
      (λ_ A).inv ≫ (F.swappedPair p ▷ A) ≫ (α_ _ _ _).hom ≫ (F.X p ◁ F.bend p f) = f := by
    intro f
    rw [bend, whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
    conv_rhs => rw [← Category.comp_id f, ← id_whiskerRight (F.X p) P, ← F.snake_swappedPair p]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal
  intro f g h
  rw [← key f, ← key g, h]

/-- The legs after bending every output down. -/
def bentLegs : List ℤ → List ℤ → List ℤ
  | bs, [] => bs
  | bs, p :: ps => bentLegs ((2 - p) :: bs) ps

/-- Every output bent down. -/
def bendAll : ∀ (bs ps : List ℤ), (F.legsObj bs ⟶ F.legsObj ps) →
    (F.legsObj (bentLegs bs ps) ⟶ 𝟙_ C)
  | _, [], f => f
  | bs, p :: ps, f => bendAll ((2 - p) :: bs) ps (F.bend p f)

/-- Bending every output is injective. -/
theorem bendAll_injective : ∀ bs ps : List ℤ, Function.Injective (F.bendAll bs ps)
  | _, [] => fun _ _ h => h
  | bs, p :: ps => fun _ _ h => F.bend_injective p (bendAll_injective ((2 - p) :: bs) ps h)

variable {D : Type*} [Category D] [MonoidalCategory D] (Φ : C ⥤ D) [Φ.Monoidal]

/-- A monoidal functor preserves bending. -/
theorem map_bend_congr {A P : C} (p : ℤ) {f g : A ⟶ F.X p ⊗ P} (h : Φ.map f = Φ.map g) :
    Φ.map (F.bend p f) = Φ.map (F.bend p g) := by
  simp only [bend, Φ.map_comp, Functor.Monoidal.map_whiskerLeft, h]

/-- A monoidal functor preserves bending of every output. -/
theorem map_bendAll_congr (bs ps : List ℤ) {f g : F.legsObj bs ⟶ F.legsObj ps}
    (h : Φ.map f = Φ.map g) : Φ.map (F.bendAll bs ps f) = Φ.map (F.bendAll bs ps g) := by
  induction ps generalizing bs with
  | nil => exact h
  | cons p ps ih => exact ih _ (F.map_bend_congr Φ p h)

/-- A monoidal functor injective on all morphisms from circles to the unit is injective on those
from the unit to circles. -/
theorem injective_map_states
    (hcostate : ∀ qs : List ℤ,
      Function.Injective (Φ.map : (F.legsObj qs ⟶ 𝟙_ C) → _))
    (ps : List ℤ) : Function.Injective (Φ.map : (𝟙_ C ⟶ F.legsObj ps) → _) := fun _ _ h =>
  F.bendAll_injective [] ps (hcostate _ (F.map_bendAll_congr Φ [] ps h))

end CobordismLow.FramedFrobenius
