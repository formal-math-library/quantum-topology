import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Bending

/-!
# Surjectivity on co-states from surjectivity on states

A circle at the input may be bent up with a pair, and bending it down again gives back the
morphism. So a monoidal functor that reaches every morphism between the images of lists of
circles out of the image of the unit also reaches those into it.

## Main results

* `CobordismLow.FramedFrobenius.bend_unbend`
* `CobordismLow.FramedFrobenius.surjective_map_costates`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow.FramedFrobenius

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-- The first input circle bent up to an output of the complementary degree. -/
def unbend {A P : C} (p : ℤ) (f : F.X (2 - p) ⊗ A ⟶ P) : A ⟶ F.X p ⊗ P :=
  (λ_ A).inv ≫ (F.pair (show p + (2 - p) = 2 by ring) ▷ A) ≫ (α_ _ _ _).hom ≫ (F.X p ◁ f)

/-- Bending down what was bent up gives back the morphism. -/
theorem bend_unbend {A P : C} (p : ℤ) (f : F.X (2 - p) ⊗ A ⟶ P) :
    F.bend p (F.unbend p f) = f := by
  simp only [bend, unbend, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  conv_rhs => rw [← Category.id_comp f, ← id_whiskerRight (F.X (2 - p)) A,
    ← F.snake (show p + (2 - p) = 2 by ring) (show 2 - p + p = 2 by ring)]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

variable {D : Type*} [Category D] [MonoidalCategory D] (Φ : C ⥤ D) [Φ.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- What follows a bent morphism may be applied to the image before bending. -/
theorem map_bend_of_map_eq {A P P' : C} (p : ℤ) {z : A ⟶ F.X p ⊗ P'} {w : A ⟶ F.X p ⊗ P}
    (θ : Φ.obj P ⟶ Φ.obj P')
    (h : Φ.map z = Φ.map w ≫ δ Φ (F.X p) P ≫ Φ.obj (F.X p) ◁ θ ≫ μ Φ (F.X p) P') :
    Φ.map (F.bend p z) = Φ.map (F.bend p w) ≫ θ := by
  simp only [bend, Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
    map_leftUnitor, h, whiskerLeft_comp, Category.assoc, μ_δ_assoc, whiskerLeft_μ_δ_assoc]
  rw [associator_inv_naturality_right_assoc]
  simp only [← comp_whiskerRight_assoc, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- A monoidal functor surjective on all morphisms from lists of circles with one more output is
surjective with one more input. -/
theorem exists_map_eq_of_unbend {A P : C} (p : ℤ)
    (hsurj : Function.Surjective (Φ.map : (A ⟶ F.X p ⊗ P) → _))
    (θ : Φ.obj (F.X (2 - p) ⊗ A) ⟶ Φ.obj P) : ∃ z, Φ.map z = θ := by
  obtain ⟨z, hz⟩ := hsurj (Φ.map (F.unbend p (𝟙 (F.X (2 - p) ⊗ A))) ≫
    Functor.OplaxMonoidal.δ Φ (F.X p) (F.X (2 - p) ⊗ A) ≫
    Φ.obj (F.X p) ◁ θ ≫ Functor.LaxMonoidal.μ Φ (F.X p) P)
  refine ⟨F.bend p z, ?_⟩
  rw [F.map_bend_of_map_eq Φ p θ hz, F.bend_unbend, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A monoidal functor surjective on morphisms from the unit to lists of circles is surjective on
those from lists of circles to lists of circles, hence to the unit. -/
theorem surjective_map_costates
    (hstate : ∀ ps : List ℤ, Function.Surjective (Φ.map : (𝟙_ C ⟶ F.legsObj ps) → _)) :
    ∀ qs ps : List ℤ, Function.Surjective (Φ.map : (F.legsObj qs ⟶ F.legsObj ps) → _)
  | [], ps => hstate ps
  | q :: qs, ps => by
    have h := F.exists_map_eq_of_unbend Φ (2 - q)
      (surjective_map_costates hstate qs ((2 - q) :: ps))
      (A := F.legsObj qs) (P := F.legsObj ps)
    rw [sub_sub_cancel] at h
    exact h

end CobordismLow.FramedFrobenius
