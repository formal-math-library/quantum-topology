import Canon.CategoryTheory.Monoidal.Braided.Reverse

noncomputable section

namespace NegligibleTracesWidening

open CategoryTheory MonoidalCategory PivotalCategory

universe v u₁

/-- In a preadditive spherical category, `f : X ⟶ Y` is negligible exactly when the left trace
of `f ≫ g` vanishes for every `g : Y ⟶ X`: there the left and the right trace agree.
Catalogue: qt-def-negligible-morphism. -/
theorem isNegligible_iff_leftTrace {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [LeftRigidCategory C] [PivotalCategory C] [IsSpherical C] {X Y : C}
    (f : X ⟶ Y) :
    PivotalCategory.IsNegligible f ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 := by
  refine forall_congr' fun g => ?_
  rw [IsSpherical.leftTrace_eq_rightTrace]

/-- In a pivotal category with right duals as well, the right trace of `h : A ⟶ A` is the trace
`ε_{Aᘁ, Aᘁᘁ} ∘ ((h ≫ a_A) ⊗ 1_{Aᘁ}) ∘ η_{A, Aᘁ}` taken at `A` itself, for any given iso
`a_A : A ≅ Aᘁᘁ` (a hypothesis `a`; none is built here, only `a.hom` is used) whose forward map
is assumed by `ha` to be the double right mate of the inverse pivot
`(pivot A).inv : ᘁᘁA ⟶ A`, taken through `ᘁA` as the right dual of `ᘁᘁA` and `A` as the
right dual of `ᘁA`, so that its source `(ᘁᘁA)ᘁᘁ` is `A`.
Catalogue: qt-def-negligible-morphism. -/
theorem rightTrace_eq_trL_self {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [RightRigidCategory C] [PivotalCategory C] {A : C} (h : A ⟶ A)
    (a : A ≅ ((Aᘁ : C)ᘁ : C))
    (ha : a.hom = rightAdjointMate (X := (Aᘁ : C)) (Y := (ᘁA : C))
      (rightAdjointMate (pivot A).inv)) :
    PivotalCategory.rightTrace h =
      η_ A (Aᘁ : C) ≫ (h ≫ a.hom) ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
  have hM := rightAdjointMate_comp_evaluation (X := (Aᘁ : C)) (Y := (ᘁA : C))
    (rightAdjointMate (pivot A).inv)
  have hη := coevaluation_comp_rightAdjointMate (pivot A).inv
  rw [ha, comp_whiskerRight, Category.assoc]
  erw [hM]
  erw [← whisker_exchange_assoc]
  erw [reassoc_of% hη]
  rw [rightTrace, comp_whiskerRight, Category.assoc]
  rfl

end NegligibleTracesWidening
