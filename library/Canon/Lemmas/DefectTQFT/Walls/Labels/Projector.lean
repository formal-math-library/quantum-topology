/-
The projector of a product over a pair under maps and products.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Product
import Canon.Lemmas.DefectTQFT.Walls.Labels.Averages

/-!
# The projector in a triple product

* `DefectTQFT.Walls.pairProjector_natural`: the projector is natural.
* `DefectTQFT.Walls.pairProjector_comp_whiskerLeft`,
  `DefectTQFT.Walls.pairProjector_comp_whiskerRight`: a balanced map of two factors carries the
  projector of the other pair to that of the quotient.
* `DefectTQFT.Walls.whiskerLeft_comp_pairProjector`: a map into a product that respects both
  actions carries the projector back.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B]

/-- The projector is natural. -/
theorem pairProjector_natural {X X' Y Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    pairProjector X Y ≫ (f.hom ⊗ₘ g.hom) = (f.hom ⊗ₘ g.hom) ≫ pairProjector X' Y' := by
  simp only [pairProjector, Category.assoc]
  rw [averageRight_natural _ (pairRightFst_natural f g) (pairRightSnd_natural f g),
    reassoc_of% (averageLeft_natural _ (pairLeftFst_natural f g) (pairLeftSnd_natural f g))]

section FromRight

variable (X Y L T : Bimod (Mon.mk A) (Mon.mk B)) {π : Y.X ⊗ L.X ⟶ T.X}

/-- A balanced map of the last two factors carries the projector of the first two to that of the
first and the quotient. -/
theorem pairProjector_comp_whiskerLeft (hπ : IsBalancedOverPair Y L π)
    (hl : A ◁ π ≫ T.actLeft = pairLeftFst Y L ≫ π)
    (hr : π ▷ B ≫ T.actRight = pairRightSnd Y L ≫ π) :
    pairProjector X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π =
      ((α_ X.X Y.X L.X).hom ≫ X.X ◁ π) ≫ pairProjector X T := by
  have h2 : Y.actLeft ▷ L.X ≫ π = (α_ A Y.X L.X).hom ≫ A ◁ π ≫ T.actLeft := by
    rw [hl, pairLeftFst, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [pairProjector, comp_whiskerRight, Category.assoc]
  rw [averageRight_whiskerRight, averageRight_natural
      (r₁' := pairRightFst X T) (r₂' := pairRightSnd X T)
      ((α_ X.X Y.X L.X).hom ≫ X.X ◁ π) ?_ ?_,
    averageLeft_whiskerRight, Category.assoc, reassoc_of% (averageLeft_natural
      (l₁' := pairLeftFst X T) (l₂' := pairLeftSnd X T)
      ((α_ X.X Y.X L.X).hom ≫ X.X ◁ π) ?_ ?_)]
  · calc _ = 𝟙 _ ⊗≫ (X.actLeft ▷ (Y.X ⊗ L.X) ≫ X.X ◁ π) ⊗≫ 𝟙 _ := by
          unfold pairLeftFst; monoidal
      _ = _ := by rw [← whisker_exchange]; unfold pairLeftFst; monoidal
  · calc _ = 𝟙 _ ⊗≫ (β_ A X.X).hom ▷ (Y.X ⊗ L.X) ⊗≫
          X.X ◁ (Y.actLeft ▷ L.X ≫ π) ⊗≫ 𝟙 _ := by
          unfold pairLeftSnd; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ A X.X).hom ▷ (Y.X ⊗ L.X) ≫ (X.X ⊗ A) ◁ π) ⊗≫
          X.X ◁ T.actLeft ⊗≫ 𝟙 _ := by
          rw [h2]; monoidal
      _ = _ := by rw [← whisker_exchange]; unfold pairLeftSnd; monoidal
  · calc _ = 𝟙 _ ⊗≫ X.X ◁ (((α_ Y.X L.X B).hom ≫ Y.X ◁ (β_ L.X B).hom ≫ (α_ Y.X B L.X).inv ≫
          (β_ Y.X B).hom ▷ L.X ≫ (α_ B Y.X L.X).hom)) ⊗≫
            (X.actRight ▷ (Y.X ⊗ L.X) ≫ X.X ◁ π) := by
          unfold pairRightFst; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ ((β_ (Y.X ⊗ L.X) B).hom ≫ B ◁ π) ⊗≫ X.actRight ▷ T.X := by
          rw [← whisker_exchange, braiding_tensor_left_hom]; monoidal
      _ = _ := by
          rw [← braiding_naturality_left]; unfold pairRightFst; monoidal
  · calc _ = 𝟙 _ ⊗≫ X.X ◁ (((α_ Y.X L.X B).hom ≫ Y.X ◁ (β_ L.X B).hom ≫ (α_ Y.X B L.X).inv ≫
          Y.actRight ▷ L.X) ≫ π) := by
          unfold pairRightSnd; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (π ▷ B ≫ T.actRight) := by
          rw [show ((α_ Y.X L.X B).hom ≫ Y.X ◁ (β_ L.X B).hom ≫ (α_ Y.X B L.X).inv ≫
            Y.actRight ▷ L.X) ≫ π = pairRightFst Y L ≫ π from rfl, hπ.2, hr]
      _ = _ := by unfold pairRightSnd; monoidal

end FromRight

section FromLeft

variable (X Y L T : Bimod (Mon.mk A) (Mon.mk B)) {π : X.X ⊗ Y.X ⟶ T.X}

/-- A balanced map of the first two factors carries the projector of the last two to that of the
quotient and the last. -/
theorem pairProjector_comp_whiskerRight (hπ : IsBalancedOverPair X Y π)
    (hl : A ◁ π ≫ T.actLeft = pairLeftFst X Y ≫ π)
    (hr : π ▷ B ≫ T.actRight = pairRightSnd X Y ≫ π) :
    X.X ◁ pairProjector Y L ≫ (α_ X.X Y.X L.X).inv ≫ π ▷ L.X =
      ((α_ X.X Y.X L.X).inv ≫ π ▷ L.X) ≫ pairProjector T L := by
  have h2 : X.X ◁ Y.actRight ≫ π = (α_ X.X Y.X B).inv ≫ π ▷ B ≫ T.actRight := by
    rw [hr, pairRightSnd, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [pairProjector, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [averageRight_whiskerLeft, averageRight_natural
      (r₁' := pairRightFst T L) (r₂' := pairRightSnd T L)
      ((α_ X.X Y.X L.X).inv ≫ π ▷ L.X) ?_ ?_,
    averageLeft_whiskerLeft, Category.assoc, reassoc_of% (averageLeft_natural
      (l₁' := pairLeftFst T L) (l₂' := pairLeftSnd T L)
      ((α_ X.X Y.X L.X).inv ≫ π ▷ L.X) ?_ ?_)]
  · calc _ = 𝟙 _ ⊗≫ (((α_ A X.X Y.X).inv ≫ (β_ A X.X).hom ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫
          X.X ◁ Y.actLeft) ≫ π) ▷ L.X := by
          unfold pairLeftFst; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ π ≫ T.actLeft) ▷ L.X := by
          rw [show ((α_ A X.X Y.X).inv ≫ (β_ A X.X).hom ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫
            X.X ◁ Y.actLeft) ≫ π = pairLeftSnd X Y ≫ π from rfl, ← hπ.1, hl]
      _ = _ := by unfold pairLeftFst; monoidal
  · calc _ = 𝟙 _ ⊗≫ ((α_ A X.X Y.X).inv ≫ (β_ A X.X).hom ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫
          X.X ◁ (β_ A Y.X).hom ≫ (α_ X.X Y.X A).inv) ▷ L.X ⊗≫
            ((X.X ⊗ Y.X) ◁ L.actLeft ≫ π ▷ L.X) ⊗≫ 𝟙 _ := by
          unfold pairLeftSnd; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ A (X.X ⊗ Y.X)).hom ≫ π ▷ A) ▷ L.X ⊗≫ T.X ◁ L.actLeft ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, braiding_tensor_right_hom]; monoidal
      _ = _ := by
          rw [← braiding_naturality_right]; unfold pairLeftSnd; monoidal
  · calc _ = 𝟙 _ ⊗≫ (X.X ⊗ Y.X) ◁ (β_ L.X B).hom ⊗≫
          (X.X ◁ Y.actRight ≫ π) ▷ L.X ⊗≫ 𝟙 _ := by
          unfold pairRightFst; monoidal
      _ = 𝟙 _ ⊗≫ ((X.X ⊗ Y.X) ◁ (β_ L.X B).hom ≫ π ▷ (B ⊗ L.X)) ⊗≫
          T.actRight ▷ L.X ⊗≫ 𝟙 _ := by
          rw [h2]; monoidal
      _ = _ := by rw [whisker_exchange]; unfold pairRightFst; monoidal
  · calc _ = 𝟙 _ ⊗≫ ((X.X ⊗ Y.X) ◁ L.actRight ≫ π ▷ L.X) ⊗≫ 𝟙 _ := by
          unfold pairRightSnd; monoidal
      _ = _ := by rw [whisker_exchange]; unfold pairRightSnd; monoidal

end FromLeft

section Incl

variable (X Y L T : Bimod (Mon.mk A) (Mon.mk B)) {ι : T.X ⟶ Y.X ⊗ L.X}

/-- A map into the last two factors that respects the actions through the first of them carries
back the projector of the first two. -/
theorem whiskerLeft_comp_pairProjector
    (hl : T.actLeft ≫ ι = A ◁ ι ≫ pairLeftFst Y L)
    (hr : T.actRight ≫ ι = ι ▷ B ≫ pairRightFst Y L) :
    pairProjector X T ≫ X.X ◁ ι ≫ (α_ X.X Y.X L.X).inv =
      (X.X ◁ ι ≫ (α_ X.X Y.X L.X).inv) ≫ pairProjector X Y ▷ L.X := by
  simp only [pairProjector, comp_whiskerRight, Category.assoc]
  rw [averageRight_whiskerRight, averageRight_natural
      (X.X ◁ ι ≫ (α_ X.X Y.X L.X).inv) (r₁' := (α_ (X.X ⊗ Y.X) L.X B).hom ≫
        (X.X ⊗ Y.X) ◁ (β_ L.X B).hom ≫ (α_ (X.X ⊗ Y.X) B L.X).inv ≫ pairRightFst X Y ▷ L.X)
      (r₂' := (α_ (X.X ⊗ Y.X) L.X B).hom ≫
        (X.X ⊗ Y.X) ◁ (β_ L.X B).hom ≫ (α_ (X.X ⊗ Y.X) B L.X).inv ≫ pairRightSnd X Y ▷ L.X)
      ?_ ?_,
    averageLeft_whiskerRight, Category.assoc, reassoc_of% (averageLeft_natural
      (X.X ◁ ι ≫ (α_ X.X Y.X L.X).inv) (l₁' := (α_ A (X.X ⊗ Y.X) L.X).inv ≫
        pairLeftFst X Y ▷ L.X)
      (l₂' := (α_ A (X.X ⊗ Y.X) L.X).inv ≫ pairLeftSnd X Y ▷ L.X) ?_ ?_)]
  · calc _ = 𝟙 _ ⊗≫ (X.actLeft ▷ T.X ≫ X.X ◁ ι) ⊗≫ 𝟙 _ := by
          unfold pairLeftFst; monoidal
      _ = _ := by rw [← whisker_exchange]; unfold pairLeftFst; monoidal
  · calc _ = 𝟙 _ ⊗≫ (β_ A X.X).hom ▷ T.X ⊗≫ X.X ◁ (T.actLeft ≫ ι) ⊗≫ 𝟙 _ := by
          unfold pairLeftSnd; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ A X.X).hom ▷ T.X ≫ (X.X ⊗ A) ◁ ι) ⊗≫
          X.X ◁ Y.actLeft ▷ L.X ⊗≫ 𝟙 _ := by
          rw [hl]; unfold pairLeftFst; monoidal
      _ = _ := by rw [← whisker_exchange]; unfold pairLeftSnd; monoidal
  · calc _ = 𝟙 _ ⊗≫ X.X ◁ (β_ T.X B).hom ⊗≫ (X.actRight ▷ T.X ≫ X.X ◁ ι) ⊗≫ 𝟙 _ := by
          unfold pairRightFst; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ ((β_ T.X B).hom ≫ B ◁ ι) ⊗≫ X.actRight ▷ (Y.X ⊗ L.X) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [← braiding_naturality_left, braiding_tensor_left_hom]
          unfold pairRightFst; monoidal
  · calc _ = 𝟙 _ ⊗≫ X.X ◁ (T.actRight ≫ ι) ⊗≫ 𝟙 _ := by
          unfold pairRightSnd; monoidal
      _ = _ := by rw [hr]; unfold pairRightSnd pairRightFst; monoidal

end Incl

variable [IsCommMonObj A] [IsCommMonObj B]

omit [IsCommMonObj A] in
/-- The projector commutes with the action of `B` on the first factor. -/
theorem pairProjector_actRightFst (X Y : Bimod (Mon.mk A) (Mon.mk B)) :
    pairProjector X Y ▷ B ≫ pairRightFst X Y = pairRightFst X Y ≫ pairProjector X Y := by
  have h₁ : pairRightFst X Y ▷ B ≫ pairRightFst X Y =
      (α_ _ B B).hom ≫ _ ◁ (β_ B B).hom ≫ (α_ _ B B).inv ≫
        pairRightFst X Y ▷ B ≫ pairRightFst X Y := by
    rw [← pairRightFst_mul, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm, pairRightFst_mul,
      Iso.hom_inv_id_assoc]
  have hr := averageRight_act h₁ (pairRight_comm X Y)
  simp only [pairProjector, comp_whiskerRight, Category.assoc]
  rw [hr, reassoc_of% (averageLeft_act (pairLeftFst_pairRightFst X Y)
    (pairLeftSnd_pairRightFst X Y))]

end DefectTQFT.Walls
