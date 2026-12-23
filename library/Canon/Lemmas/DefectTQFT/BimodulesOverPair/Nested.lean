/-
Nested balanced morphisms out of a triple product of bimodules over a pair of algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Actions

/-!
# Nested balanced morphisms

Let `π : Y ⊗ L ⟶ T` be balanced and compatible with the outer actions and `π' : X ⊗ T ⟶ Z`
balanced.  Then `α ≫ X ◁ π ≫ π'` is balanced in `X` and `Y`, and in `X ⊗ Y` and `L`; the mirrored
facts hold for `α⁻¹ ≫ π ▷ L ≫ π'`.  A morphism through which such a composite factors is
balanced.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B]

section FromRight

variable (X Y L T : Bimod (Mon.mk A) (Mon.mk B)) {Z : E} {π : Y.X ⊗ L.X ⟶ T.X}
  {π' : X.X ⊗ T.X ⟶ Z} (hπ : IsBalancedOverPair Y L π) (hπ' : IsBalancedOverPair X T π')
  (hl : A ◁ π ≫ T.actLeft = pairLeftFst Y L ≫ π)
  (hr : π ▷ B ≫ T.actRight = pairRightSnd Y L ≫ π)

include hπ' hl in
/-- The composite is balanced over `A` in the first two factors. -/
theorem nested_left :
    pairLeftFst X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' =
      pairLeftSnd X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' := by
  have h2 : Y.actLeft ▷ L.X ≫ π = (α_ A Y.X L.X).hom ≫ A ◁ π ≫ T.actLeft := by
    rw [hl, pairLeftFst, Category.assoc, Iso.hom_inv_id_assoc]
  have h' : X.actLeft ▷ T.X ≫ π' =
      (β_ A X.X).hom ▷ T.X ≫ (α_ X.X A T.X).hom ≫ X.X ◁ T.actLeft ≫ π' := by
    have := hπ'.1
    simp only [pairLeftFst, pairLeftSnd, Category.assoc] at this
    exact (cancel_epi (α_ A X.X T.X).inv).1 this
  simp only [pairLeftFst, pairLeftSnd, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X.X (Y.actLeft ▷ L.X), h2,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, h', whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_right_assoc]
  monoidal

include hπ hπ' hr in
/-- The composite is balanced over `B` in the first two factors. -/
theorem nested_right :
    pairRightFst X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' =
      pairRightSnd X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' := by
  have hs : Y.X ◁ L.actRight ≫ π = (α_ Y.X L.X B).inv ≫ π ▷ B ≫ T.actRight := by
    rw [hr, pairRightSnd, Category.assoc, Iso.inv_hom_id_assoc]
  have hi : Y.actRight ▷ L.X ≫ π =
      (α_ Y.X B L.X).hom ≫ Y.X ◁ (β_ L.X B).inv ≫ Y.X ◁ L.actRight ≫ π := by
    have h := hπ.2
    simp only [pairRightFst, pairRightSnd, Category.assoc] at h
    rw [← (cancel_epi (α_ Y.X L.X B).hom).1 h]
    simp
  have h' : X.X ◁ T.actRight ≫ π' =
      X.X ◁ (β_ T.X B).hom ≫ (α_ X.X B T.X).inv ≫ X.actRight ▷ T.X ≫ π' := by
    have := hπ'.2
    simp only [pairRightFst, pairRightSnd, Category.assoc] at this
    exact ((cancel_epi (α_ X.X T.X B).hom).1 this).symm
  symm
  simp only [pairRightFst, pairRightSnd, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X.X (Y.actRight ▷ L.X), hi,
    hs]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h', ← whiskerLeft_comp_assoc X.X (π ▷ B), braiding_naturality_left, whiskerLeft_comp_assoc,
    braiding_tensor_left_hom, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_left_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_inv_hom_assoc, ← whiskerLeft_comp_assoc X.X (Y.X ◁ (β_ L.X B).inv),
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
  monoidal

include hπ hπ' hl in
/-- The composite is balanced over `A` between the first two factors and the third. -/
theorem nested_outer_left :
    pairLeftFst X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' =
      (β_ A (X.X ⊗ Y.X)).hom ▷ L.X ≫ (α_ (X.X ⊗ Y.X) A L.X).hom ≫ (X.X ⊗ Y.X) ◁ L.actLeft ≫
        (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' := by
  have hi : Y.actLeft ▷ L.X ≫ π =
      (β_ A Y.X).hom ▷ L.X ≫ (α_ Y.X A L.X).hom ≫ Y.X ◁ L.actLeft ≫ π := by
    have := hπ.1
    simp only [pairLeftFst, pairLeftSnd, Category.assoc] at this
    exact (cancel_epi (α_ A Y.X L.X).inv).1 this
  rw [nested_left X Y L T hπ' hl]
  simp only [pairLeftSnd, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X.X (Y.actLeft ▷ L.X), hi,
    associator_naturality_right_assoc, braiding_tensor_right_hom]
  monoidal

include hπ in
/-- The composite is balanced over `B` between the first two factors and the third. -/
theorem nested_outer_right :
    pairRightSnd X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' =
      (α_ (X.X ⊗ Y.X) B L.X).hom ≫ (X.X ⊗ Y.X) ◁ ((β_ L.X B).inv ≫ L.actRight) ≫
        (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π' := by
  have hi : Y.actRight ▷ L.X ≫ π =
      (α_ Y.X B L.X).hom ≫ Y.X ◁ (β_ L.X B).inv ≫ Y.X ◁ L.actRight ≫ π := by
    have h := hπ.2
    simp only [pairRightFst, pairRightSnd, Category.assoc] at h
    rw [← (cancel_epi (α_ Y.X L.X B).hom).1 h]
    simp
  simp only [pairRightSnd, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X.X (Y.actRight ▷ L.X), hi,
    associator_naturality_right_assoc]
  monoidal

omit [BraidedCategory E] in
/-- The outer action of `A` passes through the composite. -/
theorem nested_actLeft {W : Bimod (Mon.mk A) (Mon.mk B)} {π'' : X.X ⊗ T.X ⟶ W.X}
    (hl' : A ◁ π'' ≫ W.actLeft = pairLeftFst X T ≫ π'') :
    A ◁ ((α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π'') ≫ W.actLeft =
      (α_ A (X.X ⊗ Y.X) L.X).inv ≫ pairLeftFst X Y ▷ L.X ≫
        (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π'' := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hl']
  simp only [pairLeftFst, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]
  monoidal

include hr in
omit [BraidedCategory E] in
/-- The outer action of `B` passes through the composite. -/
theorem nested_actRight {W : Bimod (Mon.mk A) (Mon.mk B)} {π'' : X.X ⊗ T.X ⟶ W.X}
    (hr' : π'' ▷ B ≫ W.actRight = pairRightSnd X T ≫ π'') :
    ((α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π'') ▷ B ≫ W.actRight =
      (α_ (X.X ⊗ Y.X) L.X B).hom ≫ (X.X ⊗ Y.X) ◁ L.actRight ≫
        (α_ X.X Y.X L.X).hom ≫ X.X ◁ π ≫ π'' := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [hr']
  simp only [pairRightSnd, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X.X (π ▷ B), hr,
    associator_naturality_right_assoc]
  simp only [pairRightSnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

end FromRight

section FromLeft

variable (X Y L S : Bimod (Mon.mk A) (Mon.mk B)) {Z : E} {π : X.X ⊗ Y.X ⟶ S.X}
  {π' : S.X ⊗ L.X ⟶ Z} (hπ : IsBalancedOverPair X Y π) (hπ' : IsBalancedOverPair S L π')
  (hl : A ◁ π ≫ S.actLeft = pairLeftFst X Y ≫ π)
  (hr : π ▷ B ≫ S.actRight = pairRightSnd X Y ≫ π)

include hπ hπ' hl in
/-- The mirrored composite is balanced over `A` in the last two factors. -/
theorem nested_left' :
    X.X ◁ pairLeftFst Y L ≫ (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' =
      X.X ◁ pairLeftSnd Y L ≫ (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' := by
  have hs : X.actLeft ▷ Y.X ≫ π = (α_ A X.X Y.X).hom ≫ A ◁ π ≫ S.actLeft := by
    rw [hl, pairLeftFst, Category.assoc, Iso.hom_inv_id_assoc]
  have hi : X.X ◁ Y.actLeft ≫ π =
      (α_ X.X A Y.X).inv ≫ (β_ A X.X).inv ▷ Y.X ≫ (α_ A X.X Y.X).hom ≫ A ◁ π ≫ S.actLeft := by
    have h := hπ.1
    simp only [pairLeftFst, pairLeftSnd, Category.assoc] at h
    rw [← hs, (cancel_epi (α_ A X.X Y.X).inv).1 h]
    simp
  have h' : S.actLeft ▷ L.X ≫ π' =
      (β_ A S.X).hom ▷ L.X ≫ (α_ S.X A L.X).hom ≫ S.X ◁ L.actLeft ≫ π' := by
    have := hπ'.1
    simp only [pairLeftFst, pairLeftSnd, Category.assoc] at this
    exact (cancel_epi (α_ A S.X L.X).inv).1 this
  simp only [pairLeftFst, pairLeftSnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (X.X ◁ Y.actLeft), hi]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h', ← comp_whiskerRight_assoc (A ◁ π), braiding_naturality_right, comp_whiskerRight_assoc,
    braiding_tensor_right_hom, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hom_inv_whiskerRight_assoc, ← comp_whiskerRight_assoc ((β_ A X.X).inv ▷ Y.X),
    ← comp_whiskerRight, Iso.inv_hom_id]
  monoidal

include hπ' hr in
/-- The mirrored composite is balanced over `B` in the last two factors. -/
theorem nested_right' :
    X.X ◁ pairRightFst Y L ≫ (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' =
      X.X ◁ pairRightSnd Y L ≫ (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' := by
  have hs : X.X ◁ Y.actRight ≫ π = (α_ X.X Y.X B).inv ≫ π ▷ B ≫ S.actRight := by
    rw [hr, pairRightSnd, Category.assoc, Iso.inv_hom_id_assoc]
  have h' : S.X ◁ L.actRight ≫ π' =
      S.X ◁ (β_ L.X B).hom ≫ (α_ S.X B L.X).inv ≫ S.actRight ▷ L.X ≫ π' := by
    have := hπ'.2
    simp only [pairRightFst, pairRightSnd, Category.assoc] at this
    exact ((cancel_epi (α_ S.X L.X B).hom).1 this).symm
  simp only [pairRightFst, pairRightSnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (X.X ◁ Y.actRight), hs,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, h', ← whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left_assoc]
  monoidal

include hπ in
/-- The mirrored composite is balanced over `A` between the first factor and the other two. -/
theorem nested_outer_left' :
    (α_ A X.X (Y.X ⊗ L.X)).inv ≫ X.actLeft ▷ (Y.X ⊗ L.X) ≫ (α_ X.X Y.X L.X).inv ≫
        π ▷ L.X ≫ π' =
      (α_ A X.X (Y.X ⊗ L.X)).inv ≫ (β_ A X.X).hom ▷ (Y.X ⊗ L.X) ≫
        (α_ X.X A (Y.X ⊗ L.X)).hom ≫ X.X ◁ pairLeftFst Y L ≫
          (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' := by
  have hb : X.actLeft ▷ Y.X ≫ π =
      (β_ A X.X).hom ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫ X.X ◁ Y.actLeft ≫ π := by
    have := hπ.1
    simp only [pairLeftFst, pairLeftSnd, Category.assoc] at this
    exact (cancel_epi (α_ A X.X Y.X).inv).1 this
  simp only [pairLeftFst, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (X.actLeft ▷ Y.X), hb,
    associator_inv_naturality_middle_assoc]
  monoidal

include hπ hπ' hr in
/-- The mirrored composite is balanced over `B` between the first factor and the other two. -/
theorem nested_outer_right' :
    (α_ X.X (Y.X ⊗ L.X) B).hom ≫ X.X ◁ (β_ (Y.X ⊗ L.X) B).hom ≫
        (α_ X.X B (Y.X ⊗ L.X)).inv ≫ X.actRight ▷ (Y.X ⊗ L.X) ≫
          (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' =
      (α_ X.X (Y.X ⊗ L.X) B).hom ≫ X.X ◁ pairRightSnd Y L ≫
        (α_ X.X Y.X L.X).inv ≫ π ▷ L.X ≫ π' := by
  have hb : X.actRight ▷ Y.X ≫ π =
      (α_ X.X B Y.X).hom ≫ X.X ◁ (β_ Y.X B).inv ≫ X.X ◁ Y.actRight ≫ π := by
    have h := hπ.2
    simp only [pairRightFst, pairRightSnd, Category.assoc] at h
    rw [← (cancel_epi (α_ X.X Y.X B).hom).1 h]
    simp
  rw [← nested_right' X Y L S hπ' hr, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc (X.actRight ▷ Y.X), hb, braiding_tensor_left_hom]
  simp only [pairRightFst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc]
  trans (α_ X.X (Y.X ⊗ L.X) B).hom ≫ X.X ◁ (α_ Y.X L.X B).hom ≫
    X.X ◁ Y.X ◁ (β_ L.X B).hom ≫ X.X ◁ (α_ Y.X B L.X).inv ≫
      X.X ◁ (((β_ Y.X B).hom ≫ (β_ Y.X B).inv) ▷ L.X) ≫ (α_ X.X (Y.X ⊗ B) L.X).inv ≫
        (X.X ◁ Y.actRight) ▷ L.X ≫ π ▷ L.X ≫ π'
  · monoidal
  · simp

end FromLeft

section Descend

variable (X Y L S : Bimod (Mon.mk A) (Mon.mk B)) {Z : E} {π : X.X ⊗ Y.X ⟶ S.X}
  {s : S.X ⟶ X.X ⊗ Y.X} (hs : s ≫ π = 𝟙 S.X) (g : S.X ⊗ L.X ⟶ Z)
  (hl : A ◁ π ≫ S.actLeft = pairLeftFst X Y ≫ π)
  (hr : π ▷ B ≫ S.actRight = pairRightSnd X Y ≫ π)

include hs hl hr in
/-- A morphism through which a composite factors is balanced when the composite is. -/
theorem balanced_of_factor
    (h₁ : pairLeftFst X Y ▷ L.X ≫ π ▷ L.X ≫ g =
      (β_ A (X.X ⊗ Y.X)).hom ▷ L.X ≫ (α_ (X.X ⊗ Y.X) A L.X).hom ≫ (X.X ⊗ Y.X) ◁ L.actLeft ≫
        π ▷ L.X ≫ g)
    (h₂ : pairRightSnd X Y ▷ L.X ≫ π ▷ L.X ≫ g =
      (α_ (X.X ⊗ Y.X) B L.X).hom ≫ (X.X ⊗ Y.X) ◁ ((β_ L.X B).inv ≫ L.actRight) ≫
        π ▷ L.X ≫ g) :
    IsBalancedOverPair S L g := by
  have : IsSplitEpi π := IsSplitEpi.mk' ⟨s, hs⟩
  have : Epi ((A ◁ π) ▷ L.X) := inferInstanceAs (Epi ((tensorLeft A ⋙ tensorRight L.X).map π))
  have : Epi ((π ▷ B) ▷ L.X) := inferInstanceAs (Epi ((tensorRight B ⋙ tensorRight L.X).map π))
  constructor
  · simp only [pairLeftFst, pairLeftSnd, Category.assoc]
    rw [cancel_epi, ← cancel_epi ((A ◁ π) ▷ L.X), ← comp_whiskerRight_assoc, hl,
      comp_whiskerRight_assoc, h₁, ← comp_whiskerRight_assoc, braiding_naturality_right,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  · simp only [pairRightFst, pairRightSnd, Category.assoc]
    rw [cancel_epi, ← cancel_epi (S.X ◁ (β_ L.X B).inv), ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← cancel_epi (α_ S.X B L.X).hom, Iso.hom_inv_id_assoc, ← cancel_epi ((π ▷ B) ▷ L.X),
      ← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, h₂,
      associator_naturality_left_assoc, ← whisker_exchange_assoc,
      whiskerLeft_comp_assoc, ← whisker_exchange_assoc]

end Descend

section Descend'

variable (X Y L T : Bimod (Mon.mk A) (Mon.mk B)) {Z : E} {π : Y.X ⊗ L.X ⟶ T.X}
  {s : T.X ⟶ Y.X ⊗ L.X} (hs : s ≫ π = 𝟙 T.X) (g : X.X ⊗ T.X ⟶ Z)
  (hl : A ◁ π ≫ T.actLeft = pairLeftFst Y L ≫ π)
  (hr : π ▷ B ≫ T.actRight = pairRightSnd Y L ≫ π)

include hs hl hr in
/-- The mirrored form of `balanced_of_factor`. -/
theorem balanced_of_factor'
    (h₁ : (α_ A X.X (Y.X ⊗ L.X)).inv ≫ X.actLeft ▷ (Y.X ⊗ L.X) ≫ X.X ◁ π ≫ g =
      (α_ A X.X (Y.X ⊗ L.X)).inv ≫ (β_ A X.X).hom ▷ (Y.X ⊗ L.X) ≫
        (α_ X.X A (Y.X ⊗ L.X)).hom ≫ X.X ◁ pairLeftFst Y L ≫ X.X ◁ π ≫ g)
    (h₂ : (α_ X.X (Y.X ⊗ L.X) B).hom ≫ X.X ◁ (β_ (Y.X ⊗ L.X) B).hom ≫
        (α_ X.X B (Y.X ⊗ L.X)).inv ≫ X.actRight ▷ (Y.X ⊗ L.X) ≫ X.X ◁ π ≫ g =
      (α_ X.X (Y.X ⊗ L.X) B).hom ≫ X.X ◁ pairRightSnd Y L ≫ X.X ◁ π ≫ g) :
    IsBalancedOverPair X T g := by
  have : IsSplitEpi π := IsSplitEpi.mk' ⟨s, hs⟩
  have : Epi ((A ⊗ X.X) ◁ π) := inferInstanceAs (Epi ((tensorLeft (A ⊗ X.X)).map π))
  have : Epi (X.X ◁ π ▷ B) := inferInstanceAs (Epi ((tensorRight B ⋙ tensorLeft X.X).map π))
  constructor
  · simp only [pairLeftFst, pairLeftSnd, Category.assoc]
    rw [cancel_epi, ← cancel_epi ((A ⊗ X.X) ◁ π), whisker_exchange_assoc,
      (cancel_epi _).1 h₁, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc X.X (A ◁ π), hl, whiskerLeft_comp_assoc]
  · simp only [pairRightFst, pairRightSnd, Category.assoc]
    rw [cancel_epi, ← cancel_epi (X.X ◁ π ▷ B), ← whiskerLeft_comp_assoc,
      braiding_naturality_left, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, (cancel_epi _).1 h₂, ← whiskerLeft_comp_assoc X.X (π ▷ B), hr,
      whiskerLeft_comp_assoc]

end Descend'

end DefectTQFT
