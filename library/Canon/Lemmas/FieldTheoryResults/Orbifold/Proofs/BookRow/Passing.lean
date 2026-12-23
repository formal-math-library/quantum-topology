/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureRow

/-!
# Passing in a row of a braided category

In a row nested to the right a coupon acts on the first two objects and two neighbours pass each
other, the one that moves right in front.  A coupon passes such a passage, a pair passes as one.

## Main definitions

* `FieldTheoryResults.Orbifold.passFront`, `FieldTheoryResults.Orbifold.passFrontInv`: the passage and its inverse.
* `FieldTheoryResults.Orbifold.pullTwo`, `pullThree`, `pullFour`: an object pulled left behind several.
* `FieldTheoryResults.Orbifold.slitFlip`: a coupon of two objects with two others between them.

## Main results

* `FieldTheoryResults.Orbifold.passFront_couponFront`, `FieldTheoryResults.Orbifold.couponFront_passFront`: a coupon
  past an object on either side.
* `FieldTheoryResults.Orbifold.slitFlip_pullFour`: an object pulled past a coupon round two others.
* `FieldTheoryResults.Orbifold.slitFlip_triple`: an identity of three coupons round two others.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The first object passes the second in front.** -/
abbrev passFront (A B R : C) : A ⊗ (B ⊗ R) ⟶ B ⊗ (A ⊗ R) :=
  swapFront (NeutralBraiding.ofBraided C) (A := A) trivial B R

/-- The passage undone. -/
abbrev passFrontInv (A B R : C) : B ⊗ (A ⊗ R) ⟶ A ⊗ (B ⊗ R) :=
  swapFrontInv (NeutralBraiding.ofBraided C) (A := A) trivial B R

variable {A A' B B' X R R' : C}

/-- A passage and its inverse. -/
@[reassoc]
theorem passFront_inv (A B R : C) : passFront A B R ≫ passFrontInv A B R = 𝟙 _ := by
  simp [passFront, passFrontInv, swapFront, swapFrontInv, NeutralBraiding.ofBraided,
    ← comp_whiskerRight_assoc]

/-- The inverse of a passage and the passage. -/
@[reassoc]
theorem passFrontInv_passFront (A B R : C) : passFrontInv A B R ≫ passFront A B R = 𝟙 _ := by
  simp [passFront, passFrontInv, swapFront, swapFrontInv, NeutralBraiding.ofBraided,
    ← comp_whiskerRight_assoc]

/-- **An object passes a coupon in front.** -/
@[reassoc]
theorem passFront_couponFront (f : A ⊗ B ⟶ A' ⊗ B') (X R : C) :
    X ◁ couponFront f R ≫ passFront X A' (B' ⊗ R) ≫ A' ◁ passFront X B' R =
      passFront X A (B ⊗ R) ≫ A ◁ passFront X B R ≫ couponFront f (X ⊗ R) := by
  simp only [passFront, swapFront, couponFront, NeutralBraiding.ofBraided]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ f ≫ (α_ X A' B').inv ≫ (β_ X A').hom ▷ B' ≫ (α_ A' X B').hom ≫
        A' ◁ (β_ X B').hom ≫ (α_ A' B' X).inv) ▷ R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X (A ⊗ B)).hom ≫ f ▷ X) ▷ R ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    _ = _ := by rw [BraidedCategory.braiding_tensor_right_hom]; monoidal

/-- **A coupon passes an object in front.** -/
@[reassoc]
theorem couponFront_passFront (f : A ⊗ B ⟶ A' ⊗ B') (X R : C) :
    couponFront f (X ⊗ R) ≫ A' ◁ passFront B' X R ≫ passFront A' X (B' ⊗ R) =
      A ◁ passFront B X R ≫ passFront A X (B ⊗ R) ≫ X ◁ couponFront f R := by
  simp only [passFront, swapFront, couponFront, NeutralBraiding.ofBraided]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ X ≫ (α_ A' B' X).hom ≫ A' ◁ (β_ B' X).hom ≫ (α_ A' X B').inv ≫
        (β_ A' X).hom ▷ B' ≫ (α_ X A' B').hom) ▷ R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (A ⊗ B) X).hom ≫ X ◁ f) ▷ R ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    _ = _ := by rw [BraidedCategory.braiding_tensor_left_hom]; monoidal

omit [BraidedCategory C] in
/-- One coupon after another. -/
@[reassoc]
theorem couponFront_comp {A'' B'' : C} (f : A ⊗ B ⟶ A' ⊗ B') (g : A' ⊗ B' ⟶ A'' ⊗ B'') (R : C) :
    couponFront f R ≫ couponFront g R = couponFront (f ≫ g) R := by
  simp [couponFront]

/-- A passage is the coupon of the braiding. -/
theorem passFront_eq (A B R : C) : passFront A B R = couponFront (β_ A B).hom R := rfl

omit [BraidedCategory C] in
/-- A coupon passes what happens behind it. -/
@[reassoc]
theorem whisker_couponFront (f : A ⊗ B ⟶ A' ⊗ B') (t : R ⟶ R') :
    A ◁ B ◁ t ≫ couponFront f R' = couponFront f R ≫ A' ◁ B' ◁ t :=
  BookPicture.couponFront_naturality f t

/-- A passage passes what happens behind it. -/
@[reassoc]
theorem whisker_passFront (t : R ⟶ R') :
    A ◁ B ◁ t ≫ passFront A B R' = passFront A B R ≫ B ◁ A ◁ t :=
  BookPicture.neutralSwap_naturality _ trivial B t

/-- The inverse passage passes what happens behind it. -/
@[reassoc]
theorem whisker_passFrontInv (t : R ⟶ R') :
    B ◁ A ◁ t ≫ passFrontInv A B R' = passFrontInv A B R ≫ A ◁ B ◁ t :=
  BookPicture.neutralSwapInv_naturality _ trivial B t

/-! ### An object pulled left -/

variable {I M D E : C}

/-- An object is pulled left behind two. -/
def pullTwo (I M X R : C) : I ⊗ (M ⊗ (X ⊗ R)) ⟶ X ⊗ (I ⊗ (M ⊗ R)) :=
  I ◁ passFront M X R ≫ passFront I X (M ⊗ R)

/-- An object pulled left is put back. -/
def pullTwoInv (I M X R : C) : X ⊗ (I ⊗ (M ⊗ R)) ⟶ I ⊗ (M ⊗ (X ⊗ R)) :=
  passFrontInv I X (M ⊗ R) ≫ I ◁ passFrontInv M X R

/-- An object is pulled left behind three. -/
def pullThree (A I M X R : C) : A ⊗ (I ⊗ (M ⊗ (X ⊗ R))) ⟶ X ⊗ (A ⊗ (I ⊗ (M ⊗ R))) :=
  A ◁ pullTwo I M X R ≫ passFront A X (I ⊗ (M ⊗ R))

/-- An object is pulled left behind four. -/
def pullFour (A I M D X R : C) :
    A ⊗ (I ⊗ (M ⊗ (D ⊗ (X ⊗ R)))) ⟶ X ⊗ (A ⊗ (I ⊗ (M ⊗ (D ⊗ R)))) :=
  A ◁ I ◁ M ◁ passFront D X R ≫ pullThree A I M X (D ⊗ R)

@[reassoc (attr := simp)]
theorem pullTwo_inv (I M X R : C) : pullTwo I M X R ≫ pullTwoInv I M X R = 𝟙 _ := by
  simp [pullTwo, pullTwoInv, passFront_inv_assoc, ← MonoidalCategory.whiskerLeft_comp,
    passFront_inv]

@[reassoc (attr := simp)]
theorem pullTwoInv_pullTwo (I M X R : C) : pullTwoInv I M X R ≫ pullTwo I M X R = 𝟙 _ := by
  simp [pullTwo, pullTwoInv, passFrontInv_passFront,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

instance (I M X R : C) : IsIso (pullTwo I M X R) :=
  ⟨pullTwoInv I M X R, pullTwo_inv I M X R, pullTwoInv_pullTwo I M X R⟩

/-- What happens behind passes an object pulled left behind two. -/
@[reassoc]
theorem whisker_pullTwo (t : R ⟶ R') :
    I ◁ M ◁ X ◁ t ≫ pullTwo I M X R' = pullTwo I M X R ≫ X ◁ I ◁ M ◁ t := by
  simp only [pullTwo, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_passFront,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_passFront]

/-- What happens behind passes the object put back. -/
@[reassoc]
theorem whisker_pullTwoInv (t : R ⟶ R') :
    X ◁ I ◁ M ◁ t ≫ pullTwoInv I M X R' = pullTwoInv I M X R ≫ I ◁ M ◁ X ◁ t := by
  rw [← cancel_epi (pullTwo I M X R), ← reassoc_of% whisker_pullTwo, pullTwo_inv,
    pullTwo_inv_assoc, Category.comp_id]

/-- What happens behind passes an object pulled left behind three. -/
@[reassoc]
theorem whisker_pullThree (t : R ⟶ R') :
    A ◁ I ◁ M ◁ X ◁ t ≫ pullThree A I M X R' = pullThree A I M X R ≫ X ◁ A ◁ I ◁ M ◁ t := by
  simp only [pullThree, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_pullTwo,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_passFront]

/-- What happens behind passes an object pulled left behind four. -/
@[reassoc]
theorem whisker_pullFour (t : R ⟶ R') :
    A ◁ I ◁ M ◁ D ◁ X ◁ t ≫ pullFour A I M D X R' =
      pullFour A I M D X R ≫ X ◁ A ◁ I ◁ M ◁ D ◁ t := by
  simp only [pullFour, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, whisker_passFront]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_pullThree]

/-- A pair is pulled left as one behind two. -/
@[reassoc]
theorem pullTwo_pair (f : A ⊗ B ⟶ A' ⊗ B') (R : C) :
    I ◁ M ◁ couponFront f R ≫ pullTwo I M A' (B' ⊗ R) ≫ A' ◁ pullTwo I M B' R =
      pullTwo I M A (B ⊗ R) ≫ A ◁ pullTwo I M B R ≫ couponFront f (I ⊗ (M ⊗ R)) := by
  simp only [pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_passFront_assoc, ← whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, passFront_couponFront]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [passFront_couponFront]

/-- A pair is pulled left as one behind three. -/
@[reassoc]
theorem pullThree_pair (f : A ⊗ B ⟶ A' ⊗ B') (R : C) :
    D ◁ I ◁ M ◁ couponFront f R ≫ pullThree D I M A' (B' ⊗ R) ≫ A' ◁ pullThree D I M B' R =
      pullThree D I M A (B ⊗ R) ≫ A ◁ pullThree D I M B R ≫
        couponFront f (D ⊗ (I ⊗ (M ⊗ R))) := by
  simp only [pullThree, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_passFront_assoc, ← whisker_passFront_assoc, ← passFront_couponFront]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [pullTwo_pair]

/-! ### A coupon round two objects -/

variable {H G S T U W : C}

/-- **A coupon of two objects with two others between them**: the second is pulled left behind
the two and put back. -/
def slitFlip (k : H ⊗ E ⟶ S ⊗ T) (I M R : C) :
    H ⊗ (I ⊗ (M ⊗ (E ⊗ R))) ⟶ S ⊗ (I ⊗ (M ⊗ (T ⊗ R))) :=
  H ◁ pullTwo I M E R ≫ couponFront k (I ⊗ (M ⊗ R)) ≫ S ◁ pullTwoInv I M T R

/-- Two coupons round the same objects. -/
@[reassoc]
theorem slitFlip_comp (k : H ⊗ E ⟶ S ⊗ T) (k' : S ⊗ T ⟶ U ⊗ W) (I M R : C) :
    slitFlip k I M R ≫ slitFlip k' I M R = slitFlip (k ≫ k') I M R := by
  simp only [slitFlip, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, pullTwoInv_pullTwo,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, couponFront_comp_assoc]

/-- What happens behind passes a coupon round two objects. -/
@[reassoc]
theorem whisker_slitFlip (k : H ⊗ E ⟶ S ⊗ T) (t : R ⟶ R') :
    H ◁ I ◁ M ◁ E ◁ t ≫ slitFlip k I M R' = slitFlip k I M R ≫ S ◁ I ◁ M ◁ T ◁ t := by
  simp only [slitFlip, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_pullTwo,
    MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront_assoc,
    ← MonoidalCategory.whiskerLeft_comp, whisker_pullTwoInv, MonoidalCategory.whiskerLeft_comp]

/-- An object pulled left passes one pulled left. -/
@[reassoc]
theorem pullTwo_pullThree (I M E X R : C) :
    pullTwo I M E (X ⊗ R) ≫ E ◁ pullTwo I M X R ≫ passFront E X (I ⊗ (M ⊗ R)) =
      I ◁ M ◁ passFront E X R ≫ pullTwo I M X (E ⊗ R) ≫ X ◁ pullTwo I M E R := by
  simp only [passFront_eq E X, pullTwo_pair]

/-- **An object pulled left passes a coupon round two others.** -/
@[reassoc]
theorem slitFlip_pullFour (k : H ⊗ E ⟶ S ⊗ T) (I M X R : C) :
    slitFlip k I M (X ⊗ R) ≫ pullFour S I M T X R =
      pullFour H I M E X R ≫ X ◁ slitFlip k I M R := by
  have e : ∀ (Z Z' : C), pullFour Z I M Z' X R =
      Z ◁ pullTwo I M Z' (X ⊗ R) ≫ Z ◁ Z' ◁ pullTwo I M X R ≫
        Z ◁ passFront Z' X (I ⊗ (M ⊗ R)) ≫ Z ◁ X ◁ pullTwoInv I M Z' R ≫
          passFront Z X (I ⊗ (M ⊗ (Z' ⊗ R))) := by
    intro Z Z'
    simp only [pullFour, pullThree, ← MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% pullTwo_pullThree I M Z' X R, ← MonoidalCategory.whiskerLeft_comp,
      pullTwo_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [e, e]
  simp only [slitFlip, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc S, pullTwoInv_pullTwo,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← whisker_couponFront_assoc,
    whisker_passFront, couponFront_passFront_assoc, whisker_passFront_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, pullTwoInv_pullTwo,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **An identity of three coupons holds round two objects.** -/
theorem slitFlip_triple {Y Z : C} (k : H ⊗ E ⟶ S ⊗ T) (g : T ⊗ G ⟶ U ⊗ W)
    (n : S ⊗ U ⟶ X ⊗ Y) (f : E ⊗ G ⟶ X ⊗ Z) (d : H ⊗ Z ⟶ Y ⊗ W)
    (h : ∀ R, couponFront k (G ⊗ R) ≫ S ◁ couponFront g R ≫ couponFront n (W ⊗ R) =
      H ◁ couponFront f R ≫ passFront H X (Z ⊗ R) ≫ X ◁ couponFront d R)
    (I M R : C) :
    slitFlip k I M (G ⊗ R) ≫ S ◁ I ◁ M ◁ couponFront g R ≫ S ◁ pullTwo I M U (W ⊗ R) ≫
        couponFront n (I ⊗ (M ⊗ (W ⊗ R))) =
      H ◁ I ◁ M ◁ couponFront f R ≫ pullThree H I M X (Z ⊗ R) ≫ X ◁ slitFlip d I M R := by
  have mid : pullTwoInv I M T (G ⊗ R) ≫ I ◁ M ◁ couponFront g R ≫ pullTwo I M U (W ⊗ R) =
      T ◁ pullTwo I M G R ≫ couponFront g (I ⊗ (M ⊗ R)) ≫ U ◁ pullTwoInv I M W R := by
    rw [← cancel_epi (pullTwo I M T (G ⊗ R)), pullTwo_inv_assoc, ← pullTwo_pair_assoc,
      ← MonoidalCategory.whiskerLeft_comp, pullTwo_inv, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  simp only [slitFlip, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc S, ← MonoidalCategory.whiskerLeft_comp_assoc S,
    Category.assoc, mid]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_couponFront_assoc, whisker_couponFront, reassoc_of% h (I ⊗ (M ⊗ R))]
  simp only [pullThree, Category.assoc]
  rw [← whisker_passFront_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← pullTwo_pair]

end FieldTheoryResults.Orbifold

end
