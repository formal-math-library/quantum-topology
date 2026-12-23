/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.SaddleSlabs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.TurnPatterns

/-!
# The saddles of a flip in front pictures

In the front picture of a flip a saddle is a cup beside the coupon, a crossing above it and a cap,
with one more crossing below or above; a saddle turned half round is a coupon turned twice in one
sense, with a crossing between the turns.  Between the outer rows each is a slab of one coupon.

Crossings of either kind may occur.  For a coupon with all legs of sign `true` and the pairings of
a pivotal structure the coupons turned twice with a crossing are saddles turned half round.

## Main results

* `RibbonGraphB.Diagram.hasSlabValue_saddleCup`, `hasSlabValue_saddleCupBack`: saddles.
* `RibbonGraphB.Diagram.hasSlabValue_saddleTurns`, `hasSlabValue_saddleTurnsBack`: two turns with
  crossings.
* `DefectTQFT.SurgeryHQFT.saddleTurned_pairs`, `saddleTurned_pairs_back`: two turns with a
  crossing as saddles turned half round.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat RibbonGraphB
open TangleB.RibbonCat
open TensorCat (pivotalTwist)
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open DefectTQFT.NeutralBraiding (leftEv)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

/-- A crossing before a coupon is taken into the coupon. -/
theorem crossSlab_comp_couponSlab (l r : List (D × Bool)) (p : Bool) {y t a b : D × Bool}
    (g : signedObj t ⊗ signedObj y ⟶ signedObj a ⊗ signedObj b) :
    crossSlab l p y t r ≫ couponSlab l [t, y] [a, b] r g =
      couponSlab l [y, t] [a, b] r (crossMap p (signedObj y) (signedObj t) ≫ g) := by
  rw [crossSlab_eq_spanMap]
  refine (spanMap_comp signedObj l [y, t] [t, y] [a, b] r _ _).trans
    (congrArg (spanMap signedObj l [y, t] [a, b] r) ?_)
  simp only [passMap, crossMap_tensor_right, crossMap_unit_right]
  dsimp [tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
    RibbonGraphB.tensorList]
  simp

/-- A crossing after a coupon is taken into the coupon. -/
theorem couponSlab_comp_crossSlab (l r : List (D × Bool)) (p : Bool) {y t a b : D × Bool}
    (g : signedObj a ⊗ signedObj b ⟶ signedObj y ⊗ signedObj t) :
    couponSlab l [a, b] [y, t] r g ≫ crossSlab l p y t r =
      couponSlab l [a, b] [t, y] r (g ≫ crossMap p (signedObj y) (signedObj t)) := by
  rw [crossSlab_eq_spanMap]
  refine (spanMap_comp signedObj l [a, b] [y, t] [t, y] r _ _).trans
    (congrArg (spanMap signedObj l [a, b] [t, y] r) ?_)
  simp only [passMap, crossMap_tensor_right, crossMap_unit_right]
  dsimp [tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
    RibbonGraphB.tensorList]
  simp

variable [PivotalCategoryB D]

/-- The coevaluation at a cup of the dual is that of the left duality. -/
theorem cupPair_false (X : D) :
    cupPair (pivotalTwist D pivotalIso pivotalIso_naturality) X false =
      @ExactPairing.coevaluation D _ _ (Xᘁ : D) X (leftDualPairing X) :=
  (TensorCat.leftDualPairing_coevaluation_eq_twistedPairing X).symm

/-- The evaluation at a cap of the dual is that of the left duality. -/
theorem capPair_false (X : D) :
    capPair (pivotalTwist D pivotalIso pivotalIso_naturality) X false = leftEv X :=
  (TensorCat.leftDualPairing_evaluation_eq_twistedPairing X).symm

/-- The turns to the left with a crossing are the saddle turned half round of the coupon turned
half round. -/
theorem saddleTurned_pairs (p : Bool) {U B T V : D}
    (t : signedObj (U, true) ⊗ signedObj (B, true) ⟶ signedObj (T, true) ⊗ signedObj (V, true)) :
    BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight t (η_ B (Bᘁ : D)) (ε_ T (Tᘁ : D)))
          (η_ U (Uᘁ : D)) (ε_ V (Vᘁ : D)))
        (crossMap p (Vᘁ : D) B) (η_ V (Vᘁ : D)) (leftEv B) =
      BookPicture.turnLeft
        (crossMap p (signedObj (V, false)) (signedObj (B, true)) ≫
          BookPicture.turnLeft t (cupPair (pivotalTwist D pivotalIso pivotalIso_naturality) U false)
            (capPair (pivotalTwist D pivotalIso pivotalIso_naturality) V false))
        (cupPair (pivotalTwist D pivotalIso pivotalIso_naturality) V true)
        (capPair (pivotalTwist D pivotalIso pivotalIso_naturality) T false) := by
  rw [cupPair_false, capPair_false, capPair_false]
  exact BookPicture.saddleTurned_turnRight_turnRight (a := U) (b := B) (c := T) (d := V) t _

/-- The turns to the right with a crossing are the saddle turned half round of the coupon turned
half round. -/
theorem saddleTurned_pairs_back (p : Bool) {U B T V : D}
    (t : signedObj (T, true) ⊗ signedObj (V, true) ⟶ signedObj (U, true) ⊗ signedObj (B, true)) :
    BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight t (η_ V (Vᘁ : D)) (ε_ U (Uᘁ : D)))
          (η_ T (Tᘁ : D)) (ε_ B (Bᘁ : D)))
        (crossMap p (Bᘁ : D) V) (η_ B (Bᘁ : D)) (leftEv V) =
      BookPicture.turnRight
        (BookPicture.turnRight t
            (cupPair (pivotalTwist D pivotalIso pivotalIso_naturality) V true)
            (capPair (pivotalTwist D pivotalIso pivotalIso_naturality) U true) ≫
          crossMap p (signedObj (B, true)) (signedObj (V, false)))
        (cupPair (pivotalTwist D pivotalIso pivotalIso_naturality) T true)
        (capPair (pivotalTwist D pivotalIso pivotalIso_naturality) V false) := by
  rw [capPair_false]
  refine BookPicture.saddleTurned_eq_turnRight_crossMap p (a := T) (b := V) (c := U) (d := B)
    t _ _ _ _ _ _ ?_
  calc _ = 𝟙 _ ⊗≫ (η_ B (Bᘁ : D) ▷ B ⊗≫ B ◁ ε_ B (Bᘁ : D)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end DefectTQFT.SurgeryHQFT

namespace DefectTQFT.SurgeryHQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (V W : D) (e f : Bool) (a d : D × Bool)

private theorem saddleCup_local {p : Bool}
    (t : signedObj a ⊗ signedObj (W, f) ⟶ signedObj d ⊗ signedObj (V, !e)) :
    spanMap signedObj [a] [] [(W, f), (W, !f)] [(V, e)]
        ((valuation θ W).gen (.cup f) : listObj signedObj [] ⟶
          listObj signedObj [(W, f), (W, !f)]) ≫
      spanMap signedObj [] [a, (W, f)] [d, (V, !e)] [(W, !f), (V, e)]
        ((tensorListIso signedObj [a, (W, f)]).inv ≫ t ≫
          (tensorListIso signedObj [d, (V, !e)]).hom) ≫
      crossSlab [d] p (V, !e) (W, !f) [(V, e)] ≫
      spanMap signedObj [d, (W, !f)] [(V, !e), (V, e)] [] []
        ((valuation θ V).gen (.cap e) : listObj signedObj [(V, !e), (V, e)] ⟶
          listObj signedObj []) =
      (tensorListIso signedObj [a, (V, e)]).inv ≫
        BookPicture.saddle t (crossMap p (signedObj (V, e)) (signedObj (W, f))) (cupPair θ W f)
          (capPair θ V e) ≫
        (tensorListIso signedObj [d, (W, !f)]).hom := by
  erw [BookPicture.saddle_eq_cup_crossMap p t (cupPair θ W f) (capPair θ V e)]
  have hc : ((valuation θ W).gen (.cup f) : listObj signedObj [] ⟶
      listObj signedObj [(W, f), (W, !f)]) =
      cupPair θ W f ≫ signedObj (W, f) ◁ (ρ_ (signedObj (W, !f))).inv := rfl
  have hv : ((valuation θ V).gen (.cap e) : listObj signedObj [(V, !e), (V, e)] ⟶
      listObj signedObj []) =
      signedObj (V, !e) ◁ (ρ_ (signedObj (V, e))).hom ≫ capPair θ V e := rfl
  rw [hc, hv]
  generalize cupPair θ W f = cv
  generalize capPair θ V e = ev
  dsimp [spanMap, crossSlab, passMap, listWhiskerLeft, tensorListIso, tensorListCons,
    Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
  rw [crossMap_tensor_right, crossMap_unit_right]
  simp
  monoidal

end DefectTQFT.SurgeryHQFT

namespace RibbonGraphB.Diagram

open DefectTQFT DefectTQFT.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {S : Finset (ℝ × ℝ)}
  {L : Set ℝ} {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ : D.Row} {Lc Rc : List (C × Bool)}
  {a b d y t : C × Bool} {T U V W : C} (e f : Bool)

/-- A crossing and then a coupon on the same places are one coupon. -/
theorem hasSlabValue_crossing_coupon {x : Bool}
    {g : signedObj t ⊗ signedObj y ⟶ signedObj a ⊗ signedObj b}
    {u₀ : P₀.word = Lc ++ y :: t :: Rc} {v₁ : P₁.word = Lc ++ t :: y :: Rc}
    {u₁ : P₁.word = Lc ++ ([t, y] ++ Rc)} {v₂ : P₂.word = Lc ++ ([a, b] ++ Rc)}
    (hcross : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      crossSlab Lc x y t Rc ≫ (castIso signedObj v₁).inv))
    (hcoupon : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      couponSlab Lc [t, y] [a, b] Rc g ≫ (castIso signedObj v₂).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L)
    (h₂ : P₂.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height)
    (p : P₀.word = Lc ++ ([y, t] ++ Rc)) (q : P₂.word = Lc ++ ([a, b] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₂ ((castIso signedObj p).hom ≫
      couponSlab Lc [y, t] [a, b] Rc (crossMap x (signedObj y) (signedObj t) ≫ g) ≫
      (castIso signedObj q).inv) := by
  have h := hcross.trans hcoupon h₁ h₀ h₂ hL h₀₁ h₁₂
  convert h using 1
  rw [← crossSlab_comp_couponSlab Lc Rc x g]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]

/-- A coupon and then a crossing on the same places are one coupon. -/
theorem hasSlabValue_coupon_crossing {x : Bool}
    {g : signedObj a ⊗ signedObj b ⟶ signedObj y ⊗ signedObj t}
    {u₀ : P₀.word = Lc ++ ([a, b] ++ Rc)} {v₁ : P₁.word = Lc ++ ([y, t] ++ Rc)}
    {u₁ : P₁.word = Lc ++ y :: t :: Rc} {v₂ : P₂.word = Lc ++ t :: y :: Rc}
    (hcoupon : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      couponSlab Lc [a, b] [y, t] Rc g ≫ (castIso signedObj v₁).inv))
    (hcross : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      crossSlab Lc x y t Rc ≫ (castIso signedObj v₂).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L)
    (h₂ : P₂.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height)
    (p : P₀.word = Lc ++ ([a, b] ++ Rc)) (q : P₂.word = Lc ++ ([t, y] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₂ ((castIso signedObj p).hom ≫
      couponSlab Lc [a, b] [t, y] Rc (g ≫ crossMap x (signedObj y) (signedObj t)) ≫
      (castIso signedObj q).inv) := by
  have h := hcoupon.trans hcross h₁ h₀ h₂ hL h₀₁ h₁₂
  convert h using 1
  rw [← couponSlab_comp_crossSlab Lc Rc x g]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]

/-- **A saddle with the cup beside the coupon**: a cup between two strands, the coupon, a crossing
above it, a cap on the right. -/
theorem hasSlabValue_cupBeside {x : Bool}
    {s : signedObj a ⊗ signedObj (W, f) ⟶ signedObj d ⊗ signedObj (V, !e)}
    {u₀ : P₀.word = (Lc ++ [a]) ++ ([] ++ ([(V, e)] ++ Rc))}
    {v₁ : P₁.word = (Lc ++ [a]) ++ ([(W, f), (W, !f)] ++ ([(V, e)] ++ Rc))}
    {u₁ : P₁.word = Lc ++ ([a, (W, f)] ++ ([(W, !f), (V, e)] ++ Rc))}
    {v₂ : P₂.word = Lc ++ ([d, (V, !e)] ++ ([(W, !f), (V, e)] ++ Rc))}
    {u₂ : P₂.word = (Lc ++ [d]) ++ (V, !e) :: (W, !f) :: ([(V, e)] ++ Rc)}
    {v₃ : P₃.word = (Lc ++ [d]) ++ (W, !f) :: (V, !e) :: ([(V, e)] ++ Rc)}
    {u₃ : P₃.word = (Lc ++ [d, (W, !f)]) ++ ([(V, !e), (V, e)] ++ Rc)}
    {v₄ : P₄.word = (Lc ++ [d, (W, !f)]) ++ ([] ++ Rc)}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ (Lc ++ [a]) W f ([(V, e)] ++ Rc) ≫ (castIso signedObj v₁).inv))
    (hcoupon : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      couponSlab Lc [a, (W, f)] [d, (V, !e)] ([(W, !f), (V, e)] ++ Rc) s ≫
        (castIso signedObj v₂).inv))
    (hcross : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      crossSlab (Lc ++ [d]) x (V, !e) (W, !f) ([(V, e)] ++ Rc) ≫ (castIso signedObj v₃).inv))
    (hcap : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      capSlab θ (Lc ++ [d, (W, !f)]) V e Rc ≫ (castIso signedObj v₄).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height)
    (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height) (h₃₄ : P₃.height < P₄.height)
    (p : P₀.word = Lc ++ ([a, (V, e)] ++ Rc)) (q : P₄.word = Lc ++ ([d, (W, !f)] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₄ ((castIso signedObj p).hom ≫
      couponSlab Lc [a, (V, e)] [d, (W, !f)] Rc
        (BookPicture.saddle s (crossMap x (signedObj (V, e)) (signedObj (W, f))) (cupPair θ W f)
          (capPair θ V e)) ≫
      (castIso signedObj q).inv) := by
  have h := ((hcup.trans hcoupon h₁ h₀ (Or.inr h₂) hL h₀₁ h₁₂).trans hcross h₂ h₀ (Or.inr h₃) hL
    (h₀₁.trans h₁₂) h₂₃).trans hcap h₃ h₀ h₄ hL ((h₀₁.trans h₁₂).trans h₂₃) h₃₄
  convert h using 1
  have e₀ : cupSlab θ (Lc ++ [a]) W f ([(V, e)] ++ Rc) = _ :=
    spanMap_nest (Lc := Lc) (l := [a]) (a := []) (b := [(W, f), (W, !f)]) (Rc := Rc)
      (r := [(V, e)]) (U := [a, (V, e)]) (V := [a, (W, f), (W, !f), (V, e)]) _ _ rfl rfl rfl rfl
  have e₁ : couponSlab Lc [a, (W, f)] [d, (V, !e)] ([(W, !f), (V, e)] ++ Rc) s = _ :=
    spanMap_nest (Lc := Lc) (l := []) (a := [a, (W, f)]) (b := [d, (V, !e)]) (Rc := Rc)
      (r := [(W, !f), (V, e)]) (U := [a, (W, f), (W, !f), (V, e)])
      (V := [d, (V, !e), (W, !f), (V, e)]) _ _ (List.append_nil Lc).symm rfl rfl rfl
  have e₂ : crossSlab (Lc ++ [d]) x (V, !e) (W, !f) ([(V, e)] ++ Rc) = _ :=
    (crossSlab_eq_spanMap (Lc ++ [d]) x (V, !e) (W, !f) ([(V, e)] ++ Rc)).trans
      (spanMap_nest (Lc := Lc) (l := [d]) (a := [(V, !e), (W, !f)]) (b := [(W, !f), (V, !e)])
        (Rc := Rc) (r := [(V, e)]) (U := [d, (V, !e), (W, !f), (V, e)])
        (V := [d, (W, !f), (V, !e), (V, e)]) _ _ rfl rfl rfl rfl)
  have e₃ : capSlab θ (Lc ++ [d, (W, !f)]) V e Rc = _ :=
    spanMap_nest (Lc := Lc) (l := [d, (W, !f)]) (a := [(V, !e), (V, e)]) (b := []) (Rc := Rc)
      (r := []) (U := [d, (W, !f), (V, !e), (V, e)]) (V := [d, (W, !f)]) _ _ rfl rfl rfl rfl
  rw [e₀, e₁, e₂, e₃]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans,
    castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (castIso signedObj p).hom ≫ spanMap signedObj Lc _ _ Rc _ ≫ _ = _
  erw [← saddleCup_local θ V W e f a d s, crossSlab_eq_spanMap, ← spanMap_comp, ← spanMap_comp,
    ← spanMap_comp]
  simp only [Category.assoc]
  rfl

/-- **The saddle of a flip**: a crossing, a cup beside the coupon, the coupon, a crossing above
it, a cap. -/
theorem hasSlabValue_saddleCup {x x' : Bool}
    {s : signedObj a ⊗ signedObj (W, f) ⟶ signedObj d ⊗ signedObj (V, !e)}
    {u₀ : P₀.word = Lc ++ (V, e) :: a :: Rc} {v₁ : P₁.word = Lc ++ a :: (V, e) :: Rc}
    {u₁ : P₁.word = (Lc ++ [a]) ++ ([] ++ ([(V, e)] ++ Rc))}
    {v₂ : P₂.word = (Lc ++ [a]) ++ ([(W, f), (W, !f)] ++ ([(V, e)] ++ Rc))}
    {u₂ : P₂.word = Lc ++ ([a, (W, f)] ++ ([(W, !f), (V, e)] ++ Rc))}
    {v₃ : P₃.word = Lc ++ ([d, (V, !e)] ++ ([(W, !f), (V, e)] ++ Rc))}
    {u₃ : P₃.word = (Lc ++ [d]) ++ (V, !e) :: (W, !f) :: ([(V, e)] ++ Rc)}
    {v₄ : P₄.word = (Lc ++ [d]) ++ (W, !f) :: (V, !e) :: ([(V, e)] ++ Rc)}
    {u₄ : P₄.word = (Lc ++ [d, (W, !f)]) ++ ([(V, !e), (V, e)] ++ Rc)}
    {v₅ : P₅.word = (Lc ++ [d, (W, !f)]) ++ ([] ++ Rc)}
    (hbelow : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      crossSlab Lc x (V, e) a Rc ≫ (castIso signedObj v₁).inv))
    (hcup : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      cupSlab θ (Lc ++ [a]) W f ([(V, e)] ++ Rc) ≫ (castIso signedObj v₂).inv))
    (hcoupon : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      couponSlab Lc [a, (W, f)] [d, (V, !e)] ([(W, !f), (V, e)] ++ Rc) s ≫
        (castIso signedObj v₃).inv))
    (hcross : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      crossSlab (Lc ++ [d]) x' (V, !e) (W, !f) ([(V, e)] ++ Rc) ≫ (castIso signedObj v₄).inv))
    (hcap : HasSlabValue hθ D S L P₄ P₅ ((castIso signedObj u₄).hom ≫
      capSlab θ (Lc ++ [d, (W, !f)]) V e Rc ≫ (castIso signedObj v₅).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ L) (h₅ : P₅.height ∈ insert 1 L)
    (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height)
    (h₃₄ : P₃.height < P₄.height) (h₄₅ : P₄.height < P₅.height)
    (p : P₀.word = Lc ++ ([(V, e), a] ++ Rc)) (q : P₅.word = Lc ++ ([d, (W, !f)] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₅ ((castIso signedObj p).hom ≫
      couponSlab Lc [(V, e), a] [d, (W, !f)] Rc
        (crossMap x (signedObj (V, e)) (signedObj a) ≫
          BookPicture.saddle s (crossMap x' (signedObj (V, e)) (signedObj (W, f))) (cupPair θ W f)
            (capPair θ V e)) ≫
      (castIso signedObj q).inv) :=
  hasSlabValue_crossing_coupon hbelow
    (hasSlabValue_cupBeside e f hcup hcoupon hcross hcap hL (Or.inr h₁) h₂ h₃ h₄ h₅ h₁₂ h₂₃ h₃₄
      h₄₅ v₁ q)
    hL h₀ h₁ h₅ h₀₁ (((h₁₂.trans h₂₃).trans h₃₄).trans h₄₅) p q

/-- **The saddle of a flip from the other side**: a cup, a crossing, the coupon, a cap, a crossing
above. -/
theorem hasSlabValue_saddleCupBack {x x' : Bool}
    {s : signedObj a ⊗ signedObj (W, f) ⟶ signedObj d ⊗ signedObj (V, !e)}
    {u₀ : P₀.word = (Lc ++ [a, (V, e)]) ++ ([] ++ Rc)}
    {v₁ : P₁.word = (Lc ++ [a, (V, e)]) ++ ([(W, f), (W, !f)] ++ Rc)}
    {u₁ : P₁.word = (Lc ++ [a]) ++ (V, e) :: (W, f) :: ([(W, !f)] ++ Rc)}
    {v₂ : P₂.word = (Lc ++ [a]) ++ (W, f) :: (V, e) :: ([(W, !f)] ++ Rc)}
    {u₂ : P₂.word = Lc ++ ([a, (W, f)] ++ ([(V, e), (W, !f)] ++ Rc))}
    {v₃ : P₃.word = Lc ++ ([d, (V, !e)] ++ ([(V, e), (W, !f)] ++ Rc))}
    {u₃ : P₃.word = (Lc ++ [d]) ++ ([(V, !e), (V, e)] ++ ([(W, !f)] ++ Rc))}
    {v₄ : P₄.word = (Lc ++ [d]) ++ ([] ++ ([(W, !f)] ++ Rc))}
    {u₄ : P₄.word = Lc ++ d :: (W, !f) :: Rc} {v₅ : P₅.word = Lc ++ (W, !f) :: d :: Rc}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ (Lc ++ [a, (V, e)]) W f Rc ≫ (castIso signedObj v₁).inv))
    (hcross : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      crossSlab (Lc ++ [a]) x' (V, e) (W, f) ([(W, !f)] ++ Rc) ≫ (castIso signedObj v₂).inv))
    (hcoupon : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      couponSlab Lc [a, (W, f)] [d, (V, !e)] ([(V, e), (W, !f)] ++ Rc) s ≫
        (castIso signedObj v₃).inv))
    (hcap : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      capSlab θ (Lc ++ [d]) V e ([(W, !f)] ++ Rc) ≫ (castIso signedObj v₄).inv))
    (habove : HasSlabValue hθ D S L P₄ P₅ ((castIso signedObj u₄).hom ≫
      crossSlab Lc x d (W, !f) Rc ≫ (castIso signedObj v₅).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ L) (h₅ : P₅.height ∈ insert 1 L)
    (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height)
    (h₃₄ : P₃.height < P₄.height) (h₄₅ : P₄.height < P₅.height)
    (p : P₀.word = Lc ++ ([a, (V, e)] ++ Rc)) (q : P₅.word = Lc ++ ([(W, !f), d] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₅ ((castIso signedObj p).hom ≫
      couponSlab Lc [a, (V, e)] [(W, !f), d] Rc
        (BookPicture.saddle s (crossMap x' (signedObj (V, e)) (signedObj (W, f))) (cupPair θ W f)
            (capPair θ V e) ≫
          crossMap x (signedObj d) (signedObj (W, !f))) ≫
      (castIso signedObj q).inv) :=
  hasSlabValue_coupon_crossing
    (hasSlabValue_saddle e f hcup hcross hcoupon hcap hL h₀ h₁ h₂ h₃ (Or.inr h₄) h₀₁ h₁₂ h₂₃ h₃₄
      p u₄)
    habove hL h₀ h₄ h₅ (((h₀₁.trans h₁₂).trans h₂₃).trans h₃₄) h₄₅ p q

variable (g h : Bool)

/-- **Two turns to the left with crossings**: a crossing, a cup, a crossing, a second cup, the
coupon, two caps. -/
theorem hasSlabValue_saddleTurns {x x' : Bool}
    {s : signedObj (U, !g) ⊗ signedObj b ⟶ signedObj (T, !h) ⊗ signedObj (V, !!f)}
    {u₀ : P₀.word = Lc ++ (T, h) :: b :: Rc} {v₁ : P₁.word = Lc ++ b :: (T, h) :: Rc}
    {u₁ : P₁.word = Lc ++ ([] ++ ([b, (T, h)] ++ Rc))}
    {v₂ : P₂.word = Lc ++ ([(V, f), (V, !f)] ++ ([b, (T, h)] ++ Rc))}
    {u₂ : P₂.word = (Lc ++ [(V, f)]) ++ (V, !f) :: b :: ([(T, h)] ++ Rc)}
    {v₃ : P₃.word = (Lc ++ [(V, f)]) ++ b :: (V, !f) :: ([(T, h)] ++ Rc)}
    {u₃ : P₃.word = (Lc ++ [(V, f)]) ++ ([] ++ ([b, (V, !f)] ++ ([(T, h)] ++ Rc)))}
    {v₄ : P₄.word = (Lc ++ [(V, f)]) ++
      ([(U, g), (U, !g)] ++ ([b, (V, !f)] ++ ([(T, h)] ++ Rc)))}
    {u₄ : P₄.word = ((Lc ++ [(V, f)]) ++ [(U, g)]) ++
      ([(U, !g), b] ++ ([(V, !f)] ++ ([(T, h)] ++ Rc)))}
    {v₅ : P₅.word = ((Lc ++ [(V, f)]) ++ [(U, g)]) ++
      ([(T, !h), (V, !!f)] ++ ([(V, !f)] ++ ([(T, h)] ++ Rc)))}
    {u₅ : P₅.word = ((Lc ++ [(V, f)]) ++ [(U, g), (T, !h)]) ++
      ([(V, !!f), (V, !f)] ++ ([(T, h)] ++ Rc))}
    {v₆ : P₆.word = ((Lc ++ [(V, f)]) ++ [(U, g), (T, !h)]) ++ ([] ++ ([(T, h)] ++ Rc))}
    {u₆ : P₆.word = (Lc ++ [(V, f), (U, g)]) ++ ([(T, !h), (T, h)] ++ Rc)}
    {v₇ : P₇.word = (Lc ++ [(V, f), (U, g)]) ++ ([] ++ Rc)}
    (hbelow : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      crossSlab Lc x (T, h) b Rc ≫ (castIso signedObj v₁).inv))
    (hcup : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      cupSlab θ Lc V f ([b, (T, h)] ++ Rc) ≫ (castIso signedObj v₂).inv))
    (hcross : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      crossSlab (Lc ++ [(V, f)]) x' (V, !f) b ([(T, h)] ++ Rc) ≫ (castIso signedObj v₃).inv))
    (hcup' : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      cupSlab θ (Lc ++ [(V, f)]) U g ([b, (V, !f)] ++ ([(T, h)] ++ Rc)) ≫
        (castIso signedObj v₄).inv))
    (hcoupon : HasSlabValue hθ D S L P₄ P₅ ((castIso signedObj u₄).hom ≫
      couponSlab ((Lc ++ [(V, f)]) ++ [(U, g)]) [(U, !g), b] [(T, !h), (V, !!f)]
        ([(V, !f)] ++ ([(T, h)] ++ Rc)) s ≫ (castIso signedObj v₅).inv))
    (hcap' : HasSlabValue hθ D S L P₅ P₆ ((castIso signedObj u₅).hom ≫
      capSlab θ ((Lc ++ [(V, f)]) ++ [(U, g), (T, !h)]) V (!f) ([(T, h)] ++ Rc) ≫
        (castIso signedObj v₆).inv))
    (hcap : HasSlabValue hθ D S L P₆ P₇ ((castIso signedObj u₆).hom ≫
      capSlab θ (Lc ++ [(V, f), (U, g)]) T h Rc ≫ (castIso signedObj v₇).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ L) (h₅ : P₅.height ∈ L) (h₆ : P₆.height ∈ L)
    (h₇ : P₇.height ∈ insert 1 L)
    (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height)
    (h₃₄ : P₃.height < P₄.height) (h₄₅ : P₄.height < P₅.height) (h₅₆ : P₅.height < P₆.height)
    (h₆₇ : P₆.height < P₇.height)
    (p : P₀.word = Lc ++ ([(T, h), b] ++ Rc)) (q : P₇.word = Lc ++ ([(V, f), (U, g)] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₇ ((castIso signedObj p).hom ≫
      couponSlab Lc [(T, h), b] [(V, f), (U, g)] Rc
        (crossMap x (signedObj (T, h)) (signedObj b) ≫
          BookPicture.turnLeft
            (crossMap x' (signedObj (V, !f)) (signedObj b) ≫
              BookPicture.turnLeft s (cupPair θ U g) (capPair θ V (!f)))
            (cupPair θ V f) (capPair θ T h)) ≫
      (castIso signedObj q).inv) :=
  have q₆ : P₆.word = (Lc ++ [(V, f)]) ++ ([(U, g), (T, !h)] ++ ([(T, h)] ++ Rc)) :=
    v₆.trans (by simp)
  have inner := hasSlabValue_turnLeft (!f) g hcup' hcoupon hcap' hL (Or.inr h₃) h₄ h₅ (Or.inr h₆)
    h₃₄ h₄₅ h₅₆ v₃ q₆
  have middle := hasSlabValue_crossing_coupon hcross inner hL (Or.inr h₂) h₃ (Or.inr h₆) h₂₃
    ((h₃₄.trans h₄₅).trans h₅₆) u₂ q₆
  hasSlabValue_crossing_coupon hbelow
    (hasSlabValue_turnLeft h f hcup middle hcap hL (Or.inr h₁) h₂ h₆ h₇ h₁₂
      (((h₂₃.trans h₃₄).trans h₄₅).trans h₅₆) h₆₇ v₁ q)
    hL h₀ h₁ h₇ h₀₁ (((((h₁₂.trans h₂₃).trans h₃₄).trans h₄₅).trans h₅₆).trans h₆₇) p q

/-- **Two turns to the right with crossings**: two cups, the coupon, a cap, a crossing, a second
cap, a crossing. -/
theorem hasSlabValue_saddleTurnsBack {x x' : Bool}
    {s : signedObj (T, h) ⊗ signedObj (V, g) ⟶ signedObj (U, e) ⊗ signedObj b}
    {u₀ : P₀.word = (Lc ++ [(V, !!g), (U, !e)]) ++ ([] ++ Rc)}
    {v₁ : P₁.word = (Lc ++ [(V, !!g), (U, !e)]) ++ ([(T, h), (T, !h)] ++ Rc)}
    {u₁ : P₁.word = ((Lc ++ [(V, !!g)]) ++ [(U, !e), (T, h)]) ++ ([] ++ ([(T, !h)] ++ Rc))}
    {v₂ : P₂.word = ((Lc ++ [(V, !!g)]) ++ [(U, !e), (T, h)]) ++
      ([(V, g), (V, !g)] ++ ([(T, !h)] ++ Rc))}
    {u₂ : P₂.word = ((Lc ++ [(V, !!g)]) ++ [(U, !e)]) ++
      ([(T, h), (V, g)] ++ ([(V, !g)] ++ ([(T, !h)] ++ Rc)))}
    {v₃ : P₃.word = ((Lc ++ [(V, !!g)]) ++ [(U, !e)]) ++
      ([(U, e), b] ++ ([(V, !g)] ++ ([(T, !h)] ++ Rc)))}
    {u₃ : P₃.word = (Lc ++ [(V, !!g)]) ++
      ([(U, !e), (U, e)] ++ ([b, (V, !g)] ++ ([(T, !h)] ++ Rc)))}
    {v₄ : P₄.word = (Lc ++ [(V, !!g)]) ++ ([] ++ ([b, (V, !g)] ++ ([(T, !h)] ++ Rc)))}
    {u₄ : P₄.word = (Lc ++ [(V, !!g)]) ++ b :: (V, !g) :: ([(T, !h)] ++ Rc)}
    {v₅ : P₅.word = (Lc ++ [(V, !!g)]) ++ (V, !g) :: b :: ([(T, !h)] ++ Rc)}
    {u₅ : P₅.word = Lc ++ ([(V, !!g), (V, !g)] ++ ([b, (T, !h)] ++ Rc))}
    {v₆ : P₆.word = Lc ++ ([] ++ ([b, (T, !h)] ++ Rc))}
    {u₆ : P₆.word = Lc ++ b :: (T, !h) :: Rc} {v₇ : P₇.word = Lc ++ (T, !h) :: b :: Rc}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ (Lc ++ [(V, !!g), (U, !e)]) T h Rc ≫ (castIso signedObj v₁).inv))
    (hcup' : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      cupSlab θ ((Lc ++ [(V, !!g)]) ++ [(U, !e), (T, h)]) V g ([(T, !h)] ++ Rc) ≫
        (castIso signedObj v₂).inv))
    (hcoupon : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      couponSlab ((Lc ++ [(V, !!g)]) ++ [(U, !e)]) [(T, h), (V, g)] [(U, e), b]
        ([(V, !g)] ++ ([(T, !h)] ++ Rc)) s ≫ (castIso signedObj v₃).inv))
    (hcap' : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      capSlab θ (Lc ++ [(V, !!g)]) U e ([b, (V, !g)] ++ ([(T, !h)] ++ Rc)) ≫
        (castIso signedObj v₄).inv))
    (hcross : HasSlabValue hθ D S L P₄ P₅ ((castIso signedObj u₄).hom ≫
      crossSlab (Lc ++ [(V, !!g)]) x' b (V, !g) ([(T, !h)] ++ Rc) ≫
        (castIso signedObj v₅).inv))
    (hcap : HasSlabValue hθ D S L P₅ P₆ ((castIso signedObj u₅).hom ≫
      capSlab θ Lc V (!g) ([b, (T, !h)] ++ Rc) ≫ (castIso signedObj v₆).inv))
    (habove : HasSlabValue hθ D S L P₆ P₇ ((castIso signedObj u₆).hom ≫
      crossSlab Lc x b (T, !h) Rc ≫ (castIso signedObj v₇).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ L) (h₅ : P₅.height ∈ L) (h₆ : P₆.height ∈ L)
    (h₇ : P₇.height ∈ insert 1 L)
    (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height)
    (h₃₄ : P₃.height < P₄.height) (h₄₅ : P₄.height < P₅.height) (h₅₆ : P₅.height < P₆.height)
    (h₆₇ : P₆.height < P₇.height)
    (p : P₀.word = Lc ++ ([(V, !!g), (U, !e)] ++ Rc))
    (q : P₇.word = Lc ++ ([(T, !h), b] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₇ ((castIso signedObj p).hom ≫
      couponSlab Lc [(V, !!g), (U, !e)] [(T, !h), b] Rc
        (BookPicture.turnRight
            (BookPicture.turnRight s (cupPair θ V g) (capPair θ U e) ≫
              crossMap x' (signedObj b) (signedObj (V, !g)))
            (cupPair θ T h) (capPair θ V (!g)) ≫
          crossMap x (signedObj b) (signedObj (T, !h))) ≫
      (castIso signedObj q).inv) :=
  have p₁ : P₁.word = (Lc ++ [(V, !!g)]) ++ ([(U, !e), (T, h)] ++ ([(T, !h)] ++ Rc)) :=
    v₁.trans (by simp)
  have inner := hasSlabValue_turnRight e g hcup' hcoupon hcap' hL (Or.inr h₁) h₂ h₃ (Or.inr h₄)
    h₁₂ h₂₃ h₃₄ p₁ u₄
  have middle := hasSlabValue_coupon_crossing inner hcross hL (Or.inr h₁) h₄ (Or.inr h₅)
    ((h₁₂.trans h₂₃).trans h₃₄) h₄₅ p₁ v₅
  hasSlabValue_coupon_crossing
    (hasSlabValue_turnRight (!g) h hcup middle hcap hL h₀ h₁ h₅ (Or.inr h₆) h₀₁
      (((h₁₂.trans h₂₃).trans h₃₄).trans h₄₅) h₅₆ p u₆)
    habove hL h₀ h₆ h₇ (((((h₀₁.trans h₁₂).trans h₂₃).trans h₃₄).trans h₄₅).trans h₅₆) h₆₇ p q

end RibbonGraphB.Diagram

end
