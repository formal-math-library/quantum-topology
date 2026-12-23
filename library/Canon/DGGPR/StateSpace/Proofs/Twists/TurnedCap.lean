/-
The form of a coupon on linking feet with a kink on one of them.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Trace
import Canon.DGGPR.StateSpace.Proofs.LoopLegs

/-!
# Kinks on linking feet

A kink on the front linking foot at a hole becomes, through the legs and the pairing, a
transpose of the twist of the coend in that factor of the power round the holes.  So the form of
a turned coupon on the linking feet is that of the coupon after this transpose.

## Main definitions

* `FieldTheoryResults.DGGPR.footTurn`: the kink on one front linking foot.

## Main results

* `FieldTheoryResults.DGGPR.linkCoupon_footTurn`: the form of the turned coupon.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot footColour holeRow linkRow linkPair holeLegs linkLegs
  nestedPower nestedPairing)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Powers

variable {F : C} (M : F ≅ F)

/-- An automorphism in the last factor, read before it joins. -/
theorem powSnoc_comp_atFactor_last : ∀ n : ℕ,
    (powSnoc F n).hom ≫ (BraidRep.atFactor M (n + 1) (Fin.last n)).hom =
      BraidRep.tensorPow F n ◁ M.hom ≫ (powSnoc F n).hom
  | 0 => by
    show ((λ_ F).hom ≫ (ρ_ F).inv) ≫ M.hom ▷ 𝟙_ C = 𝟙_ C ◁ M.hom ≫ (λ_ F).hom ≫ (ρ_ F).inv
    simp
  | n + 1 => by
    show ((α_ F (BraidRep.tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom) ≫
        F ◁ (BraidRep.atFactor M (n + 1) (Fin.last n)).hom =
      (F ⊗ BraidRep.tensorPow F n) ◁ M.hom ≫
        (α_ F (BraidRep.tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, powSnoc_comp_atFactor_last n]
    simp

/-- An automorphism in another factor, read before the last joins. -/
theorem powSnoc_comp_atFactor_castSucc : ∀ (n : ℕ) (l : Fin n),
    (powSnoc F n).hom ≫ (BraidRep.atFactor M (n + 1) l.castSucc).hom =
      (BraidRep.atFactor M n l).hom ▷ F ≫ (powSnoc F n).hom
  | 0, l => l.elim0
  | n + 1, l => by
    refine Fin.cases ?_ (fun m => ?_) l
    · show ((α_ F (BraidRep.tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom) ≫
          M.hom ▷ BraidRep.tensorPow F (n + 1) =
        (M.hom ▷ BraidRep.tensorPow F n) ▷ F ≫
          (α_ F (BraidRep.tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom
      rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]
    · show ((α_ F (BraidRep.tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom) ≫
          F ◁ (BraidRep.atFactor M (n + 1) m.castSucc).hom =
        (F ◁ (BraidRep.atFactor M n m).hom) ▷ F ≫
          (α_ F (BraidRep.tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, powSnoc_comp_atFactor_castSucc n m]
      simp

/-- An automorphism in the last factor, on the power bracketed to the left. -/
theorem powIso_conj_last (n : ℕ) :
    (powIso F (n + 1)).hom ≫ (BraidRep.atFactor M (n + 1) (Fin.last n)).hom ≫
        (powIso F (n + 1)).inv = GluingPattern.tensorPow F n ◁ M.hom := by
  show ((powIso F n).hom ▷ F ≫ (powSnoc F n).hom) ≫ _ ≫
    ((powSnoc F n).inv ≫ (powIso F n).inv ▷ F) = _
  rw [Category.assoc, ← Category.assoc (powSnoc F n).hom, powSnoc_comp_atFactor_last,
    Category.assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, hom_inv_whiskerRight,
    Category.comp_id]

/-- An automorphism in another factor, on the power bracketed to the left. -/
theorem powIso_conj_castSucc (n : ℕ) (l : Fin n) :
    (powIso F (n + 1)).hom ≫ (BraidRep.atFactor M (n + 1) l.castSucc).hom ≫
        (powIso F (n + 1)).inv =
      ((powIso F n).hom ≫ (BraidRep.atFactor M n l).hom ≫ (powIso F n).inv) ▷ F := by
  show ((powIso F n).hom ▷ F ≫ (powSnoc F n).hom) ≫ _ ≫
    ((powSnoc F n).inv ≫ (powIso F n).inv ▷ F) = _
  rw [Category.assoc, ← Category.assoc (powSnoc F n).hom, powSnoc_comp_atFactor_castSucc,
    Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, comp_whiskerRight]

end Powers

variable (θ : 𝟭 C ≅ 𝟭 C)

section Feet

variable [RightRigidCategory C]

/-- **The kink on the front linking foot at a hole.** -/
def footTurn (X Y : ℕ → C) : (n : ℕ) → Fin n →
    (labelObj (footColour X Y) (linkRow n) ⟶ labelObj (footColour X Y) (linkRow n))
  | 0, j => j.elim0
  | n + 1, j => Fin.lastCases
      ((((Y n)ᘁ : C) ◁ θ.hom.app (Y n)) ▷ labelObj (footColour X Y) (linkRow n))
      (fun l => labelObj (footColour X Y) (linkPair n) ◁ footTurn X Y n l) j

/-- The kink on the front foot at the last hole. -/
theorem footTurn_last (X Y : ℕ → C) (n : ℕ) :
    footTurn θ X Y (n + 1) (Fin.last n) =
      (((Y n)ᘁ : C) ◁ θ.hom.app (Y n)) ▷ labelObj (footColour X Y) (linkRow n) := by
  unfold footTurn
  exact Fin.lastCases_last ..

/-- The kink on the front foot at an earlier hole. -/
theorem footTurn_castSucc (X Y : ℕ → C) (n : ℕ) (l : Fin n) :
    footTurn θ X Y (n + 1) l.castSucc =
      labelObj (footColour X Y) (linkPair n) ◁ footTurn θ X Y n l := by
  rw [footTurn]
  exact Fin.lastCases_castSucc ..

section Pairing

variable {F : C} {i : ∀ Z : C, (Zᘁ : C) ⊗ Z ⟶ F} {T B : F ≅ F} {w : F ⊗ F ⟶ 𝟙_ C}

/-- **The kink on a front linking foot passes the pairing** as a transpose of the twist of the
coend. -/
theorem footTurn_comp_nestedPairing
    (hT : ∀ Z : C, i Z ≫ T.hom = (Zᘁ : C) ◁ θ.hom.app Z ≫ i Z)
    (hw : T.hom ▷ F ≫ w = F ◁ B.hom ≫ w) (X Y : ℕ → C) : ∀ (n : ℕ) (j : Fin n),
    (footTurn θ X Y n j ≫ linkLegs X Y i n) ▷ GluingPattern.tensorPow F n ≫ nestedPairing w n =
      labelObj (footColour X Y) (linkRow n) ◁
          ((powIso F n).hom ≫ (BraidRep.atFactor B n j).hom ≫ (powIso F n).inv) ≫
        linkLegs X Y i n ▷ GluingPattern.tensorPow F n ≫ nestedPairing w n
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · rw [powIso_conj_last, footTurn_last]
      have key : ∀ {P R N G : C} (a : P ⟶ P) (f : P ⟶ F) (l : R ⟶ N) (p : N ⊗ G ⟶ 𝟙_ C),
          a ≫ f = f ≫ T.hom →
            (a ▷ R ≫ (f ⊗ₘ l)) ▷ (G ⊗ F) ≫ (α_ F N (G ⊗ F)).hom ≫
                F ◁ ((α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom) ≫ w =
              (P ⊗ R) ◁ (G ◁ B.hom) ≫ (f ⊗ₘ l) ▷ (G ⊗ F) ≫ (α_ F N (G ⊗ F)).hom ≫
                F ◁ ((α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom) ≫ w := by
        intro P R N G a f l p ha
        have hq : ((α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom) ≫ B.hom =
            N ◁ (G ◁ B.hom) ≫ (α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom := by
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            leftUnitor_naturality]
          simp
        have e : a ▷ R ≫ (f ⊗ₘ l) = (f ⊗ₘ l) ≫ T.hom ▷ N := by
          rw [← tensorHom_id a, tensorHom_comp_tensorHom, ha, ← tensorHom_id,
            tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
        rw [e, comp_whiskerRight_assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, hw, ← MonoidalCategory.whiskerLeft_comp_assoc F, hq,
          whisker_exchange_assoc, associator_naturality_right_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact key _ _ _ _ (hT (Y n)).symm
    · rw [powIso_conj_castSucc, footTurn_castSucc]
      have key : ∀ {P R N G : C} (f : P ⟶ F) (a : R ⟶ R) (l : R ⟶ N) (b : G ⟶ G)
          (p : N ⊗ G ⟶ 𝟙_ C), (a ≫ l) ▷ G ≫ p = R ◁ b ≫ l ▷ G ≫ p →
            (P ◁ a ≫ (f ⊗ₘ l)) ▷ (G ⊗ F) ≫ (α_ F N (G ⊗ F)).hom ≫
                F ◁ ((α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom) ≫ w =
              (P ⊗ R) ◁ (b ▷ F) ≫ (f ⊗ₘ l) ▷ (G ⊗ F) ≫ (α_ F N (G ⊗ F)).hom ≫
                F ◁ ((α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom) ≫ w := by
        intro P R N G f a l b p h
        have hl : ∀ l' : R ⟶ N, (f ⊗ₘ l') ▷ (G ⊗ F) ≫ (α_ F N (G ⊗ F)).hom ≫
              F ◁ ((α_ N G F).inv ≫ p ▷ F ≫ (λ_ F).hom) ≫ w =
            (f ▷ R) ▷ (G ⊗ F) ≫ (α_ F R (G ⊗ F)).hom ≫
              F ◁ ((α_ R G F).inv ≫ (l' ▷ G ≫ p) ▷ F ≫ (λ_ F).hom) ≫ w := fun l' => by
          rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc F,
            associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
        have e : P ◁ a ≫ (f ⊗ₘ l) = f ⊗ₘ (a ≫ l) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        rw [e, hl, hl, h, whisker_exchange_assoc (f ▷ R), associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc F, associator_inv_naturality_middle_assoc,
          comp_whiskerRight_assoc (R ◁ b)]
      exact key _ _ _ _ _ (footTurn_comp_nestedPairing hT hw X Y n l)

end Pairing

end Feet

section Cap

variable [RigidCategory C]

/-- **The form of a turned coupon** is that of the coupon after the transpose of the twist in the
factor of the hole. -/
theorem linkCoupon_footTurn {F : C} {i : ∀ Z : C, Z ⊗ (ᘁZ : C) ⟶ F} {T B : F ≅ F}
    {w : F ⊗ F ⟶ 𝟙_ C}
    (hT : ∀ Z : C, toRightCoendLeg i Z ≫ T.hom =
      (Zᘁ : C) ◁ θ.hom.app Z ≫ toRightCoendLeg i Z)
    (hw : T.hom ▷ F ≫ w = F ◁ B.hom ≫ w) {Y : ℕ → C} (n : ℕ) (j : Fin n) {Q D : C}
    {h : Q ⟶ labelObj (footColour Y Y) (linkRow n)} {b : BraidRep.tensorPow F n ⟶ D}
    {ev : Q ⊗ D ⟶ 𝟙_ C}
    (hh : (h ≫ linkLegs Y Y (toRightCoendLeg i) n) ▷ GluingPattern.tensorPow F n ≫
      nestedPairing w n = Q ◁ ((powIso F n).hom ≫ b) ≫ ev) :
    ((h ≫ footTurn θ Y Y n j) ≫ linkLegs Y Y (toRightCoendLeg i) n) ▷
        GluingPattern.tensorPow F n ≫ nestedPairing w n =
      Q ◁ ((powIso F n).hom ≫ (BraidRep.atFactor B n j).hom ≫ b) ≫ ev := by
  rw [Category.assoc, comp_whiskerRight_assoc, footTurn_comp_nestedPairing θ hT hw Y Y n j,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc h, hh,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

end Cap

end FieldTheoryResults.DGGPR

end
