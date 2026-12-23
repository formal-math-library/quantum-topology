/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeCancel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WindowAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CloseLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.LetterBubbles

/-!
# The pairs of flips of a letter after the letter back

A coupon turned to the left moves a dual action as the coupon moves the action on the line.  So
each contraction that a flip of a letter leaves with its flip back moves along the flips after it,
and a letter after the letter back is nothing in front of a map that absorbs where these
contractions end.

## Main results

* `FieldTheoryResults.Orbifold.leftTurn_balanced`, `turnLeft_balanced_first`, `leftTurn_cross_first`,
  `leftTurn_cross_second`: an action past a coupon turned to the left.
* `FieldTheoryResults.Orbifold.window_back_absorbed`: the letter after the letter back at one window.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.BookCells

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Pairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N N' B B' P : C} [FrobeniusObj A]

/-- A contraction on the first and second moves along a coupon of the second and third that moves
the action of the second. -/
theorem couponFront_contraction_first (r : M ⊗ A ⟶ M) {l : A ⊗ N ⟶ N} {l' : A ⊗ N' ⟶ N'}
    {g : N ⊗ B ⟶ N' ⊗ B'} (hg : actFirstLeft l B ≫ g = A ◁ g ≫ actFirstLeft l' B') (R : C) :
    couponFront (contraction r l) (B ⊗ R) ≫ M ◁ couponFront g R =
      M ◁ couponFront g R ≫ couponFront (contraction r l') (B' ⊗ R) := by
  refine couponFront_contraction_natural r ?_
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ g ≫ actFirstLeft l' B') ▷ R ⊗≫ 𝟙 _ := by
      simp only [couponFront, actFirstLeft]; monoidal
    _ = _ := by rw [← hg]; simp only [couponFront, actFirstLeft]; monoidal

/-- A contraction on the second and third moves along a coupon of the first two that moves the
action of the second. -/
theorem couponFront_contraction_second {r : N ⊗ A ⟶ N} {r' : N' ⊗ A ⟶ N'} (l : A ⊗ P ⟶ P)
    {f : B ⊗ N ⟶ B' ⊗ N'} (hf : actSecondRight r B ≫ f = f ▷ A ≫ actSecondRight r' B') (R : C) :
    B ◁ couponFront (contraction r l) R ≫ couponFront f (P ⊗ R) =
      couponFront f (P ⊗ R) ≫ B' ◁ couponFront (contraction r' l) R := by
  have e := contraction_natural (g := 𝟙 P) (l := l) (l' := l) hf.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight] at e
  calc
    _ = 𝟙 _ ⊗≫ (((α_ B N P).hom ≫ B ◁ contraction r l ≫ (α_ B N P).inv) ≫ f ▷ P) ▷ R ⊗≫
        𝟙 _ := by simp only [couponFront]; monoidal
    _ = _ := by rw [← e]; simp only [couponFront]; monoidal

end Pairs

section Turned

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A T S Q R : C}
  {ev : T ⊗ S ⟶ 𝟙_ C} {cv : 𝟙_ C ⟶ S ⊗ T}

/-- A map onto a dual and another object is known by the evaluation against its first factor. -/
theorem evaluationFirst_ext (z : cv ▷ S ≫ (α_ S T S).hom ≫ S ◁ ev = (λ_ S).hom ≫ (ρ_ S).inv)
    {f g : R ⟶ S ⊗ Q}
    (h : T ◁ f ≫ (α_ T S Q).inv ≫ ev ▷ Q = T ◁ g ≫ (α_ T S Q).inv ≫ ev ▷ Q) : f = g := by
  have key : ∀ f : R ⟶ S ⊗ Q, f = 𝟙 _ ⊗≫ cv ▷ R ⊗≫
      S ◁ (T ◁ f ≫ (α_ T S Q).inv ≫ ev ▷ Q) ⊗≫ 𝟙 _ := by
    intro f
    symm
    calc
      _ = 𝟙 _ ⊗≫ (cv ▷ R ≫ (S ⊗ T) ◁ f) ⊗≫ S ◁ ev ▷ Q ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ f ⊗≫ (cv ▷ S ≫ (α_ S T S).hom ≫ S ◁ ev) ▷ Q ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [z]; monoidal
  rw [key f, key g, h]

/-- A coupon turned to the left against an evaluation. -/
theorem turnLeft_evaluation {b c d d' : C} {evd : d ⊗ d' ⟶ 𝟙_ C}
    (z : T ◁ cv ≫ (α_ T S T).inv ≫ ev ▷ T = (ρ_ T).hom ≫ (λ_ T).inv) (g : T ⊗ b ⟶ c ⊗ d) :
    T ◁ BookPicture.turnLeft g cv evd ≫ (α_ T S c).inv ≫ ev ▷ c =
      𝟙 _ ⊗≫ g ▷ d' ⊗≫ c ◁ evd ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (cv ▷ (b ⊗ d')) ⊗≫ (T ⊗ S) ◁ (g ▷ d') ⊗≫
        ((T ⊗ S) ◁ (c ◁ evd) ≫ ev ▷ (c ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnLeft]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (cv ▷ (b ⊗ d')) ⊗≫ ((T ⊗ S) ◁ (g ▷ d') ≫ ev ▷ ((c ⊗ d) ⊗ d')) ⊗≫
        c ◁ evd ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ cv ≫ (α_ T S T).inv ≫ ev ▷ T) ▷ (b ⊗ d') ⊗≫ g ▷ d' ⊗≫ c ◁ evd ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [z]; monoidal

/-- **A balanced coupon turned to the left moves the dual action to its first output.** -/
theorem turnLeft_balanced_first {b c d' : C} (zS : cv ▷ S ≫ (α_ S T S).hom ≫ S ◁ ev =
      (λ_ S).hom ≫ (ρ_ S).inv) (zT : T ◁ cv ≫ (α_ T S T).inv ≫ ev ▷ T = (ρ_ T).hom ≫ (λ_ T).inv)
    {d : C} {evd : d ⊗ d' ⟶ 𝟙_ C} {r : T ⊗ A ⟶ T} {δ : A ⊗ S ⟶ S} {δ' : A ⊗ b ⟶ b}
    (hr : T ◁ δ ≫ ev = (α_ T A S).inv ≫ r ▷ S ≫ ev) {h : T ⊗ b ⟶ c ⊗ d}
    (hh : IsBalancedPairing r δ' h) :
    actFirstLeft δ' d' ≫ BookPicture.turnLeft h cv evd =
      A ◁ BookPicture.turnLeft h cv evd ≫ actFirstLeft δ c := by
  have hh' : r ▷ b ≫ h = (α_ T A b).hom ≫ T ◁ δ' ≫ h := hh
  let k := BookPicture.turnLeft h cv evd
  have e := turnLeft_evaluation (evd := evd) zT h
  refine evaluationFirst_ext zS ?_
  calc
    _ = 𝟙 _ ⊗≫ T ◁ δ' ▷ d' ⊗≫ (T ◁ k ≫ (α_ T S c).inv ≫ ev ▷ c) := by
      simp only [actFirstLeft, k]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ T A b).hom ≫ T ◁ δ' ≫ h) ▷ d' ⊗≫ c ◁ evd ⊗≫ 𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ r ▷ (b ⊗ d') ⊗≫ (T ◁ k ≫ (α_ T S c).inv ≫ ev ▷ c) := by
      rw [← hh', e]; monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ A) ◁ k ≫ r ▷ (S ⊗ c)) ⊗≫ ev ▷ c := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ A) ◁ k ⊗≫ ((α_ T A S).inv ≫ r ▷ S ≫ ev) ▷ c := by monoidal
    _ = _ := by rw [← hr]; simp only [actFirstLeft, k]; monoidal

end Turned

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A T : C}
  {r r' : T ⊗ A ⟶ T} {g : T ⊗ T ⟶ T ⊗ T}

include hθ

/-- **A coupon turned to the left is balanced** for the action that the coupon moves from its
second input to its second output. -/
theorem leftTurn_balanced (hg : actSecondRight r T ≫ g = g ▷ A ≫ actSecondRight r' T) :
    IsBalancedPairing r (dualActRight θ r') (leftTurn θ T g) := by
  let S : C := (Tᘁ : C)
  let cv : 𝟙_ C ⟶ S ⊗ T := TensorCat.coevaluationTwisted θ T
  let ev : T ⊗ S ⟶ 𝟙_ C := evaluationTwisted θ T
  let d : A ⊗ S ⟶ S := dualActRight θ r'
  let h : T ⊗ S ⟶ S ⊗ T := BookPicture.turnLeft g cv ev
  have hr : T ◁ d ≫ ev = (α_ T A S).inv ≫ r' ▷ S ≫ ev := dualActRight_evaluationTwisted hθ r'
  have hg' : g ▷ A ≫ (α_ T T A).hom ≫ T ◁ r' = (α_ T T A).hom ≫ T ◁ r ≫ g := by
    simpa [actSecondRight] using hg.symm
  have e : T ◁ h ≫ (α_ T S T).inv ≫ ev ▷ T = 𝟙 _ ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ :=
    turnLeft_evaluation (twisted_zigzag hθ T) g
  rw [leftTurn_eq hθ]
  show r ▷ S ≫ h = (α_ T A S).hom ≫ T ◁ d ≫ h
  refine evaluationFirst_ext (T := T) (ev := ev) (twisted_zigzag' hθ T) ?_
  symm
  calc
    _ = 𝟙 _ ⊗≫ T ◁ T ◁ d ⊗≫ (T ◁ h ≫ (α_ T S T).inv ≫ ev ▷ T) := by monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ T) ◁ d ≫ g ▷ S) ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (A ⊗ S) ⊗≫ T ◁ (T ◁ d ≫ ev) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (g ▷ A ≫ (α_ T T A).hom ≫ T ◁ r') ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
      rw [hr]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ r ▷ S ⊗≫ (T ◁ h ≫ (α_ T S T).inv ≫ ev ▷ T) := by
      rw [hg', e]; monoidal
    _ = _ := by monoidal

/-- **A coupon turned half round moves the dual action on its first line** as the coupon the
action on its second. -/
theorem halfTurn_first (hg : actSecondRight r T ≫ g = g ▷ A ≫ actSecondRight r' T) :
    actFirstLeft (dualActRight θ r') (Tᘁ : C) ≫ halfTurn θ T g =
      A ◁ halfTurn θ T g ≫ actFirstLeft (dualActRight θ r) (Tᘁ : C) := by
  have hb := leftTurn_balanced hθ hg
  rw [leftTurn_eq hθ] at hb
  rw [halfTurn_eq_transpose, transpose_transpose_eq_turnLeft hθ]
  exact turnLeft_balanced_first (twisted_zigzag' hθ T) (twisted_zigzag hθ T)
    (dualActRight_evaluationTwisted hθ r) hb

/-- **A passed coupon turned to the left keeps the dual action at its first line** when the coupon
carries the action from its first input to its second output on the same side. -/
theorem leftTurn_cross_first (ov : Bool)
    (hg : actFirstRight ov r T ≫ g = g ▷ A ≫ actSecondRight r T) :
    actFirstLeft (dualActRight θ r) T ≫
        ((crossLeftwards (!ov) T (Tᘁ : C)).hom ≫ leftTurn θ T g) =
      A ◁ ((crossLeftwards (!ov) T (Tᘁ : C)).hom ≫ leftTurn θ T g) ≫
        actFirstLeft (dualActRight θ r) T := by
  let S : C := (Tᘁ : C)
  let cv : 𝟙_ C ⟶ S ⊗ T := TensorCat.coevaluationTwisted θ T
  let ev : T ⊗ S ⟶ 𝟙_ C := evaluationTwisted θ T
  let d : A ⊗ S ⟶ S := dualActRight θ r
  let h : T ⊗ S ⟶ S ⊗ T := BookPicture.turnLeft g cv ev
  let x := fun V : C => (crossLeftwards (!ov) T V).hom
  let G : S ⊗ T ⟶ S ⊗ T := x S ≫ h
  have hr : T ◁ d ≫ ev = (α_ T A S).inv ≫ r ▷ S ≫ ev := dualActRight_evaluationTwisted hθ r
  have hx : x A = (crossLeftwards ov A T).inv := by cases ov <;> rfl
  have hF : r ▷ T ≫ g = (α_ T A T).hom ≫ T ◁ x A ≫ (α_ T T A).inv ≫ g ▷ A ≫
      (α_ T T A).hom ≫ T ◁ r := by
    have e := congrArg (fun y => (α_ T A T).hom ≫ T ◁ x A ≫ (α_ T T A).inv ≫ y) hg
    simpa [actFirstRight, actSecondRight, hx, ← MonoidalCategory.whiskerLeft_comp_assoc] using e
  have pair : x (A ⊗ S) = (α_ A S T).hom ≫ A ◁ x S ≫ (α_ A T S).inv ≫ x A ▷ S ≫
      (α_ T A S).hom := crossLeftwards_pair _ _ _ _
  have natural : d ▷ T ≫ x S = x (A ⊗ S) ≫ T ◁ d := by
    simp only [x]; cases ov <;> simp [crossLeftwards]
  have eh : T ◁ h ≫ (α_ T S T).inv ≫ ev ▷ T = 𝟙 _ ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ :=
    turnLeft_evaluation (twisted_zigzag hθ T) g
  have eG : T ◁ G ≫ (α_ T S T).inv ≫ ev ▷ T =
      𝟙 _ ⊗≫ T ◁ x S ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
    simp only [G, MonoidalCategory.whiskerLeft_comp, Category.assoc, eh]; monoidal
  rw [leftTurn_eq hθ]
  show actFirstLeft d T ≫ G = A ◁ G ≫ actFirstLeft d T
  refine evaluationFirst_ext (T := T) (ev := ev) (twisted_zigzag' hθ T) ?_
  symm
  calc
    _ = 𝟙 _ ⊗≫ (T ⊗ A) ◁ G ⊗≫ (T ◁ d ≫ ev) ▷ T := by simp only [actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ A) ◁ G ≫ r ▷ (S ⊗ T)) ⊗≫ ev ▷ T := by rw [hr]; monoidal
    _ = 𝟙 _ ⊗≫ r ▷ (S ⊗ T) ⊗≫ (T ◁ G ≫ (α_ T S T).inv ≫ ev ▷ T) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (r ▷ (S ⊗ T) ≫ T ◁ x S) ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
      rw [eG]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ A) ◁ x S ⊗≫ (r ▷ T ≫ g) ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ ((α_ A S T).hom ≫ A ◁ x S ≫ (α_ A T S).inv ≫ x A ▷ S ≫
        (α_ T A S).hom) ⊗≫ g ▷ (A ⊗ S) ⊗≫ T ◁ ((α_ T A S).inv ≫ r ▷ S ≫ ev) ⊗≫ 𝟙 _ := by
      rw [hF]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ x (A ⊗ S) ⊗≫ (g ▷ (A ⊗ S) ≫ (T ⊗ T) ◁ d) ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
      rw [← hr, pair]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (x (A ⊗ S) ≫ T ◁ d) ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (d ▷ T) ⊗≫ (T ◁ G ≫ (α_ T S T).inv ≫ ev ▷ T) := by
      rw [← natural, eG]; monoidal
    _ = _ := by simp only [actFirstLeft]; monoidal

/-- **A passed coupon turned to the left keeps the action at its second line** when the coupon
carries the action from its second input behind to its first output. -/
theorem leftTurn_cross_second
    (hg : actSecondRight r T ≫ g = g ▷ A ≫ actFirstRight false r T) :
    actSecondRight r (Tᘁ : C) ≫ ((β_ (Tᘁ : C) T).hom ≫ leftTurn θ T g) =
      ((β_ (Tᘁ : C) T).hom ≫ leftTurn θ T g) ▷ A ≫ actSecondRight r (Tᘁ : C) := by
  let S : C := (Tᘁ : C)
  let cv : 𝟙_ C ⟶ S ⊗ T := TensorCat.coevaluationTwisted θ T
  let ev : T ⊗ S ⟶ 𝟙_ C := evaluationTwisted θ T
  let h : T ⊗ S ⟶ S ⊗ T := BookPicture.turnLeft g cv ev
  let G : S ⊗ T ⟶ S ⊗ T := (β_ S T).hom ≫ h
  have hS : (α_ T T A).hom ≫ T ◁ r ≫ g =
      g ▷ A ≫ (α_ T T A).hom ≫ T ◁ (β_ T A).hom ≫ (α_ T A T).inv ≫ r ▷ T := by
    simpa [actFirstRight, actSecondRight, crossLeftwards] using hg
  have eh : T ◁ h ≫ (α_ T S T).inv ≫ ev ▷ T = 𝟙 _ ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ :=
    turnLeft_evaluation (twisted_zigzag hθ T) g
  have eG : T ◁ G ≫ (α_ T S T).inv ≫ ev ▷ T =
      𝟙 _ ⊗≫ T ◁ (β_ S T).hom ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
    simp only [G, MonoidalCategory.whiskerLeft_comp, Category.assoc, eh]; monoidal
  have hev : (β_ (T ⊗ S) A).hom ≫ A ◁ ev = ev ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
    rw [← braiding_naturality_left, braiding_tensorUnit_left]
  rw [leftTurn_eq hθ]
  show actSecondRight r S ≫ G = G ▷ A ≫ actSecondRight r S
  refine evaluationFirst_ext (T := T) (ev := ev) (twisted_zigzag' hθ T) ?_
  calc
    _ = 𝟙 _ ⊗≫ T ◁ S ◁ r ⊗≫ (T ◁ G ≫ (α_ T S T).inv ≫ ev ▷ T) := by
      simp only [actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (S ◁ r ≫ (β_ S T).hom) ⊗≫ g ▷ S ⊗≫ T ◁ ev ⊗≫ 𝟙 _ := by
      rw [eG]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (β_ S (T ⊗ A)).hom ⊗≫ ((α_ T T A).hom ≫ T ◁ r ≫ g) ▷ S ⊗≫ T ◁ ev ⊗≫
        𝟙 _ := by
      rw [braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (β_ S T).hom ▷ A ⊗≫ ((T ⊗ T) ◁ (β_ S A).hom ≫ g ▷ (A ⊗ S)) ⊗≫
        T ◁ (β_ T A).hom ▷ S ⊗≫ (r ▷ (T ⊗ S) ≫ T ◁ ev) ⊗≫ 𝟙 _ := by
      rw [hS, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (β_ S T).hom ▷ A ⊗≫ g ▷ (S ⊗ A) ⊗≫
        T ◁ ((β_ (T ⊗ S) A).hom ≫ A ◁ ev) ⊗≫ r ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (g := ev),
        BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ G ≫ (α_ T S T).inv ≫ ev ▷ T) ▷ A ⊗≫ r ⊗≫ 𝟙 _ := by
      rw [hev, eG]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ G ▷ A ⊗≫ (ev ▷ (T ⊗ A) ≫ 𝟙_ C ◁ r) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [actSecondRight]; monoidal

end Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The plain coupon takes the second sheet of its second input to the first of its second
output. -/
theorem vertexBar_secondRight :
    actSecondRight (D.actAt 1) D.T ≫ D.vertexBar =
      D.vertexBar ▷ D.A ≫ actSecondRight (D.actAt 0) D.T :=
  (isCrossing_line D 0).right

/-- The plain coupon takes the first sheet of its second input behind to that of its first
output. -/
theorem vertexBar_secondFirst :
    actSecondRight (D.actAt 0) D.T ≫ D.vertexBar =
      D.vertexBar ▷ D.A ≫ actFirstRight false (D.actAt 0) D.T :=
  (isCrossing_line D 0).rightOther

/-- The plain coupon takes the second sheet of its first input in front to that of its second
output. -/
theorem vertexBar_firstSecond :
    actFirstRight true (D.actAt 1) D.T ≫ D.vertexBar =
      D.vertexBar ▷ D.A ≫ actSecondRight (D.actAt 1) D.T :=
  (isCrossingBar_line D 1).rightOther

/-- The turned positive coupon does the same with the two free sheets. -/
theorem sideVertexBar_free :
    (actFirstRight true (D.actAt 1) D.T ≫ sideVertexBar D =
        sideVertexBar D ▷ D.A ≫ actSecondRight (D.actAt 1) D.T) ∧
      actSecondRight (D.actAt 0) D.T ≫ sideVertexBar D =
        sideVertexBar D ▷ D.A ≫ actFirstRight false (D.actAt 0) D.T := by
  obtain ⟨⟨-, hr⟩, -, hr'⟩ := turnWeight_linear D
  constructor
  · simp only [sideVertexBar, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_snd (hr' 1), ← reassoc_of% vertexBar_firstSecond D,
      reassoc_of% actFirstRight_natural_fst true (hr 1) D.T]
  · simp only [sideVertexBar, comp_whiskerRight, Category.assoc]
    rw [actFirstRight_natural_snd, ← reassoc_of% vertexBar_secondFirst D,
      reassoc_of% actSecondRight_natural_fst]

/-- The plain coupon followed by the passage back keeps the first sheet at the second line. -/
theorem vertexBar_passBack :
    actSecondRight (D.actAt 0) D.T ≫ (D.vertexBar ≫ (β_ D.T D.T).inv) =
      (D.vertexBar ≫ (β_ D.T D.T).inv) ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := by
  rw [comp_whiskerRight, Category.assoc, reassoc_of% vertexBar_secondFirst D]
  exact congrArg (D.vertexBar ▷ D.A ≫ ·)
    (actFirstRight_crossInv (ov := false) (D.actAt 0) D.T)

/-- The plain coupon behind the passage back keeps the second sheet at the second line. -/
theorem passBack_vertexBar :
    actSecondRight (D.actAt 1) D.T ≫ ((β_ D.T D.T).inv ≫ D.vertexBar) =
      ((β_ D.T D.T).inv ≫ D.vertexBar) ▷ D.A ≫ actSecondRight (D.actAt 1) D.T := by
  rw [comp_whiskerRight, Category.assoc, ← vertexBar_firstSecond D, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ D.vertexBar) ?_
  rw [← cancel_mono (β_ D.T D.T).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, actFirstRight_braiding, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

/-- The turned flip to the right, passed, keeps the second sheet at the second line. -/
theorem gapFlip_crossRight :
    actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫
        (rightTurn θ D.T (sideVertexBar D) ≫ (β_ D.T (D.Tᘁ : C)).hom) =
      (rightTurn θ D.T (sideVertexBar D) ≫ (β_ D.T (D.Tᘁ : C)).hom) ▷ D.A ≫
        actSecondRight (D.actAt 1) (D.Tᘁ : C) := by
  have h : actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ rightTurn θ D.T (sideVertexBar D) =
      rightTurn θ D.T (sideVertexBar D) ▷ D.A ≫ actFirstRight true (D.actAt 1) (D.Tᘁ : C) :=
    (isCrossing_gapFlip D).rightOther
  have gen : ∀ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C),
      actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ f =
        f ▷ D.A ≫ actFirstRight true (D.actAt 1) (D.Tᘁ : C) →
      actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ (f ≫ (β_ D.T (D.Tᘁ : C)).hom) =
        (f ≫ (β_ D.T (D.Tᘁ : C)).hom) ▷ D.A ≫ actSecondRight (D.actAt 1) (D.Tᘁ : C) := by
    intro f hf
    rw [comp_whiskerRight, Category.assoc, reassoc_of% hf, actFirstRight_braiding]
  exact gen _ h

/-- The half turned flip, passed back, keeps the second sheet of the first dual line. -/
theorem halfTurn_passBack :
    actFirstLeft (dualActRight θ (D.actAt 1)) (D.Tᘁ : C) ≫
        (halfTurn θ D.T D.vertexBar ≫ (β_ (D.Tᘁ : C) (D.Tᘁ : C)).inv) =
      D.A ◁ (halfTurn θ D.T D.vertexBar ≫ (β_ (D.Tᘁ : C) (D.Tᘁ : C)).inv) ≫
        actFirstLeft (dualActRight θ (D.actAt 1)) (D.Tᘁ : C) := by
  have e : halfTurn θ D.T ((β_ D.T D.T).inv ≫ D.vertexBar) =
      halfTurn θ D.T D.vertexBar ≫ (β_ (D.Tᘁ : C) (D.Tᘁ : C)).inv := by
    rw [halfTurn_eq_transpose, transpose_transpose_comp, transpose_transpose_braiding_inv,
      ← halfTurn_eq_transpose (θ := θ)]
    rfl
  exact e ▸ halfTurn_first D.isRibbon (passBack_vertexBar D)

section Window

variable {A₂ A₇ Aᵢ Aⱼ R W : C}

/-- **A letter after the letter back at one window is nothing** in front of a map that absorbs
the seven contractions where they end. -/
theorem window_back_absorbed
    {Φ : D.T ⊗ ((D.Tᘁ : C) ⊗ (A₇ ⊗ (Aⱼ ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗
      (Aᵢ ⊗ (A₂ ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) ⟶ W}
    (a₂ : couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ ≫ Φ = Φ)
    (a₃ : D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁
      couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) R ≫ Φ = Φ)
    (a₄ : D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁ (D.Tᘁ : C) ◁
      couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ ≫ Φ = Φ)
    (a₅ : D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁
      endPast (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) Aᵢ A₂ D.T R ≫ Φ = Φ)
    (a₆ : D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁ (D.Tᘁ : C) ◁ D.T ◁
      couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ ≫ Φ = Φ)
    (a₇ : outerPast (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) (D.Tᘁ : C) A₇ Aⱼ _ ≫
      Φ = Φ)
    (a₈ : D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁ couponFront (contraction (dualActLeft D.bimodule.actLeft)
        D.bimodule.actLeft) _ ≫ Φ = Φ) :
    flipProgramme (A₂ := A₂) (Aᵢ := Aᵢ) (A₇ := A₇) (Aⱼ := Aⱼ) (NeutralBraiding.ofBraided C)
        (leftTurn θ D.T (windowCoupons D false 2)) (leftTurn θ D.T (windowCoupons D false 3))
        (rightTurn θ D.T (windowCoupons D false 4)) (halfTurn θ D.T (windowCoupons D false 5))
        (rightTurn θ D.T (windowCoupons D false 6)) (windowCoupons D false 7)
        (rightTurn θ D.T (windowCoupons D false 8)) trivial trivial trivial trivial R ≫
      saddleProgramme (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := A₂) (Aᵢ := Aᵢ) (A₇ := A₇) (Aⱼ := Aⱼ)
        (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
        (crossTurn θ D.T (windowCoupons D false 0)) (saddleTurn θ D.T (windowCoupons D false 1))
        trivial trivial trivial trivial R ≫
      saddleProgrammeBack (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := A₂) (Aᵢ := Aᵢ) (A₇ := A₇)
        (Aⱼ := Aⱼ) (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
        (crossTurnBack θ D.T (windowCoupons D true 0))
        (saddleTurnBack θ D.T (windowCoupons D true 1)) trivial trivial trivial trivial R ≫
      flipsBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ Φ = Φ := by
  have b₀ : crossTurn θ D.T (windowCoupons D false 0) ≫
      crossTurnBack θ D.T (windowCoupons D true 0) = _ := crossTurn_crossTurnBack D
  have b₁ : saddleTurn θ D.T (windowCoupons D false 1) ≫
      saddleTurnBack θ D.T (windowCoupons D true 1) = _ := saddleTurn_saddleTurnBack D
  have b₂ : leftTurn θ D.T (windowCoupons D false 2) ≫ rightTurn θ D.T (windowCoupons D true 2) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 1)) := gapFlip_comp D
  have b₃ : leftTurn θ D.T (windowCoupons D false 3) ≫ rightTurn θ D.T (windowCoupons D true 3) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 1)) := gapFlip_comp D
  have b₄ : rightTurn θ D.T (windowCoupons D false 4) ≫ leftTurn θ D.T (windowCoupons D true 4) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := rightTurn_sideVertex_comp D
  have b₅ : halfTurn θ D.T (windowCoupons D false 5) ≫ halfTurn θ D.T (windowCoupons D true 5) =
      _ := halfTurn_vertex_comp D
  have b₆ : rightTurn θ D.T (windowCoupons D false 6) ≫ leftTurn θ D.T (windowCoupons D true 6) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := gapFlipBar_comp D
  have b₇ : windowCoupons D false 7 ≫ windowCoupons D true 7 = _ := D.vertex_vertexBar
  have b₈ : rightTurn θ D.T (windowCoupons D false 8) ≫ leftTurn θ D.T (windowCoupons D true 8) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := gapFlipBar_comp D
  refine (congrArg (_ ≫ ·) (saddleProgramme_back_absorbed
    (k := contraction (D.actAt 0) (dualActRight θ (D.actAt 0)))
    (k' := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    (k'' := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    (l := contraction (D.actAt 1) (dualActRight θ (D.actAt 1)))
    (l' := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    (l'' := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Φ)).trans ?_
  · exact fun S => (congrArg (couponFront · _ ≫ _) b₀).trans
      (couponFront_contraction_first _ (gapFlip_crossed D) S)
  · exact fun S => couponFront_contraction_first _
      (halfTurn_first D.isRibbon (vertexBar_secondRight D)) S
  · exact fun S => couponFront_contraction_second _
      (leftTurn_cross_second D.isRibbon (sideVertexBar_free D).2) S
  · exact fun S => (couponFront_comp _ _ S).trans
      (congrArg (couponFront · S) (isCrossingBar_gapFlip D).above_comp)
  · exact fun S => (congrArg (fun t => _ ◁ couponFront t _ ≫ _) b₁).trans
      (couponFront_contraction_second _ (gapFlip_crossRight D) S)
  · exact fun S => couponFront_contraction_second _ (vertexBar_secondRight D) S
  · exact fun S => couponFront_contraction_first _
      (leftTurn_cross_first D.isRibbon true (sideVertexBar_free D).1) S
  · exact fun S => (couponFront_comp _ _ S).trans
      (congrArg (couponFront · S) (isCrossingBar_gapFlip D).above_comp)
  refine flipProgramme_back_absorbed
    (k₂ := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    (k₃ := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    (k₄ := contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)))
    (k₄' := contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
    (k₅ := contraction (D.actAt 0) (dualActRight θ (D.actAt 0)))
    (k₇ := contraction (D.actAt 1) (dualActRight θ (D.actAt 1)))
    ?_ ?_ ?_ ?_ ?_ ?_ a₂ a₃ a₄ a₅ (b₆.symm ▸ a₆) a₇ (b₈.symm ▸ a₈)
  · exact fun S => (congrArg (fun t => _ ◁ couponFront t _ ≫ _) b₂).trans
      (couponFront_contraction_second _ (vertexBar_passBack D) S)
  · exact fun S => (congrArg (couponFront · _ ≫ _) b₃).trans
      (couponFront_contraction_first _ (halfTurn_passBack D) S)
  · exact fun S => (congrArg (couponFront · _ ≫ _) b₄).trans
      (couponFront_contraction_first _ (isCrossingBar_gapFlip D).left S)
  · exact fun S => couponFront_contraction_second _ (isCrossingBar_gapFlip D).right S
  · exact fun S => (congrArg (fun t => _ ◁ couponFront t _ ≫ _) b₅).trans
      (couponFront_contraction_second _ (isCrossingBar_gapFlip D).right S)
  · exact fun S => (congrArg (couponFront · _ ≫ _) b₇).trans
      (couponFront_contraction_first _ (isCrossingBar_gapFlip D).left S)

end Window

end FieldTheoryResults.Orbifold

end
