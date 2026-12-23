/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Passing

/-!
# Identities of three coupons turned

An identity of three coupons on three neighbouring strands, two against one on either side, has
six ends in a circle.  When the first end below is bent up on the left and the last end above is
bent down on the right, each side is again three coupons, two of them turned, and the sides change
their roles.  The same happens when the last end below is bent up on the right and the first end
above bent down on the left.

## Main results

* `FieldTheoryResults.Orbifold.triple_turnLeft`, `triple_turnRight`: the identity turned by one end.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {a a' b c c' d d' e f f' m n n' o o' p p' q r r' : C}

/-- **An identity of three coupons turned to the left by one end.**  The turns are undone at the
two ends inside by their zigzags. -/
theorem triple_turnLeft (x₁ : a ⊗ b ⟶ m ⊗ n) (x₂ : n ⊗ c ⟶ o ⊗ f) (x₃ : m ⊗ o ⟶ d ⊗ e)
    (y₁ : b ⊗ c ⟶ p ⊗ q) (y₂ : a ⊗ p ⟶ d ⊗ r) (y₃ : r ⊗ q ⟶ e ⊗ f)
    (cva : 𝟙_ C ⟶ a' ⊗ a) (evf : f ⊗ f' ⟶ 𝟙_ C)
    (cvn : 𝟙_ C ⟶ n' ⊗ n) (evn : n ⊗ n' ⟶ 𝟙_ C)
    (cvr : 𝟙_ C ⟶ r' ⊗ r) (evr : r ⊗ r' ⟶ 𝟙_ C)
    (hn : n ◁ cvn ≫ (α_ n n' n).inv ≫ evn ▷ n = (ρ_ n).hom ≫ (λ_ n).inv)
    (hr : r ◁ cvr ≫ (α_ r r' r).inv ≫ evr ▷ r = (ρ_ r).hom ≫ (λ_ r).inv)
    (h : ∀ R, couponFront x₁ (c ⊗ R) ≫ m ◁ couponFront x₂ R ≫ couponFront x₃ (f ⊗ R) =
      a ◁ couponFront y₁ R ≫ couponFront y₂ (q ⊗ R) ≫ d ◁ couponFront y₃ R) (R : C) :
    couponFront y₁ (f' ⊗ R) ≫ p ◁ couponFront (BookPicture.turnLeft y₃ cvr evf) R ≫
        couponFront (BookPicture.turnLeft y₂ cva evr) (e ⊗ R) =
      b ◁ couponFront (BookPicture.turnLeft x₂ cvn evf) R ≫
        couponFront (BookPicture.turnLeft x₁ cva evn) (o ⊗ R) ≫ a' ◁ couponFront x₃ R := by
  simp only [couponFront] at h ⊢
  have lhs : (α_ b c (f' ⊗ R)).inv ≫ y₁ ▷ (f' ⊗ R) ≫ (α_ p q (f' ⊗ R)).hom ≫
      p ◁ ((α_ q f' R).inv ≫ BookPicture.turnLeft y₃ cvr evf ▷ R ≫ (α_ r' e R).hom) ≫
        (α_ p r' (e ⊗ R)).inv ≫ BookPicture.turnLeft y₂ cva evr ▷ (e ⊗ R) ≫
          (α_ a' d (e ⊗ R)).hom =
      𝟙 _ ⊗≫ cva ▷ (b ⊗ (c ⊗ (f' ⊗ R))) ⊗≫ a' ◁ ((α_ a b (c ⊗ (f' ⊗ R))).hom ≫
        a ◁ ((α_ b c (f' ⊗ R)).inv ≫ y₁ ▷ (f' ⊗ R) ≫ (α_ p q (f' ⊗ R)).hom) ≫
        (α_ a p (q ⊗ (f' ⊗ R))).inv ≫ y₂ ▷ (q ⊗ (f' ⊗ R)) ≫
          (α_ d r (q ⊗ (f' ⊗ R))).hom ≫ d ◁ ((α_ r q (f' ⊗ R)).inv ≫ y₃ ▷ (f' ⊗ R) ≫
            (α_ e f (f' ⊗ R)).hom)) ⊗≫ (a' ⊗ (d ⊗ e)) ◁ (evf ▷ R) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ y₁ ▷ (f' ⊗ R) ⊗≫ p ◁ cvr ▷ (q ⊗ f' ⊗ R) ⊗≫
          ((p ⊗ r') ◁ (y₃ ▷ f' ⊗≫ e ◁ evf ⊗≫ 𝟙 e) ▷ R ≫
            (𝟙 (p ⊗ r') ⊗≫ cva ▷ (p ⊗ r') ⊗≫ a' ◁ y₂ ▷ r' ⊗≫ (a' ⊗ d) ◁ evr ⊗≫ 𝟙 (a' ⊗ d)) ▷ (e ⊗ R)) ⊗≫
          𝟙 _ := by
        simp only [BookPicture.turnLeft]; monoidal
      _ = 𝟙 _ ⊗≫ y₁ ▷ (f' ⊗ R) ⊗≫
          (𝟙_ C ◁ (p ◁ cvr) ≫ cva ▷ (p ⊗ (r' ⊗ r))) ▷ (q ⊗ f' ⊗ R) ⊗≫
          a' ◁ y₂ ▷ (r' ⊗ r ⊗ q ⊗ f' ⊗ R) ⊗≫ (a' ⊗ d) ◁ evr ▷ (r ⊗ q ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ d) ◁ (y₃ ▷ f' ⊗≫ e ◁ evf ⊗≫ 𝟙 e) ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ y₁ ≫ cva ▷ (p ⊗ q)) ▷ (f' ⊗ R) ⊗≫
          a' ◁ ((a ⊗ p) ◁ cvr ≫ y₂ ▷ (r' ⊗ r)) ▷ (q ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ d) ◁ evr ▷ (r ⊗ q ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ d) ◁ (y₃ ▷ f' ⊗≫ e ◁ evf ⊗≫ 𝟙 e) ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (f := cva)]; monoidal
      _ = 𝟙 _ ⊗≫ cva ▷ ((b ⊗ c) ⊗ f' ⊗ R) ⊗≫ (a' ⊗ a) ◁ y₁ ▷ (f' ⊗ R) ⊗≫
          a' ◁ y₂ ▷ (q ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ d) ◁ (r ◁ cvr ≫ (α_ r r' r).inv ≫ evr ▷ r) ▷ (q ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ d) ◁ (y₃ ▷ f' ⊗≫ e ◁ evf ⊗≫ 𝟙 e) ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (f := cva), whisker_exchange (f := y₂)]; monoidal
      _ = _ := by rw [hr]; monoidal
  have rhs : b ◁ ((α_ c f' R).inv ≫ BookPicture.turnLeft x₂ cvn evf ▷ R ≫ (α_ n' o R).hom) ≫
      (α_ b n' (o ⊗ R)).inv ≫ BookPicture.turnLeft x₁ cva evn ▷ (o ⊗ R) ≫
        (α_ a' m (o ⊗ R)).hom ≫ a' ◁ ((α_ m o R).inv ≫ x₃ ▷ R ≫ (α_ d e R).hom) =
      𝟙 _ ⊗≫ cva ▷ (b ⊗ (c ⊗ (f' ⊗ R))) ⊗≫ a' ◁ ((α_ a b (c ⊗ (f' ⊗ R))).hom ≫
        ((α_ a b (c ⊗ (f' ⊗ R))).inv ≫ x₁ ▷ (c ⊗ (f' ⊗ R)) ≫ (α_ m n (c ⊗ (f' ⊗ R))).hom) ≫
        m ◁ ((α_ n c (f' ⊗ R)).inv ≫ x₂ ▷ (f' ⊗ R) ≫ (α_ o f (f' ⊗ R)).hom) ≫
          (α_ m o (f ⊗ (f' ⊗ R))).inv ≫ x₃ ▷ (f ⊗ (f' ⊗ R)) ≫
            (α_ d e (f ⊗ (f' ⊗ R))).hom) ⊗≫ (a' ⊗ (d ⊗ e)) ◁ (evf ▷ R) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ b ◁ cvn ▷ (c ⊗ f' ⊗ R) ⊗≫
          ((b ⊗ n') ◁ (x₂ ▷ f' ⊗≫ o ◁ evf ⊗≫ 𝟙 o) ▷ R ≫
            (𝟙 (b ⊗ n') ⊗≫ cva ▷ (b ⊗ n') ⊗≫ a' ◁ x₁ ▷ n' ⊗≫ (a' ⊗ m) ◁ evn ⊗≫ 𝟙 (a' ⊗ m)) ▷ (o ⊗ R)) ⊗≫
          a' ◁ x₃ ▷ R ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnLeft]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (b ◁ cvn) ≫ cva ▷ (b ⊗ (n' ⊗ n))) ▷ (c ⊗ f' ⊗ R) ⊗≫
          a' ◁ x₁ ▷ (n' ⊗ n ⊗ c ⊗ f' ⊗ R) ⊗≫ (a' ⊗ m) ◁ evn ▷ (n ⊗ c ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ m) ◁ (x₂ ▷ f' ⊗≫ o ◁ evf ⊗≫ 𝟙 o) ▷ R ⊗≫
          a' ◁ x₃ ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ cva ▷ (b ⊗ c ⊗ f' ⊗ R) ⊗≫
          a' ◁ ((a ⊗ b) ◁ cvn ≫ x₁ ▷ (n' ⊗ n)) ▷ (c ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ m) ◁ evn ▷ (n ⊗ c ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ m) ◁ (x₂ ▷ f' ⊗≫ o ◁ evf ⊗≫ 𝟙 o) ▷ R ⊗≫
          a' ◁ x₃ ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (f := cva)]; monoidal
      _ = 𝟙 _ ⊗≫ cva ▷ (b ⊗ c ⊗ f' ⊗ R) ⊗≫ a' ◁ x₁ ▷ (c ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ m) ◁ (n ◁ cvn ≫ (α_ n n' n).inv ≫ evn ▷ n) ▷ (c ⊗ f' ⊗ R) ⊗≫
          (a' ⊗ m) ◁ x₂ ▷ (f' ⊗ R) ⊗≫
          a' ◁ ((m ⊗ o) ◁ (evf ▷ R) ≫ x₃ ▷ (𝟙_ C ⊗ R)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [hn, whisker_exchange]; monoidal
  simp only [Category.assoc] at h ⊢
  rw [lhs, rhs]
  simp only [Category.assoc]
  rw [h]

/-- **An identity of three coupons turned to the right by one end.** -/
theorem triple_turnRight (x₁ : a ⊗ b ⟶ m ⊗ n) (x₂ : n ⊗ c ⟶ o ⊗ f) (x₃ : m ⊗ o ⟶ d ⊗ e)
    (y₁ : b ⊗ c ⟶ p ⊗ q) (y₂ : a ⊗ p ⟶ d ⊗ r) (y₃ : r ⊗ q ⟶ e ⊗ f)
    (cvc : 𝟙_ C ⟶ c ⊗ c') (evd : d' ⊗ d ⟶ 𝟙_ C)
    (cvo : 𝟙_ C ⟶ o ⊗ o') (evo : o' ⊗ o ⟶ 𝟙_ C)
    (cvp : 𝟙_ C ⟶ p ⊗ p') (evp : p' ⊗ p ⟶ 𝟙_ C)
    (ho : cvo ▷ o ≫ (α_ o o' o).hom ≫ o ◁ evo = (λ_ o).hom ≫ (ρ_ o).inv)
    (hp : cvp ▷ p ≫ (α_ p p' p).hom ≫ p ◁ evp = (λ_ p).hom ≫ (ρ_ p).inv)
    (h : ∀ R, couponFront x₁ (c ⊗ R) ≫ m ◁ couponFront x₂ R ≫ couponFront x₃ (f ⊗ R) =
      a ◁ couponFront y₁ R ≫ couponFront y₂ (q ⊗ R) ≫ d ◁ couponFront y₃ R) (R : C) :
    couponFront (BookPicture.turnRight y₂ cvp evd) (b ⊗ R) ≫
        r ◁ couponFront (BookPicture.turnRight y₁ cvc evp) R ≫ couponFront y₃ (c' ⊗ R) =
      d' ◁ couponFront x₁ R ≫ couponFront (BookPicture.turnRight x₃ cvo evd) (n ⊗ R) ≫
        e ◁ couponFront (BookPicture.turnRight x₂ cvc evo) R := by
  simp only [couponFront] at h ⊢
  have h' := congrArg (fun (t : a ⊗ b ⊗ c ⊗ c' ⊗ R ⟶ d ⊗ e ⊗ f ⊗ c' ⊗ R) =>
    𝟙 (d' ⊗ a ⊗ b ⊗ R) ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ d' ◁ t ⊗≫
    evd ▷ (e ⊗ f ⊗ c' ⊗ R) ⊗≫ 𝟙 (e ⊗ f ⊗ c' ⊗ R)) (h (c' ⊗ R))
  refine Eq.trans ?_ (Eq.trans h'.symm ?_)
  · calc
      _ = 𝟙 _ ⊗≫ (d' ◁ (a ◁ cvp ⊗≫ y₂ ▷ p') ⊗≫ evd ▷ (r ⊗ p') ⊗≫ 𝟙 (r ⊗ p')) ▷ (b ⊗ R) ⊗≫
          ((r ⊗ p') ◁ (𝟙 (b ⊗ R) ⊗≫ b ◁ cvc ▷ R ⊗≫ y₁ ▷ (c' ⊗ R))) ⊗≫ r ◁ evp ▷ (q ⊗ c' ⊗ R) ⊗≫
          y₃ ▷ (c' ⊗ R) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnRight]; monoidal
      _ = 𝟙 _ ⊗≫ ((d' ◁ (a ◁ cvp ⊗≫ y₂ ▷ p') ⊗≫ evd ▷ (r ⊗ p') ⊗≫ 𝟙 (r ⊗ p')) ▷ (b ⊗ R) ≫
          (r ⊗ p') ◁ (𝟙 (b ⊗ R) ⊗≫ b ◁ cvc ▷ R ⊗≫ y₁ ▷ (c' ⊗ R))) ⊗≫ r ◁ evp ▷ (q ⊗ c' ⊗ R) ⊗≫
          y₃ ▷ (c' ⊗ R) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ (d' ⊗ a) ◁ y₁ ▷ (c' ⊗ R) ⊗≫
          (d' ◁ (a ◁ cvp ⊗≫ y₂ ▷ p')) ▷ (p ⊗ q ⊗ c' ⊗ R) ⊗≫
          (evd ▷ (r ⊗ p' ⊗ p) ≫ 𝟙_ C ◁ (r ◁ evp)) ▷ (q ⊗ c' ⊗ R) ⊗≫
          y₃ ▷ (c' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ (d' ⊗ a) ◁ y₁ ▷ (c' ⊗ R) ⊗≫
          d' ◁ a ◁ cvp ▷ (p ⊗ q ⊗ c' ⊗ R) ⊗≫
          d' ◁ (y₂ ▷ (p' ⊗ p) ≫ (d ⊗ r) ◁ evp) ▷ (q ⊗ c' ⊗ R) ⊗≫
          evd ▷ (r ⊗ q ⊗ c' ⊗ R) ⊗≫ 𝟙_ C ◁ y₃ ▷ (c' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ (d' ⊗ a) ◁ y₁ ▷ (c' ⊗ R) ⊗≫
          d' ◁ a ◁ (cvp ▷ p ≫ (α_ p p' p).hom ≫ p ◁ evp) ▷ (q ⊗ c' ⊗ R) ⊗≫
          d' ◁ y₂ ▷ (q ⊗ c' ⊗ R) ⊗≫
          (evd ▷ (r ⊗ q ⊗ c' ⊗ R) ≫ 𝟙_ C ◁ ((α_ r q (c' ⊗ R)).inv ≫ y₃ ▷ (c' ⊗ R))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange (f := y₂)]; monoidal
      _ = _ := by rw [hp, ← whisker_exchange]; monoidal
  · symm
    calc
      _ = 𝟙 _ ⊗≫ (d' ◁ x₁ ⊗≫ (d' ◁ (m ◁ cvo ⊗≫ x₃ ▷ o') ⊗≫ evd ▷ (e ⊗ o') ⊗≫
            𝟙 (e ⊗ o')) ▷ n ⊗≫ 𝟙 (e ⊗ o' ⊗ n)) ▷ R ⊗≫ (e ⊗ o' ⊗ n) ◁ cvc ▷ R ⊗≫
          e ◁ o' ◁ x₂ ▷ (c' ⊗ R) ⊗≫ e ◁ evo ▷ (f ⊗ c' ⊗ R) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnRight]; monoidal
      _ = 𝟙 _ ⊗≫ ((d' ◁ x₁ ⊗≫ (d' ◁ (m ◁ cvo ⊗≫ x₃ ▷ o') ⊗≫ evd ▷ (e ⊗ o') ⊗≫
            𝟙 (e ⊗ o')) ▷ n ⊗≫ 𝟙 (e ⊗ o' ⊗ n)) ▷ 𝟙_ C ≫ (e ⊗ o' ⊗ n) ◁ cvc) ▷ R ⊗≫
          e ◁ o' ◁ x₂ ▷ (c' ⊗ R) ⊗≫ e ◁ evo ▷ (f ⊗ c' ⊗ R) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ d' ◁ x₁ ▷ (c ⊗ c' ⊗ R) ⊗≫
          ((d' ◁ (m ◁ cvo ⊗≫ x₃ ▷ o') ⊗≫ evd ▷ (e ⊗ o') ⊗≫ 𝟙 (e ⊗ o')) ▷ (n ⊗ c) ≫
            (e ⊗ o') ◁ x₂) ▷ (c' ⊗ R) ⊗≫ e ◁ evo ▷ (f ⊗ c' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ d' ◁ x₁ ▷ (c ⊗ c' ⊗ R) ⊗≫
          d' ◁ m ◁ x₂ ▷ (c' ⊗ R) ⊗≫ (d' ◁ (m ◁ cvo ⊗≫ x₃ ▷ o')) ▷ (o ⊗ f ⊗ c' ⊗ R) ⊗≫
          (evd ▷ (e ⊗ o' ⊗ o) ≫ 𝟙_ C ◁ (e ◁ evo)) ▷ (f ⊗ c' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (g := x₂)]; monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ d' ◁ x₁ ▷ (c ⊗ c' ⊗ R) ⊗≫
          d' ◁ m ◁ x₂ ▷ (c' ⊗ R) ⊗≫ d' ◁ m ◁ cvo ▷ (o ⊗ f ⊗ c' ⊗ R) ⊗≫
          d' ◁ (x₃ ▷ (o' ⊗ o) ≫ (d ⊗ e) ◁ evo) ▷ (f ⊗ c' ⊗ R) ⊗≫
          evd ▷ (e ⊗ f ⊗ c' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (d' ⊗ a ⊗ b) ◁ cvc ▷ R ⊗≫ d' ◁ x₁ ▷ (c ⊗ c' ⊗ R) ⊗≫
          d' ◁ m ◁ x₂ ▷ (c' ⊗ R) ⊗≫
          d' ◁ m ◁ (cvo ▷ o ≫ (α_ o o' o).hom ≫ o ◁ evo) ▷ (f ⊗ c' ⊗ R) ⊗≫
          d' ◁ x₃ ▷ (f ⊗ c' ⊗ R) ⊗≫ evd ▷ (e ⊗ f ⊗ c' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (f := x₃)]; monoidal
      _ = _ := by rw [ho]; monoidal

end FieldTheoryResults.Orbifold

end
