/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipSaddle
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipTurnMiddle

/-!
# The saddle of a negative coupon

A negative coupon whose two right legs exchange their levels carries the sweep of the old
triangles to that of the new ones, times the loop of the edge that is left, and the same holds
for the saddle turned half round.  The saddle leaves a curl of an edge under a neutral product;
it comes out straight as soon as the curl of the edge with its own pair does.

The pairings are arbitrary, with only the zigzags that are used and, for the curl, the identity
that nondegeneracy and sphericity give (`DefectTQFT.NeutralBraiding.swingEval_eq`).

## Main results

* `DefectTQFT.NeutralBraiding.curl_eq`: the curl of an edge under a neutral product.
* `DefectTQFT.BookCells.saddle_tetraNeg`: the flip of the saddle of a negative coupon.
* `DefectTQFT.BookCells.saddleTurned_tetraNeg`: the same for the saddle turned half round.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- Moving back is natural in the member. -/
theorem β_inv_natural_left {X X' : C} (hX : N.mem X) (hX' : N.mem X') (f : X ⟶ X') (Y : C) :
    Y ◁ f ≫ (N.β X' hX' Y).inv = (N.β X hX Y).inv ≫ f ▷ Y := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (N.natural_left hX hX' f Y).symm

/-- Moving back is natural in the other object. -/
theorem β_inv_natural_right (X : C) (hX : N.mem X) {Y Y' : C} (f : Y ⟶ Y') :
    f ▷ X ≫ (N.β X hX Y').inv = (N.β X hX Y).inv ≫ X ◁ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (N.natural_right X hX f).symm

variable {x x' B : C} {cv : 𝟙_ C ⟶ x ⊗ x'} {ev : x ⊗ x' ⟶ 𝟙_ C} {cvL : 𝟙_ C ⟶ x' ⊗ x}
  {evL : x' ⊗ x ⟶ 𝟙_ C}

/-- Carrying round is moving back past the return of a new pair, if the curl of the pair is
straight. -/
theorem rotate_eq_of_swingEval
    (zL : (𝟙 x' ⊗≫ cvL ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') = 𝟙 x')
    (hE : N.mem (x' ⊗ x)) (hswing : N.swingEval cv ev hE = evL)
    (hR : N.mem (x' ⊗ B)) (hQ : N.mem (B ⊗ x')) :
    N.rotate cv ev B hR =
      (𝟙 _ ⊗≫ (x' ⊗ B) ◁ cvL ⊗≫ (N.β (B ⊗ x') hQ x').inv ▷ x ⊗≫ (B ⊗ x') ◁ evL ⊗≫
        𝟙 (B ⊗ x')) := by
  let g : x' ⊗ B ⟶ (B ⊗ x') ⊗ (x' ⊗ x) :=
    𝟙 _ ⊗≫ (x' ⊗ B) ◁ cvL ⊗≫ (N.β (B ⊗ x') hQ x').inv ▷ x ⊗≫ 𝟙 _
  let w : x ⊗ ((B ⊗ x') ⊗ (x' ⊗ x)) ⟶ (B ⊗ x') ⊗ x :=
    (α_ x (B ⊗ x') (x' ⊗ x)).inv ≫ (N.β (B ⊗ x') hQ x).inv ▷ (x' ⊗ x) ⊗≫
      (B ⊗ x') ◁ ev ▷ x ⊗≫ 𝟙 _
  have hw : x ◁ g ≫ w = (𝟙 (x ⊗ (x' ⊗ B)) ⊗≫ ev ▷ B ⊗≫ B ◁ cvL ⊗≫ 𝟙 ((B ⊗ x') ⊗ x)) := by
    have hp := BookCells.pass_pair N ev (B ⊗ x') hQ
    calc x ◁ g ≫ w
        = 𝟙 _ ⊗≫ (x ⊗ x') ◁ B ◁ cvL ⊗≫
            (x ◁ (N.β (B ⊗ x') hQ x').inv ≫ (α_ x (B ⊗ x') x').inv ≫
              (N.β (B ⊗ x') hQ x).inv ▷ x' ≫ (α_ (B ⊗ x') x x').hom ≫
              (B ⊗ x') ◁ ev ≫ (ρ_ (B ⊗ x')).hom) ▷ x ⊗≫ 𝟙 _ := by
          simp only [g, w]; monoidal
      _ = 𝟙 _ ⊗≫ ((x ⊗ x') ◁ (B ◁ cvL) ≫ ev ▷ (B ⊗ (x' ⊗ x))) ⊗≫ 𝟙 _ := by
          rw [hp]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  calc N.rotate cv ev B hR
      = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ⊗≫ (N.β (x' ⊗ B) hR x).hom ▷ x' ⊗≫ ev ▷ (B ⊗ x') ⊗≫
          B ◁ (𝟙 x' ⊗≫ cvL ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') ⊗≫ 𝟙 _ := by
        rw [zL]; simp [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ⊗≫ (N.β (x' ⊗ B) hR x).hom ▷ x' ⊗≫
          (𝟙 (x ⊗ (x' ⊗ B)) ⊗≫ ev ▷ B ⊗≫ B ◁ cvL ⊗≫ 𝟙 ((B ⊗ x') ⊗ x)) ▷ x' ⊗≫
          (B ⊗ x') ◁ ev ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ⊗≫ ((N.β (x' ⊗ B) hR x).hom ≫ x ◁ g) ▷ x' ⊗≫
          w ▷ x' ⊗≫ (B ⊗ x') ◁ ev ⊗≫ 𝟙 _ := by rw [← hw]; monoidal
    _ = 𝟙 _ ⊗≫ ((x' ⊗ B) ◁ cv ≫ g ▷ (x ⊗ x')) ⊗≫
          (N.β ((B ⊗ x') ⊗ (x' ⊗ x)) (N.tensor_mem hQ hE) x).hom ▷ x' ⊗≫
          w ▷ x' ⊗≫ (B ⊗ x') ◁ ev ⊗≫ 𝟙 _ := by
        rw [← N.natural_left hR (N.tensor_mem hQ hE) g x]; monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (B ⊗ x') ◁ (x' ⊗ x) ◁ cv ⊗≫
          (B ⊗ x') ◁ (N.β (x' ⊗ x) hE x).hom ▷ x' ⊗≫
          ((N.β (B ⊗ x') hQ x).hom ≫ (N.β (B ⊗ x') hQ x).inv) ▷ ((x' ⊗ x) ⊗ x') ⊗≫
          (B ⊗ x') ◁ ev ▷ (x ⊗ x') ⊗≫ (B ⊗ x') ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, N.β_tensor_left (B ⊗ x') (x' ⊗ x) hQ hE]
        simp only [w]; monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (B ⊗ x') ◁ ((ρ_ (x' ⊗ x)).inv ≫ (x' ⊗ x) ◁ cv ≫
            (α_ (x' ⊗ x) x x').inv ≫ (N.β (x' ⊗ x) hE x).hom ▷ x' ≫
            (α_ x (x' ⊗ x) x').hom) ⊗≫
          (B ⊗ x') ◁ ev ▷ (x ⊗ x') ⊗≫ (B ⊗ x') ◁ ev ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (B ⊗ x') ◁ N.swingEval cv ev hE ⊗≫ 𝟙 _ := by
        rw [N.β_coev cv (x' ⊗ x) hE]; simp [swingEval]; monoidal
    _ = _ := by rw [hswing]; simp only [g]; monoidal

/-- **The curl of an edge under a neutral product is straight.** -/
theorem curl_eq (z : (𝟙 x ⊗≫ cv ▷ x ⊗≫ x ◁ evL ⊗≫ 𝟙 x) = 𝟙 x)
    (zL : (𝟙 x' ⊗≫ cvL ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') = 𝟙 x')
    (hE : N.mem (x' ⊗ x)) (hswing : N.swingEval cv ev hE = evL)
    (hR : N.mem (x' ⊗ B)) (hQ : N.mem (B ⊗ x')) :
    (𝟙 B ⊗≫ cv ▷ B ⊗≫ x ◁ N.rotate cv ev B hR ⊗≫ (N.β (B ⊗ x') hQ x).inv ⊗≫
        𝟙 ((B ⊗ x') ⊗ x)) =
      (𝟙 B ⊗≫ B ◁ cvL ⊗≫ 𝟙 ((B ⊗ x') ⊗ x)) := by
  calc _ = 𝟙 _ ⊗≫ (cv ▷ B ≫ (x ⊗ x') ◁ (𝟙 B ⊗≫ B ◁ cvL ⊗≫ 𝟙 ((B ⊗ x') ⊗ x))) ⊗≫
          x ◁ (N.β (B ⊗ x') hQ x').inv ▷ x ⊗≫
          ((x ⊗ (B ⊗ x')) ◁ evL ≫ (N.β (B ⊗ x') hQ x).inv ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [N.rotate_eq_of_swingEval zL hE hswing hR hQ]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ cvL ⊗≫ (cv ▷ (B ⊗ x') ⊗≫ x ◁ (N.β (B ⊗ x') hQ x').inv ⊗≫
            (N.β (B ⊗ x') hQ x).inv ▷ x' ⊗≫ 𝟙 _ :
            𝟙_ C ⊗ (B ⊗ x') ⟶ (B ⊗ x') ⊗ (x ⊗ x')) ▷ x ⊗≫
          (B ⊗ x') ◁ (x ◁ evL) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange (N.β (B ⊗ x') hQ x).inv]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ cvL ⊗≫ (B ⊗ x') ◁ (𝟙 x ⊗≫ cv ▷ x ⊗≫ x ◁ evL ⊗≫ 𝟙 x) ⊗≫ 𝟙 _ := by
        have h := N.β_inv_natural_right (B ⊗ x') hQ cv
        rw [BookCells.β_inv_tensor_right N hQ x x'] at h
        have hu : (N.β (B ⊗ x') hQ (𝟙_ C)).inv = (λ_ (B ⊗ x')).hom ≫ (ρ_ (B ⊗ x')).inv := by
          refine Iso.inv_ext ?_
          rw [N.β_unit_right (B ⊗ x') hQ]; simp
        rw [hu] at h
        have h' : (cv ▷ (B ⊗ x') ⊗≫ x ◁ (N.β (B ⊗ x') hQ x').inv ⊗≫
            (N.β (B ⊗ x') hQ x).inv ▷ x' ⊗≫ 𝟙 _ :
            𝟙_ C ⊗ (B ⊗ x') ⟶ (B ⊗ x') ⊗ (x ⊗ x')) =
            (λ_ (B ⊗ x')).hom ≫ (ρ_ (B ⊗ x')).inv ≫ (B ⊗ x') ◁ cv := by
          refine (?_ : _ = _).trans (h.trans ?_) <;> monoidal
        rw [h']; monoidal
    _ = _ := by rw [z]; monoidal

/-- A loop whose return a pairing of two members passes, closed by any morphism, comes out
behind that pairing. -/
theorem loop_pass {T Q Y : C} (h1 : N.mem (𝟙_ C)) (hT : N.mem T) (hQ : N.mem Q)
    (cv : 𝟙_ C ⟶ x ⊗ x') (e : x ⊗ x' ⟶ Y) (eT : T ⊗ Q ⟶ 𝟙_ C) :
    (𝟙 (T ⊗ Q) ⊗≫ cv ▷ (T ⊗ Q) ⊗≫ x ◁ (N.β T hT x').inv ▷ Q ⊗≫
        (x ⊗ T) ◁ (N.β Q hQ x').inv ⊗≫ x ◁ eT ▷ x' ⊗≫ e) = eT ≫ cv ≫ e := by
  have hn := N.β_inv_natural_left (N.tensor_mem hT hQ) h1 eT x'
  have hu : (N.β (𝟙_ C) h1 x').inv = (ρ_ x').hom ≫ (λ_ x').inv := by
    refine Iso.inv_ext ?_
    rw [N.β_unit h1]; simp
  have hb : (N.β (T ⊗ Q) (N.tensor_mem hT hQ) x').inv =
      (α_ x' T Q).inv ≫ (N.β T hT x').inv ▷ Q ≫ (α_ T x' Q).hom ≫
        T ◁ (N.β Q hQ x').inv ≫ (α_ T Q x').inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left T Q hT hQ (N.tensor_mem hT hQ) x']
    simp
  rw [hb, hu] at hn
  calc _ = 𝟙 _ ⊗≫ cv ▷ (T ⊗ Q) ⊗≫
        x ◁ ((α_ x' T Q).inv ≫ (N.β T hT x').inv ▷ Q ≫ (α_ T x' Q).hom ≫
          T ◁ (N.β Q hQ x').inv ≫ (α_ T Q x').inv ≫ eT ▷ x') ⊗≫ e := by monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ (T ⊗ Q) ≫ (x ⊗ x') ◁ eT) ⊗≫ e := by
      simp only [Category.assoc] at hn ⊢
      rw [← hn]; monoidal
    _ = 𝟙 _ ⊗≫ eT ⊗≫ (cv ≫ e) := by rw [← whisker_exchange]; monoidal
    _ = _ := by monoidal

end DefectTQFT.NeutralBraiding

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {x01 x01' x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' q02 q13 : C}

/-- **The saddle of a negative coupon before its opening**: whatever follows on the edge `01`
and the triangle `012` backwards acts in a loop beside the path. -/
theorem saddle_tetraNeg_slide (h1 : N.mem (𝟙_ C)) (cv01 : 𝟙_ C ⟶ x01 ⊗ x01')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z13 : (𝟙 q13 ⊗≫ cv13 ▷ q13 ⊗≫ x13 ◁ eQ13 ⊗≫ 𝟙 x13) = p13)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) {Y : C}
    (F : x01 ⊗ ((x12' ⊗ x01') ⊗ q02) ⟶ Y) :
    x03 ◁ BookPicture.saddle (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
        (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (fallCell ev03 (x01 ⊗ x13)) (rightCell N F h' x13) =
    pairCell (fallCell ev03 (x02 ⊗ x23))
      (𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ coevThreeRight cQ02 cv01 cv12 ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ ((x12' ⊗ x01') ⊗ q02)) ⊗≫
          x01 ◁ (N.β ((x12' ⊗ x01') ⊗ q02) h' x12).inv ⊗≫ F ▷ x12) ▷
          (x23 ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫ Y ◁ riseCell ev12 ev23 p13) := by
  let T := triangle x02' x01 x12
  let Q := (x12' ⊗ x01') ⊗ q02
  let D := (x23' ⊗ x12') ⊗ q13
  let R : (x12 ⊗ x23) ⊗ D ⟶ x13 :=
    𝟙 _ ⊗≫ x12 ◁ ev23 ▷ (x12' ⊗ q13) ⊗≫ ev12 ▷ q13 ⊗≫ p13
  let r : x12 ⊗ (x23 ⊗ D) ⟶ x13 := (α_ x12 x23 D).inv ≫ R
  let cT : 𝟙_ C ⟶ T ⊗ Q := coevThreeRight cQ02 cv01 cv12
  let mid : (x02 ⊗ x23) ⊗ D ⟶ (x01 ⊗ x13) ⊗ Q :=
    𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ D) ◁ cT ⊗≫
      x02 ◁ x23 ◁ (N.β T h D).inv ▷ Q ⊗≫
      x02 ◁ (N.β T h x23).inv ▷ (D ⊗ Q) ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ D ⊗ Q) ⊗≫
      x01 ◁ R ▷ Q ⊗≫ 𝟙 _
  let L : x02 ⟶ Y ⊗ x12 :=
    𝟙 x02 ⊗≫ x02 ◁ cT ⊗≫ ev02 ▷ ((x01 ⊗ x12) ⊗ Q) ⊗≫ x01 ◁ (N.β Q h' x12).inv ⊗≫
      F ▷ x12
  have hmid : (mid ≫ rightCell N F h' x13) = 𝟙 _ ⊗≫ L ▷ (x23 ⊗ D) ⊗≫ Y ◁ r := by
    have hx : (N.β T h (x23 ⊗ D)).inv = (α_ x23 D T).hom ≫ x23 ◁ (N.β T h D).inv ≫
        (α_ x23 T D).inv ≫ (N.β T h x23).inv ▷ D ≫ (α_ T x23 D).hom :=
      β_inv_tensor_right N h x23 D
    have hb : (N.β (T ⊗ Q) (N.tensor_mem h h') (x23 ⊗ D)).inv =
        (α_ (x23 ⊗ D) T Q).inv ≫ (N.β T h (x23 ⊗ D)).inv ▷ Q ≫ (α_ T (x23 ⊗ D) Q).hom ≫
          T ◁ (N.β Q h' (x23 ⊗ D)).inv ≫ (α_ T Q (x23 ⊗ D)).inv := by
      refine Iso.inv_ext ?_
      rw [N.β_tensor_left T Q h h' (N.tensor_mem h h') (x23 ⊗ D)]
      simp
    have hr := N.β_inv_natural_right Q h' r
    rw [β_inv_tensor_right N h' x12 (x23 ⊗ D)] at hr
    have hc := N.β_inv_natural_left h1 (N.tensor_mem h h') cT (x23 ⊗ D)
    have hu : (N.β (𝟙_ C) h1 (x23 ⊗ D)).inv =
        (ρ_ (x23 ⊗ D)).hom ≫ (λ_ (x23 ⊗ D)).inv := by
      refine Iso.inv_ext ?_
      rw [N.β_unit h1]; simp
    rw [hu] at hc
    calc mid ≫ rightCell N F h' x13
        = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ D) ◁ cT ⊗≫
            x02 ◁ (N.β T h (x23 ⊗ D)).inv ▷ Q ⊗≫
            ev02 ▷ ((x01 ⊗ x12) ⊗ (x23 ⊗ D) ⊗ Q) ⊗≫
            x01 ◁ (r ▷ Q ≫ (N.β Q h' x13).inv) ⊗≫ F ▷ x13 ⊗≫ 𝟙 _ := by
          rw [hx]
          simp only [mid, r, rightCell]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ ((x23 ⊗ D) ◁ cT ⊗≫ (N.β T h (x23 ⊗ D)).inv ▷ Q ⊗≫
              𝟙 (T ⊗ ((x23 ⊗ D) ⊗ Q))) ⊗≫
            (ev02 ▷ ((x01 ⊗ x12) ⊗ ((x23 ⊗ D) ⊗ Q)) ≫
              𝟙_ C ◁ ((x01 ⊗ x12) ◁ (N.β Q h' (x23 ⊗ D)).inv)) ⊗≫
            x01 ◁ (N.β Q h' x12).inv ▷ (x23 ⊗ D) ⊗≫
            ((x01 ⊗ Q) ◁ r ≫ F ▷ x13) ⊗≫ 𝟙 _ := by
          rw [hr]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ ((x23 ⊗ D) ◁ cT ≫
              (N.β (T ⊗ Q) (N.tensor_mem h h') (x23 ⊗ D)).inv) ⊗≫
            ev02 ▷ ((x01 ⊗ x12) ⊗ (Q ⊗ (x23 ⊗ D))) ⊗≫
            x01 ◁ (N.β Q h' x12).inv ▷ (x23 ⊗ D) ⊗≫
            (F ▷ (x12 ⊗ (x23 ⊗ D)) ≫ Y ◁ r) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, whisker_exchange F, hb]; monoidal
      _ = _ := by
          rw [hc]; simp only [L]; monoidal
  calc _ = 𝟙 _ ⊗≫ ((x03 ⊗ x03') ◁
          (𝟙 ((x02 ⊗ x23) ⊗ D) ⊗≫ ((x02 ⊗ x23) ⊗ D) ◁ cT ⊗≫
            x02 ◁ x23 ◁ (N.β T h D).inv ▷ Q ⊗≫
            x02 ◁ (N.β T h x23).inv ▷ (D ⊗ Q) ⊗≫
            ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ D ⊗ Q) ⊗≫
            x01 ◁ (cv13 ▷ ((x12 ⊗ x23) ⊗ D) ≫
              (x13 ⊗ x13') ◁ (𝟙 _ ⊗≫ x12 ◁ ev23 ▷ (x12' ⊗ q13) ⊗≫
                ev12 ▷ q13 ⊗≫ 𝟙 q13)) ▷ Q ⊗≫
            (x01 ⊗ x13) ◁ eQ13 ▷ Q ⊗≫ 𝟙 ((x01 ⊗ x13) ⊗ Q)) ≫
          ev03 ▷ ((x01 ⊗ x13) ⊗ Q)) ⊗≫ rightCell N F h' x13 := by
        simp only [BookPicture.saddle, tetraNeg, uninsert, split, cT, coevThreeRight,
          evThreeRight, pairCell, fallCell]
        monoidal
    _ = 𝟙 _ ⊗≫ ev03 ▷ ((x02 ⊗ x23) ⊗ D) ⊗≫ ((mid ≫ rightCell N F h' x13)) := by
        rw [← whisker_exchange, whisker_exchange ev03]
        simp only [mid, R]
        rw [← z13]
        monoidal
    _ = _ := by
        rw [hmid]
        simp only [pairCell, fallCell, L, r, R, riseCell, D, cT, Q]; monoidal

/-- The loop beside the path: the edge `01` with a cut on it, and a pair of `12`. -/
theorem saddle_loop {X : C} (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (cv01 : 𝟙_ C ⟶ x01 ⊗ x01')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (p02 : q02 ⟶ x02)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12)
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (zL12 : (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') = 𝟙 x12')
    (hE : N.mem (x12' ⊗ x12)) (hswing : N.swingEval cv12 ev12 hE = eR12)
    (hR : N.mem (x12' ⊗ (x01' ⊗ q02))) (hQ : N.mem ((x01' ⊗ q02) ⊗ x12'))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) (κ : x01 ⟶ X ⊗ x01) {ω : 𝟙_ C ⟶ X}
    (hω : cv01 ≫ κ ▷ x01' ≫ (α_ X x01 x01').hom ≫ X ◁ ev01 ≫ (ρ_ X).hom = ω) :
    (𝟙 x02 ⊗≫ x02 ◁ coevThreeRight cQ02 cv01 cv12 ⊗≫
        ev02 ▷ ((x01 ⊗ x12) ⊗ ((x12' ⊗ x01') ⊗ q02)) ⊗≫
        x01 ◁ (N.β ((x12' ⊗ x01') ⊗ q02) h' x12).inv ⊗≫
        (κ ▷ ((x12' ⊗ x01') ⊗ q02) ≫ (α_ X x01 _).hom ≫
          X ◁ (((ρ_ x01).inv ≫ x01 ◁ cv12 ≫ (α_ x01 x12 x12').inv) ▷ _ ≫
            rightCell N (riseCell ev01 ev12 p02) h' x12')) ▷ x12) =
      𝟙 x02 ⊗≫ ω ▷ x02 ⊗≫ (X ⊗ x02) ◁ cvL12 ⊗≫ 𝟙 ((X ⊗ (x02 ⊗ x12')) ⊗ x12) := by
  let Q := (x12' ⊗ x01') ⊗ q02
  let W := x01' ⊗ q02
  let cT : 𝟙_ C ⟶ triangle x02' x01 x12 ⊗ Q := coevThreeRight cQ02 cv01 cv12
  let ev : x01 ⊗ x01' ⟶ X := κ ▷ x01' ≫ (α_ X x01 x01').hom ≫ X ◁ ev01 ≫ (ρ_ X).hom
  let F : x01 ⊗ Q ⟶ X ⊗ (x02 ⊗ x12') :=
    𝟙 _ ⊗≫ x01 ◁ cv12 ▷ Q ⊗≫ (x01 ⊗ x12) ◁ (N.β Q h' x12').inv ⊗≫
      x01 ◁ ev12 ▷ ((x01' ⊗ q02) ⊗ x12') ⊗≫ ev ▷ (q02 ⊗ x12') ⊗≫
      X ◁ p02 ▷ x12' ⊗≫ 𝟙 _
  have hF : κ ▷ Q ≫ (α_ X x01 _).hom ≫
      X ◁ (((ρ_ x01).inv ≫ x01 ◁ cv12 ≫ (α_ x01 x12 x12').inv) ▷ _ ≫
        rightCell N (riseCell ev01 ev12 p02) h' x12') = F := by
    let G : Q ⟶ x01' ⊗ (q02 ⊗ x12') :=
      𝟙 _ ⊗≫ cv12 ▷ Q ⊗≫ x12 ◁ (N.β Q h' x12').inv ⊗≫
        ev12 ▷ ((x01' ⊗ q02) ⊗ x12') ⊗≫ 𝟙 _
    calc _ = 𝟙 _ ⊗≫ (κ ▷ Q ≫ (X ⊗ x01) ◁ G) ⊗≫ X ◁ ev01 ▷ (q02 ⊗ x12') ⊗≫
          X ◁ p02 ▷ x12' ⊗≫ 𝟙 _ := by
          simp only [G, rightCell, riseCell, Q]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [G, F, ev]; monoidal
  rw [hF]
  let rot : Q ⟶ W ⊗ x12' := (α_ x12' x01' q02).hom ≫ N.rotate cv12 ev12 W hR
  have hrot : (𝟙 Q ⊗≫ cv12 ▷ Q ⊗≫ x12 ◁ (N.β Q h' x12').inv ⊗≫
      ev12 ▷ (W ⊗ x12') ⊗≫ 𝟙 (W ⊗ x12')) = rot := by
    have hn := N.β_inv_natural_left h' hR (α_ x12' x01' q02).hom x12'
    calc _ = 𝟙 _ ⊗≫ cv12 ▷ Q ⊗≫
          x12 ◁ ((N.β Q h' x12').inv ≫ (α_ x12' x01' q02).hom ▷ x12') ⊗≫
          ev12 ▷ (W ⊗ x12') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (cv12 ▷ Q ≫ (x12 ⊗ x12') ◁ (α_ x12' x01' q02).hom) ⊗≫
          x12 ◁ (N.β (x12' ⊗ W) hR x12').inv ⊗≫ ev12 ▷ (W ⊗ x12') ⊗≫ 𝟙 _ := by
        rw [← hn]; monoidal
      _ = (α_ x12' x01' q02).hom ≫ (𝟙 (x12' ⊗ W) ⊗≫
          ((λ_ (x12' ⊗ W)).inv ≫ cv12 ▷ (x12' ⊗ W) ≫
            (α_ x12 x12' (x12' ⊗ W)).hom ≫ x12 ◁ (N.β (x12' ⊗ W) hR x12').inv) ⊗≫
          ev12 ▷ (W ⊗ x12') ⊗≫ 𝟙 (W ⊗ x12')) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← N.β_coev cv12 (x12' ⊗ W) hR]; simp only [rot, rotate]; monoidal
  have hbox : (𝟙 W ⊗≫ cv12 ▷ W ⊗≫ (N.β Q h' x12).inv ⊗≫ rot ▷ x12 ⊗≫
      𝟙 ((W ⊗ x12') ⊗ x12)) = (𝟙 W ⊗≫ W ◁ cvL12 ⊗≫ 𝟙 ((W ⊗ x12') ⊗ x12)) := by
    calc _ = 𝟙 _ ⊗≫ cv12 ▷ W ⊗≫ ((N.β Q h' x12).inv ≫ rot ▷ x12) ⊗≫ 𝟙 _ := by monoidal
      _ = (𝟙 W ⊗≫ cv12 ▷ W ⊗≫ x12 ◁ N.rotate cv12 ev12 W hR ⊗≫
            (N.β (W ⊗ x12') hQ x12).inv ⊗≫ 𝟙 ((W ⊗ x12') ⊗ x12)) := by
        rw [← N.β_inv_natural_left h' hQ rot x12]
        simp only [rot]; monoidal
      _ = _ := by
        simp only [W]
        refine (?_ : _ = _).trans ((N.curl_eq z12 zL12 hE hswing hR hQ).trans ?_) <;> monoidal
  calc _
      = 𝟙 _ ⊗≫ x02 ◁ cQ02 ⊗≫
          ((x02 ⊗ x02') ◁ (cv01 ▷ q02 ⊗≫ x01 ◁ cv12 ▷ W ⊗≫
            𝟙 ((x01 ⊗ x12) ⊗ Q)) ≫ ev02 ▷ ((x01 ⊗ x12) ⊗ Q)) ⊗≫
          x01 ◁ (N.β Q h' x12).inv ⊗≫ F ▷ x12 ⊗≫ 𝟙 _ := by
        simp only [coevThreeRight, Q, W]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02) ⊗≫ cv01 ▷ q02 ⊗≫
          x01 ◁ (𝟙 W ⊗≫ cv12 ▷ W ⊗≫ (N.β Q h' x12).inv ⊗≫
            (𝟙 Q ⊗≫ cv12 ▷ Q ⊗≫ x12 ◁ (N.β Q h' x12').inv ⊗≫
              ev12 ▷ (W ⊗ x12') ⊗≫ 𝟙 (W ⊗ x12')) ▷ x12 ⊗≫ 𝟙 ((W ⊗ x12') ⊗ x12)) ⊗≫
          ev ▷ q02 ▷ (x12' ⊗ x12) ⊗≫ X ◁ p02 ▷ (x12' ⊗ x12) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [F]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02) ⊗≫ cv01 ▷ q02 ⊗≫
          ((x01 ⊗ x01') ◁ (q02 ◁ cvL12) ≫ ev ▷ (q02 ⊗ (x12' ⊗ x12))) ⊗≫
          X ◁ p02 ▷ (x12' ⊗ x12) ⊗≫ 𝟙 _ := by
        rw [hrot, hbox]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02) ⊗≫ (cv01 ≫ ev) ▷ q02 ⊗≫
          X ◁ (q02 ◁ cvL12 ≫ p02 ▷ (x12' ⊗ x12)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02) ⊗≫
          (ω ▷ q02 ≫ X ◁ p02) ⊗≫ (X ⊗ x02) ◁ cvL12 ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, show cv01 ≫ ev = ω from hω]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) ⊗≫
          ω ▷ x02 ⊗≫ (X ⊗ x02) ◁ cvL12 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z02]; monoidal

/-- **The saddle of a negative coupon with a cut** on the edge `01` carries the sweep of `013` and
`012` backwards to that of `023` and `123` backwards, and the loop of the cut. -/
theorem saddle_tetraNeg_cut {X : C} (h1 : N.mem (𝟙_ C)) (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02)
    (p02 : q02 ⟶ x02) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z13 : (𝟙 q13 ⊗≫ cv13 ▷ q13 ⊗≫ x13 ◁ eQ13 ⊗≫ 𝟙 x13) = p13)
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (zL12 : (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') = 𝟙 x12')
    (hE : N.mem (x12' ⊗ x12)) (hswing : N.swingEval cv12 ev12 hE = eR12)
    (hR : N.mem (x12' ⊗ (x01' ⊗ q02))) (hQ : N.mem ((x01' ⊗ q02) ⊗ x12'))
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02))
    (κ : x01 ⟶ X ⊗ x01) {ω : 𝟙_ C ⟶ X}
    (hω : cv01 ≫ κ ▷ x01' ≫ (α_ X x01 x01').hom ≫ X ◁ ev01 ≫ (ρ_ X).hom = ω) :
    x03 ◁ BookPicture.saddle (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
        (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (fallCell ev03 (x01 ⊗ x13))
        ((κ ▷ x13 ≫ (α_ X x01 x13).hom) ▷ _ ≫
          leftCell (openCell N ev01 p02 ev12 cv12 h') X) =
    pairCell (fallCell ev03 (x02 ⊗ x23))
        (leftCell (bendCell ev12 cvL12 ev23 p13) x02) ≫
      (λ_ (x02 ⊗ (x12' ⊗ x13))).inv ≫ ω ▷ (x02 ⊗ (x12' ⊗ x13)) := by
  let Q := (x12' ⊗ x01') ⊗ q02
  let F₀ : x01 ⊗ Q ⟶ x02 ⊗ x12' :=
    ((ρ_ x01).inv ≫ x01 ◁ cv12 ≫ (α_ x01 x12 x12').inv) ▷ Q ≫
      rightCell N (riseCell ev01 ev12 p02) h' x12'
  let F : x01 ⊗ Q ⟶ X ⊗ (x02 ⊗ x12') := κ ▷ Q ≫ (α_ X x01 _).hom ≫ X ◁ F₀
  have e : (κ ▷ x13 ≫ (α_ X x01 x13).hom) ▷ Q ≫
      leftCell (openCell N ev01 p02 ev12 cv12 h') X =
      rightCell N F h' x13 ≫ (α_ X _ x13).hom ≫ X ◁ (α_ x02 x12' x13).hom := by
    calc _ = 𝟙 _ ⊗≫ (κ ▷ (x13 ⊗ Q) ≫ (X ⊗ x01) ◁ (N.β Q h' x13).inv) ⊗≫
          X ◁ F₀ ▷ x13 ⊗≫ 𝟙 _ := by
          simp only [leftCell, openCell, rightCell, F₀, Q]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [rightCell, F]; monoidal
  rw [e]
  refine Eq.trans (?_ : _ = (x03 ◁ BookPicture.saddle (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
        (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (fallCell ev03 (x01 ⊗ x13)) (rightCell N F h' x13)) ≫
      (α_ X _ x13).hom ≫ X ◁ (α_ x02 x12' x13).hom) ?_
  · simp [pairCell]
  rw [saddle_tetraNeg_slide N h1 cv01 ev02 cQ02 ev12 cv12 ev23 ev03 cv13 eQ13 p13 z13 h h']
  simp only [F, F₀, Q]
  rw [saddle_loop N ev01 cv01 ev02 cQ02 p02 ev12 eR12 cv12 cvL12 z02 z12 zL12 hE hswing hR hQ h'
    κ hω]
  calc _ = 𝟙 _ ⊗≫ fallCell ev03 (x02 ⊗ x23) ▷ ((x23' ⊗ x12') ⊗ q13) ⊗≫
        (ω ▷ ((x02 ⊗ x23) ⊗ ((x23' ⊗ x12') ⊗ q13)) ≫
          X ◁ leftCell (bendCell ev12 cvL12 ev23 p13) x02) ⊗≫ 𝟙 _ := by
        simp only [pairCell, leftCell, bendCell]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [pairCell]; monoidal

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The saddle of a negative coupon**, from the triangles `023` and `123` backwards: it carries
the sweep of `013` and `012` backwards to theirs, times the loop of `01`. -/
theorem saddle_tetraNeg (h1 : N.mem (𝟙_ C)) (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02)
    (p02 : q02 ⟶ x02) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z13 : (𝟙 q13 ⊗≫ cv13 ▷ q13 ⊗≫ x13 ◁ eQ13 ⊗≫ 𝟙 x13) = p13)
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (zL12 : (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') = 𝟙 x12')
    (hE : N.mem (x12' ⊗ x12)) (hswing : N.swingEval cv12 ev12 hE = eR12)
    (hR : N.mem (x12' ⊗ (x01' ⊗ q02))) (hQ : N.mem ((x01' ⊗ q02) ⊗ x12'))
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02))
    {d : k} (hd : cv01 ≫ ev01 = d • 𝟙 (𝟙_ C)) :
    x03 ◁ BookPicture.saddle (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
        (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (fallCell ev03 (x01 ⊗ x13)) (openCell N ev01 p02 ev12 cv12 h') =
    d • pairCell (fallCell ev03 (x02 ⊗ x23))
      (leftCell (bendCell ev12 cvL12 ev23 p13) x02) := by
  have H := saddle_tetraNeg_cut N h1 ev01 cv01 ev02 cQ02 p02 ev12 eR12 cv12 cvL12 ev23 ev03 cv13
    eQ13 p13 z02 z13 z12 zL12 hE hswing hR hQ h h' (λ_ x01).inv (ω := d • 𝟙 (𝟙_ C))
    (by rw [← hd]; monoidal)
  calc _ = (x03 ◁ BookPicture.saddle (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
          (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
          (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
        pairCell (fallCell ev03 (x01 ⊗ x13))
          (((λ_ x01).inv ▷ x13 ≫ (α_ (𝟙_ C) x01 x13).hom) ▷ _ ≫
            leftCell (openCell N ev01 p02 ev12 cv12 h') (𝟙_ C))) ≫ (λ_ _).hom := by
        simp only [pairCell, leftCell]; monoidal
    _ = _ := by
        rw [H]
        simp [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

/-- A cup of `02` opened to the triangle `012` backwards. -/
def turnedCup (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (x01' x12' : C) :
    x12' ⊗ x01' ⟶ ((x12' ⊗ x01') ⊗ q02) ⊗ x02' :=
  𝟙 _ ⊗≫ (x12' ⊗ x01') ◁ cv02 ⊗≫ (x12' ⊗ x01' ⊗ x02) ◁ cQ02 ▷ x02' ⊗≫
    (x12' ⊗ x01') ◁ ev02 ▷ (q02 ⊗ x02') ⊗≫ 𝟙 _

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A negative coupon turned round twice. -/
theorem turnRight_turnRight_tetraNeg (h1 : N.mem (𝟙_ C)) {q03 : C}
    (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C) (cv01 : 𝟙_ C ⟶ x01 ⊗ x01')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02)
    (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03)
    (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (eP13 : q13 ⊗ x13' ⟶ 𝟙_ C)
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    BookPicture.turnRight (BookPicture.turnRight
        (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13))
        (coevThreeRight cQ03 cv02 cv23) (evThree eP13 eR12 eR23) =
      (𝟙 _ ⊗≫ (x23' ⊗ x12') ◁ eP13 ▷ (x01' ⊗ q03) ⊗≫
        x23' ◁ turnedCup ev02 cv02 cQ02 x01' x12' ▷ q03 ⊗≫
        (N.β ((x12' ⊗ x01') ⊗ q02) h' x23').inv ▷ (x02' ⊗ q03) ⊗≫ 𝟙 _) := by
  let T := triangle x02' x01 x12
  let Q := (x12' ⊗ x01') ⊗ q02
  let D := (x23' ⊗ x12') ⊗ q13
  let S := (x23' ⊗ x02') ⊗ q03
  let cT : 𝟙_ C ⟶ T ⊗ Q := coevThreeRight cQ02 cv01 cv12
  let Γ : x12' ⊗ x01' ⟶ Q ⊗ x02' := turnedCup ev02 cv02 cQ02 x01' x12'
  let Ψ : x23' ⊗ (x12' ⊗ x01') ⟶ Q ⊗ (x23' ⊗ x02') :=
    𝟙 _ ⊗≫ (x23' ⊗ x12' ⊗ x01') ◁ cv02 ⊗≫
      (x23' ⊗ x12' ⊗ x01' ⊗ x02) ◁ cv23 ▷ x02' ⊗≫
      (x23' ⊗ x12' ⊗ x01' ⊗ x02 ⊗ x23) ◁ cT ▷ (x23' ⊗ x02') ⊗≫
      (x23' ⊗ x12' ⊗ x01' ⊗ x02) ◁ (N.β T h x23).inv ▷ (Q ⊗ x23' ⊗ x02') ⊗≫
      (x23' ⊗ x12' ⊗ x01') ◁ ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ Q ⊗ x23' ⊗ x02') ⊗≫
      (x23' ⊗ x12') ◁ eR01 ▷ (x12 ⊗ x23 ⊗ Q ⊗ x23' ⊗ x02') ⊗≫
      x23' ◁ eR12 ▷ (x23 ⊗ Q ⊗ x23' ⊗ x02') ⊗≫
      eR23 ▷ (Q ⊗ x23' ⊗ x02') ⊗≫ 𝟙 _
  let turned : D ⊗ ((x13' ⊗ x01') ⊗ q03) ⟶ Q ⊗ S :=
    𝟙 _ ⊗≫ (x23' ⊗ x12') ◁ eP13 ▷ (x01' ⊗ q03) ⊗≫ Ψ ▷ q03 ⊗≫ 𝟙 _
  have hΨ : Ψ = 𝟙 _ ⊗≫ x23' ◁ Γ ⊗≫ (N.β Q h' x23').inv ▷ x02' ⊗≫ 𝟙 _ := by
    let Λ : (x12' ⊗ x01') ⊗ (x02 ⊗ T) ⟶ 𝟙_ C :=
      𝟙 _ ⊗≫ (x12' ⊗ x01') ◁ ev02 ▷ (x01 ⊗ x12) ⊗≫ x12' ◁ eR01 ▷ x12 ⊗≫ eR12
    have hΓ : (𝟙 (x12' ⊗ x01') ⊗≫ (x12' ⊗ x01') ◁ cv02 ⊗≫
        (x12' ⊗ x01' ⊗ x02) ◁ cT ▷ x02' ⊗≫ Λ ▷ (Q ⊗ x02') ⊗≫ 𝟙 (Q ⊗ x02')) = Γ := by
      calc _ = 𝟙 _ ⊗≫ (x12' ⊗ x01') ◁ cv02 ⊗≫ (x12' ⊗ x01' ⊗ x02) ◁ cQ02 ▷ x02' ⊗≫
            (x12' ⊗ x01') ◁ ((x02 ⊗ x02') ◁ (cv01 ▷ q02 ⊗≫ x01 ◁ cv12 ▷ (x01' ⊗ q02) ⊗≫
                𝟙 ((x01 ⊗ x12) ⊗ Q)) ≫ ev02 ▷ ((x01 ⊗ x12) ⊗ Q)) ▷ x02' ⊗≫
            x12' ◁ eR01 ▷ (x12 ⊗ Q ⊗ x02') ⊗≫ eR12 ▷ (Q ⊗ x02') ⊗≫ 𝟙 _ := by
            simp only [Λ, cT, coevThreeRight]; monoidal
        _ = 𝟙 _ ⊗≫ (x12' ⊗ x01') ◁ cv02 ⊗≫ (x12' ⊗ x01' ⊗ x02) ◁ cQ02 ▷ x02' ⊗≫
            (x12' ⊗ x01') ◁ ev02 ▷ (q02 ⊗ x02') ⊗≫
            (x12' ⊗ x01') ◁ cv01 ▷ (q02 ⊗ x02') ⊗≫
            x12' ◁ ((x01' ⊗ x01) ◁ cv12 ≫ eR01 ▷ (x12 ⊗ x12')) ▷ (x01' ⊗ q02 ⊗ x02') ⊗≫
            eR12 ▷ (Q ⊗ x02') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
        _ = Γ ⊗≫ x12' ◁ (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') ▷ (q02 ⊗ x02') ⊗≫
            (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') ▷ (x01' ⊗ q02 ⊗ x02') ⊗≫
            𝟙 _ := by rw [whisker_exchange]; simp only [Γ, turnedCup]; monoidal
        _ = _ := by rw [z01, z12]; monoidal
    have hslide : (ρ_ x23).inv ≫ x23 ◁ cT ≫ (α_ x23 T Q).inv ≫ (N.β T h x23).inv ▷ Q ≫
        (α_ T x23 Q).hom = (λ_ x23).inv ≫ cT ▷ x23 ≫ (α_ T Q x23).hom ≫
          T ◁ (N.β Q h' x23).hom := by
      rw [← reassoc_of% (pass_coev N h1 h h' cT x23)]
      simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id, Q, T]
    calc Ψ = 𝟙 _ ⊗≫ (x23' ⊗ x12' ⊗ x01') ◁ cv02 ⊗≫
          (x23' ⊗ x12' ⊗ x01' ⊗ x02) ◁ cv23 ▷ x02' ⊗≫
          (x23' ⊗ x12' ⊗ x01' ⊗ x02) ◁ ((ρ_ x23).inv ≫ x23 ◁ cT ≫ (α_ x23 T Q).inv ≫
            (N.β T h x23).inv ▷ Q ≫ (α_ T x23 Q).hom) ▷ (x23' ⊗ x02') ⊗≫
          x23' ◁ Λ ▷ (x23 ⊗ Q ⊗ x23' ⊗ x02') ⊗≫
          eR23 ▷ (Q ⊗ x23' ⊗ x02') ⊗≫ 𝟙 _ := by simp only [Ψ, Λ]; monoidal
      _ = 𝟙 _ ⊗≫ (x23' ⊗ x12' ⊗ x01') ◁ cv02 ⊗≫
          (x23' ⊗ x12' ⊗ x01' ⊗ x02) ◁ (𝟙_ C ◁ cv23 ≫ cT ▷ (x23 ⊗ x23')) ▷ x02' ⊗≫
          x23' ◁ (((x12' ⊗ x01') ⊗ (x02 ⊗ T)) ◁ ((N.β Q h' x23).hom ▷ (x23' ⊗ x02')) ≫
            Λ ▷ ((x23 ⊗ Q) ⊗ (x23' ⊗ x02'))) ⊗≫
          eR23 ▷ (Q ⊗ x23' ⊗ x02') ⊗≫ 𝟙 _ := by
          rw [hslide]; monoidal
      _ = 𝟙 _ ⊗≫ (x23' ⊗ x12' ⊗ x01') ◁ cv02 ⊗≫
          (x23' ⊗ x12' ⊗ x01' ⊗ x02) ◁ cT ▷ x02' ⊗≫
          x23' ◁ (((x12' ⊗ x01') ⊗ (x02 ⊗ T)) ◁ (Q ◁ cv23 ▷ x02' ⊗≫
              𝟙 ((Q ⊗ x23) ⊗ (x23' ⊗ x02'))) ≫
            Λ ▷ ((Q ⊗ x23) ⊗ (x23' ⊗ x02'))) ⊗≫
          x23' ◁ (N.β Q h' x23).hom ▷ (x23' ⊗ x02') ⊗≫
          eR23 ▷ (Q ⊗ x23' ⊗ x02') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x23' ◁ (𝟙 (x12' ⊗ x01') ⊗≫ (x12' ⊗ x01') ◁ cv02 ⊗≫
            (x12' ⊗ x01' ⊗ x02) ◁ cT ▷ x02' ⊗≫ Λ ▷ (Q ⊗ x02') ⊗≫ 𝟙 (Q ⊗ x02')) ⊗≫
          (x23' ◁ ((ρ_ Q).inv ≫ Q ◁ cv23 ≫ (α_ Q x23 x23').inv ≫
              (N.β Q h' x23).hom ▷ x23' ≫ (α_ x23 Q x23').hom) ≫
            (α_ x23' x23 (Q ⊗ x23')).inv ≫ eR23 ▷ (Q ⊗ x23') ≫
              (λ_ (Q ⊗ x23')).hom) ▷ x02' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [hΓ, N.β_mate cv23 eR23 z23 Q h']
  refine Eq.trans (?_ : _ = turned) ?_
  · let K : 𝟙_ C ⟶ ((x01 ⊗ x12) ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') :=
      cv02 ⊗≫ x02 ◁ cv23 ▷ x02' ⊗≫ (x02 ⊗ x23) ◁ cT ▷ (x23' ⊗ x02') ⊗≫
        x02 ◁ (N.β T h x23).inv ▷ (Q ⊗ x23' ⊗ x02') ⊗≫
        ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ Q ⊗ x23' ⊗ x02') ⊗≫ 𝟙 _
    calc _ = 𝟙 _ ⊗≫ (D ⊗ x13' ⊗ x01' ⊗ q03) ◁ cQ03 ⊗≫
          (D ⊗ x13' ⊗ x01') ◁ ((q03 ⊗ x03') ◁ (K ▷ q03 ⊗≫
              x01 ◁ cv13 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
              𝟙 ((x01 ⊗ x13) ⊗ x13' ⊗ (x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03)) ≫
            eP03 ▷ ((x01 ⊗ x13) ⊗ x13' ⊗ (x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03)) ⊗≫
          (D ⊗ x13') ◁ eR01 ▷ (x13 ⊗ x13' ⊗ (x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          D ◁ eR13 ▷ (x13' ⊗ (x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          (x23' ⊗ x12') ◁ eP13 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          x23' ◁ eR12 ▷ (x23 ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          eR23 ▷ (Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫ 𝟙 _ := by
          simp only [BookPicture.turnRight, tetraNeg, uninsert, split, coevThreeRight, evThree,
            K, cT]
          monoidal
      _ = 𝟙 _ ⊗≫ (D ⊗ x13' ⊗ x01') ◁ (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) ⊗≫
          (D ⊗ x13' ⊗ x01') ◁ K ▷ q03 ⊗≫
          (D ⊗ x13') ◁ ((x01' ⊗ x01) ◁ cv13 ≫ eR01 ▷ (x13 ⊗ x13')) ▷
            ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          D ◁ eR13 ▷ (x13' ⊗ (x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          (x23' ⊗ x12') ◁ eP13 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          x23' ◁ eR12 ▷ (x23 ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          eR23 ▷ (Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (D ⊗ x13') ◁ (x01' ◁ K ⊗≫
            eR01 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02'))) ▷ q03 ⊗≫
          D ◁ (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') ▷
            ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          (x23' ⊗ x12') ◁ eP13 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          x23' ◁ eR12 ▷ (x23 ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          eR23 ▷ (Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫ 𝟙 _ := by
          rw [z03, whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (x23' ⊗ x12') ◁ ((q13 ⊗ x13') ◁ (𝟙 (x01' ⊗ q03) ⊗≫
              (x01' ◁ K ⊗≫ eR01 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02'))) ▷ q03 ⊗≫
              𝟙 ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03)) ≫
            eP13 ▷ ((x12 ⊗ x23) ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03)) ⊗≫
          x23' ◁ eR12 ▷ (x23 ⊗ Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫
          eR23 ▷ (Q ⊗ (x23' ⊗ x02') ⊗ q03) ⊗≫ 𝟙 _ := by
          rw [z13]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [turned, Ψ, K, S]; monoidal
  · simp only [turned]
    rw [hΨ]
    monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The saddle of a negative coupon turned half round, with the new edge cut**: it carries the
sweep of `123` and `023` backwards, with `23` cut and the cut moved past `02`, to that of `012`
and `013` backwards and the loop of the cut moved past `02`. -/
theorem saddleTurned_tetraNeg_cut (h1 : N.mem (𝟙_ C)) {q03 : C} (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C)
    (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C) (cv01 : 𝟙_ C ⟶ x01 ⊗ x01')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (p03 : q03 ⟶ x03) (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (eP13 : q13 ⊗ x13' ⟶ 𝟙_ C)
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (zQ02 : (𝟙 (x02' ⊗ x02) ⊗≫ (x02' ⊗ x02) ◁ cQ02 ⊗≫ x02' ◁ ev02 ▷ q02 ⊗≫ eQ02) = eR02)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (zP13 : (𝟙 (x13 ⊗ x13') ⊗≫ x13 ◁ cQ13 ▷ x13' ⊗≫ ev13 ▷ (q13 ⊗ x13') ⊗≫ eP13) = ev13)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02))
    {Y Y' : C} (κ : x23 ⟶ Y ⊗ x23) (mv : x02 ⊗ Y ⟶ Y' ⊗ x02) {ω : 𝟙_ C ⟶ Y'}
    (hω : (ρ_ x02).inv ≫ x02 ◁ (cv23 ≫ κ ▷ x23' ≫ (α_ Y x23 x23').hom ≫ Y ◁ ev23 ≫
      (ρ_ Y).hom) ≫ mv = (λ_ x02).inv ≫ ω ▷ x02) :
    (x02 ⊗ (x12' ⊗ x13)) ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
          (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13))
          (coevThreeRight cQ03 cv02 cv23) (evThree eP13 eR12 eR23))
        (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
        (coevThreeRight cQ13 cv12 cv23) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (leftCell (closeCell eR12 ev13) x02 ≫ x02 ◁ κ ≫ (α_ x02 Y x23).inv ≫
          mv ▷ x23 ≫ (α_ Y' x02 x23).hom) (leftCell (riseCell ev02 ev23 p03) Y') =
    pairCell (shutCell N ev02 ev12 h) (riseCell ev01 ev13 p03) ≫
      (λ_ x03).inv ≫ ω ▷ x03 := by
  let T := triangle x02' x01 x12
  let Q := (x12' ⊗ x01') ⊗ q02
  let D := (x23' ⊗ x12') ⊗ q13
  let P := (x13' ⊗ x01') ⊗ q03
  let S := (x23' ⊗ x02') ⊗ q03
  let cT : 𝟙_ C ⟶ T ⊗ Q := coevThreeRight cQ02 cv01 cv12
  let eT : T ⊗ Q ⟶ 𝟙_ C := evThreeRight eQ02 ev01 ev12
  let ι : x13 ⟶ q13 := 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13
  let J : x23' ⊗ (x12' ⊗ x13) ⟶ D := x23' ◁ (x12' ◁ ι) ⊗≫ 𝟙 D
  let Γ : x12' ⊗ x01' ⟶ Q ⊗ x02' := turnedCup ev02 cv02 cQ02 x01' x12'
  let turned : D ⊗ P ⟶ Q ⊗ S :=
    𝟙 _ ⊗≫ (x23' ⊗ x12') ◁ eP13 ▷ (x01' ⊗ q03) ⊗≫ x23' ◁ Γ ▷ q03 ⊗≫
      (N.β Q h' x23').inv ▷ (x02' ⊗ q03) ⊗≫ 𝟙 _
  let E : T ⊗ (x12' ⊗ x01') ⟶ x02' :=
    𝟙 _ ⊗≫ (x02' ⊗ x01) ◁ ev12 ▷ x01' ⊗≫ x02' ◁ ev01 ⊗≫ 𝟙 x02'
  let eQ : x23 ⊗ x23' ⟶ Y := κ ▷ x23' ≫ (α_ Y x23 x23').hom ≫ Y ◁ ev23 ≫ (ρ_ Y).hom
  have hQ : (ρ_ x02).inv ≫ x02 ◁ (cv23 ≫ eQ) ≫ mv = (λ_ x02).inv ≫ ω ▷ x02 := hω
  let rise : (x02 ⊗ x23) ⊗ S ⟶ Y' ⊗ x03 :=
    𝟙 _ ⊗≫ x02 ◁ eQ ▷ (x02' ⊗ q03) ⊗≫ mv ▷ (x02' ⊗ q03) ⊗≫ Y' ◁ ev02 ▷ q03 ⊗≫ Y' ◁ p03
  have hcells : pairCell (leftCell (closeCell eR12 ev13) x02 ≫ x02 ◁ κ ≫ (α_ x02 Y x23).inv ≫
        mv ▷ x23 ≫ (α_ Y' x02 x23).hom) (leftCell (riseCell ev02 ev23 p03) Y') =
      𝟙 _ ⊗≫ leftCell (closeCell (x23 := x23) eR12 ev13) x02 ▷ S ⊗≫ rise := by
    calc _ = 𝟙 _ ⊗≫ leftCell (closeCell (x23 := x23) eR12 ev13) x02 ▷ S ⊗≫
          x02 ◁ κ ▷ (x23' ⊗ x02' ⊗ q03) ⊗≫
          (mv ▷ ((x23 ⊗ x23') ⊗ (x02' ⊗ q03)) ≫ (Y' ⊗ x02) ◁ (ev23 ▷ (x02' ⊗ q03))) ⊗≫
          Y' ◁ ev02 ▷ q03 ⊗≫ Y' ◁ p03 := by
          simp only [pairCell, leftCell, riseCell, S]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [rise, eQ, S]; monoidal
  let L₁ : x02 ⊗ (T ⊗ (x12' ⊗ x01')) ⟶ Y' :=
    𝟙 _ ⊗≫ x02 ◁ cv23 ▷ (T ⊗ (x12' ⊗ x01')) ⊗≫
      (x02 ⊗ x23) ◁ (N.β T h x23').inv ▷ (x12' ⊗ x01') ⊗≫
      (x02 ⊗ x23) ◁ T ◁ x23' ◁ Γ ⊗≫
      (x02 ⊗ x23) ◁ T ◁ (N.β Q h' x23').inv ▷ x02' ⊗≫ (x02 ⊗ x23) ◁ eT ▷ (x23' ⊗ x02') ⊗≫
      x02 ◁ eQ ▷ x02' ⊗≫ mv ▷ x02' ⊗≫
          Y' ◁ ev02 ⊗≫ 𝟙 Y'
  have hcore : L₁ = (x02 ◁ E ≫ ev02) ≫ ω := by
    have hg : (𝟙 (T ⊗ (x12' ⊗ x01')) ⊗≫ T ◁ Γ ⊗≫ eT ▷ x02' ⊗≫ 𝟙 x02') = E := by
      calc _ = 𝟙 _ ⊗≫ ((T ⊗ (x12' ⊗ x01')) ◁ (cv02 ⊗≫ x02 ◁ cQ02 ▷ x02' ⊗≫
              ev02 ▷ (q02 ⊗ x02') ⊗≫ 𝟙 (q02 ⊗ x02')) ≫
            (𝟙 _ ⊗≫ (x02' ⊗ x01) ◁ ev12 ▷ x01' ⊗≫ x02' ◁ ev01 ⊗≫ 𝟙 x02' :
              T ⊗ (x12' ⊗ x01') ⟶ x02') ▷ (q02 ⊗ x02')) ⊗≫
            eQ02 ▷ x02' ⊗≫ 𝟙 _ := by
            simp only [Γ, turnedCup, eT, evThreeRight]; monoidal
        _ = 𝟙 _ ⊗≫ E ⊗≫ x02' ◁ cv02 ⊗≫
            (𝟙 (x02' ⊗ x02) ⊗≫ (x02' ⊗ x02) ◁ cQ02 ⊗≫ x02' ◁ ev02 ▷ q02 ⊗≫ eQ02) ▷ x02' ⊗≫
            𝟙 _ := by rw [whisker_exchange]; simp only [E]; monoidal
        _ = 𝟙 _ ⊗≫ E ⊗≫ (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') ⊗≫ 𝟙 _ := by
            rw [zQ02]; monoidal
        _ = _ := by rw [z02]; monoidal
    have hp : (𝟙 (T ⊗ Q) ⊗≫ cv23 ▷ (T ⊗ Q) ⊗≫ x23 ◁ (N.β T h x23').inv ▷ Q ⊗≫
        (x23 ⊗ T) ◁ (N.β Q h' x23').inv ⊗≫ x23 ◁ eT ▷ x23' ⊗≫ eQ) = eT ≫ cv23 ≫ eQ := by
      refine (?_ : _ = _).trans (N.loop_pass h1 h h' cv23 eQ eT)
      monoidal
    calc L₁ = 𝟙 _ ⊗≫ x02 ◁ cv23 ▷ (T ⊗ (x12' ⊗ x01')) ⊗≫
          (x02 ⊗ x23) ◁ ((N.β T h x23').inv ▷ (x12' ⊗ x01') ≫ (T ⊗ x23') ◁ Γ) ⊗≫
          (x02 ⊗ x23) ◁ T ◁ (N.β Q h' x23').inv ▷ x02' ⊗≫
          (x02 ⊗ x23) ◁ eT ▷ (x23' ⊗ x02') ⊗≫ x02 ◁ eQ ▷ x02' ⊗≫ mv ▷ x02' ⊗≫
          Y' ◁ ev02 ⊗≫ 𝟙 Y' := by
          simp only [L₁]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (cv23 ▷ (T ⊗ (x12' ⊗ x01')) ≫ (x23 ⊗ x23') ◁ (T ◁ Γ)) ⊗≫
          (x02 ⊗ x23) ◁ (N.β T h x23').inv ▷ (Q ⊗ x02') ⊗≫
          (x02 ⊗ x23) ◁ T ◁ (N.β Q h' x23').inv ▷ x02' ⊗≫
          (x02 ⊗ x23) ◁ eT ▷ (x23' ⊗ x02') ⊗≫ x02 ◁ eQ ▷ x02' ⊗≫ mv ▷ x02' ⊗≫
          Y' ◁ ev02 ⊗≫ 𝟙 Y' := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ T ◁ Γ ⊗≫ x02 ◁ (𝟙 (T ⊗ Q) ⊗≫ cv23 ▷ (T ⊗ Q) ⊗≫
            x23 ◁ (N.β T h x23').inv ▷ Q ⊗≫ (x23 ⊗ T) ◁ (N.β Q h' x23').inv ⊗≫
            x23 ◁ eT ▷ x23' ⊗≫ eQ) ▷ x02' ⊗≫ mv ▷ x02' ⊗≫ Y' ◁ ev02 ⊗≫ 𝟙 Y' := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ E ⊗≫ ((ρ_ x02).inv ≫ x02 ◁ (cv23 ≫ eQ) ≫ mv) ▷ x02' ⊗≫
          Y' ◁ ev02 ⊗≫ 𝟙 Y' := by rw [← hg, hp]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ E ⊗≫ (ω ▷ (x02 ⊗ x02') ≫ Y' ◁ ev02) ⊗≫ 𝟙 Y' := by
          rw [hQ]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  let pre : (x02 ⊗ (x12' ⊗ x13)) ⊗ (T ⊗ P) ⟶ (x02 ⊗ (T ⊗ (x12' ⊗ x01'))) ⊗ q03 :=
    𝟙 _ ⊗≫ x02 ◁ (N.β T h (x12' ⊗ x13)).inv ▷ P ⊗≫
      (x02 ⊗ T ⊗ x12') ◁ ev13 ▷ (x01' ⊗ q03) ⊗≫ 𝟙 _
  have hL : (x02 ⊗ (x12' ⊗ x13)) ◁ BookPicture.saddleTurned turned (N.β T h D).inv
        (coevThreeRight cQ13 cv12 cv23) eT ≫
      (𝟙 _ ⊗≫ leftCell (closeCell (x23 := x23) eR12 ev13) x02 ▷ S ⊗≫ rise) =
      pre ≫ L₁ ▷ q03 ≫ Y' ◁ p03 := by
    let Rest : D ⊗ (T ⊗ P) ⟶ S :=
      𝟙 _ ⊗≫ (N.β T h D).inv ▷ P ⊗≫ T ◁ turned ⊗≫ eT ▷ S ⊗≫ 𝟙 _
    have hσ := N.β_inv_natural_right T h J
    rw [β_inv_tensor_right N h x23' (x12' ⊗ x13)] at hσ
    calc _ = 𝟙 _ ⊗≫ (x02 ⊗ (x12' ⊗ x13)) ◁ coevThreeRight cQ13 cv12 cv23 ▷ (T ⊗ P) ⊗≫
          (((x02 ⊗ (x12' ⊗ x13)) ⊗ triangle x13' x12 x23) ◁ Rest ≫
            ((α_ x02 (x12' ⊗ x13) _).hom ≫ x02 ◁ closeCell eR12 ev13) ▷ S) ⊗≫
          rise := by
          simp only [BookPicture.saddleTurned, leftCell, Rest]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (𝟙 _ ⊗≫ (x12' ⊗ x13) ◁ cQ13 ⊗≫
            x12' ◁ ((x13 ⊗ x13') ◁ (cv12 ▷ q13 ⊗≫ x12 ◁ cv23 ▷ (x12' ⊗ q13) ⊗≫
                𝟙 ((x12 ⊗ x23) ⊗ D)) ≫ ev13 ▷ ((x12 ⊗ x23) ⊗ D)) ⊗≫
            eR12 ▷ (x23 ⊗ D) ⊗≫ 𝟙 (x23 ⊗ D) : x12' ⊗ x13 ⟶ x23 ⊗ D) ▷ (T ⊗ P) ⊗≫
          (x02 ⊗ x23) ◁ Rest ⊗≫ rise := by
          rw [whisker_exchange]
          simp only [closeCell, fallCell, coevThreeRight]
          monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (𝟙 _ ⊗≫ x12' ◁ ι ⊗≫ x12' ◁ cv12 ▷ q13 ⊗≫
            ((x12' ⊗ x12) ◁ cv23 ≫ eR12 ▷ (x23 ⊗ x23')) ▷ (x12' ⊗ q13) ⊗≫
            𝟙 (x23 ⊗ D) : x12' ⊗ x13 ⟶ x23 ⊗ D) ▷ (T ⊗ P) ⊗≫
          (x02 ⊗ x23) ◁ Rest ⊗≫ rise := by
          rw [whisker_exchange]; simp only [ι]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (𝟙 _ ⊗≫ x12' ◁ ι ⊗≫
            (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') ▷ q13 ⊗≫
            cv23 ▷ (x12' ⊗ q13) ⊗≫
            𝟙 (x23 ⊗ D) : x12' ⊗ x13 ⟶ x23 ⊗ D) ▷ (T ⊗ P) ⊗≫
          (x02 ⊗ x23) ◁ Rest ⊗≫ rise := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (𝟙_ C ◁ (x12' ◁ ι) ≫ cv23 ▷ (x12' ⊗ q13)) ▷ (T ⊗ P) ⊗≫
          (x02 ⊗ x23) ◁ Rest ⊗≫ rise := by rw [z12]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ cv23 ▷ ((x12' ⊗ x13) ⊗ (T ⊗ P)) ⊗≫
          (x02 ⊗ x23) ◁ (J ▷ T ≫ (N.β T h D).inv) ▷ P ⊗≫
          (x02 ⊗ x23 ⊗ T) ◁ turned ⊗≫ (x02 ⊗ x23) ◁ eT ▷ S ⊗≫
          rise := by
          rw [whisker_exchange]; simp only [J, Rest]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (cv23 ▷ ((x12' ⊗ x13) ⊗ T) ≫
            (x23 ⊗ x23') ◁ (N.β T h (x12' ⊗ x13)).inv) ▷ P ⊗≫
          (x02 ⊗ x23) ◁ ((N.β T h x23').inv ▷ (x12' ⊗ x13) ▷ P) ⊗≫
          (x02 ⊗ x23 ⊗ T) ◁ (x23' ⊗ x12') ◁
            (𝟙 (x13 ⊗ x13') ⊗≫ x13 ◁ cQ13 ▷ x13' ⊗≫ ev13 ▷ (q13 ⊗ x13') ⊗≫ eP13) ▷
              (x01' ⊗ q03) ⊗≫
          (x02 ⊗ x23 ⊗ T) ◁ x23' ◁ Γ ▷ q03 ⊗≫
          (x02 ⊗ x23 ⊗ T) ◁ (N.β Q h' x23').inv ▷ (x02' ⊗ q03) ⊗≫ (x02 ⊗ x23) ◁ eT ▷ S ⊗≫
          rise := by
          rw [hσ]; simp only [J, turned, ι]; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (N.β T h (x12' ⊗ x13)).inv ▷ P ⊗≫
          x02 ◁ ((𝟙 _ ⊗≫ cv23 ▷ T ⊗≫ x23 ◁ (N.β T h x23').inv ⊗≫ 𝟙 _ :
              T ⟶ (x23 ⊗ T) ⊗ x23') ▷ (x12' ⊗ x13 ⊗ x13' ⊗ x01' ⊗ q03) ≫
            ((x23 ⊗ T) ⊗ x23') ◁ (x12' ◁ (𝟙 _ ⊗≫ ev13 ▷ (x01' ⊗ q03) ⊗≫ 𝟙 (x01' ⊗ q03) :
              x13 ⊗ x13' ⊗ x01' ⊗ q03 ⟶ x01' ⊗ q03))) ⊗≫
          (x02 ⊗ x23 ⊗ T) ◁ x23' ◁ Γ ▷ q03 ⊗≫
          (x02 ⊗ x23 ⊗ T) ◁ (N.β Q h' x23').inv ▷ (x02' ⊗ q03) ⊗≫ (x02 ⊗ x23) ◁ eT ▷ S ⊗≫
          rise := by
          rw [zP13, ← whisker_exchange cv23]; monoidal
      _ = _ := by
          rw [← whisker_exchange]; simp only [L₁, pre, rise, S]; monoidal
  have hR : pairCell (shutCell N ev02 ev12 h) (riseCell ev01 ev13 p03) =
      pre ≫ (x02 ◁ E ≫ ev02) ▷ q03 ≫ (λ_ q03).hom ≫ p03 := by
    let Z : (x02 ⊗ T) ⊗ x12' ⟶ x01 :=
      𝟙 _ ⊗≫ ev02 ▷ (x01 ⊗ x12 ⊗ x12') ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01
    calc _ = 𝟙 _ ⊗≫ x02 ◁ (N.β T h (x12' ⊗ x13)).inv ▷ P ⊗≫
          (Z ▷ (x13 ⊗ x13' ⊗ x01' ⊗ q03) ≫
            x01 ◁ (𝟙 _ ⊗≫ ev13 ▷ (x01' ⊗ q03) ⊗≫ 𝟙 (x01' ⊗ q03) :
              x13 ⊗ x13' ⊗ x01' ⊗ q03 ⟶ x01' ⊗ q03)) ⊗≫
          ev01 ▷ q03 ⊗≫ p03 := by
          simp only [pairCell, shutCell, rightCell, fallCell, riseCell, Z]; monoidal
      _ = pre ⊗≫ ((x02 ⊗ x02') ◁ (𝟙 _ ⊗≫ x01 ◁ ev12 ▷ x01' ⊗≫ ev01 :
            (x01 ⊗ x12) ⊗ (x12' ⊗ x01') ⟶ 𝟙_ C) ≫ ev02 ▷ 𝟙_ C) ▷ q03 ⊗≫ p03 := by
          rw [← whisker_exchange, whisker_exchange ev02]; simp only [Z, pre]; monoidal
      _ = _ := by simp only [E]; monoidal
  rw [turnRight_turnRight_tetraNeg N h1 eR01 cv01 ev02 cv02 cQ02 eR12 cv12 eR23 cv23 eP03 cQ03
    eR13 cv13 eP13 z01 z12 z23 z03 z13 h h']
  rw [hcells, hL, hR, hcore]
  calc _ = pre ≫ (x02 ◁ E ≫ ev02) ▷ q03 ≫ (ω ▷ q03 ≫ Y' ◁ p03) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **The saddle of a negative coupon turned half round**: it carries the sweep of `123` and `023`
backwards to that of `012` and `013` backwards, times the loop of `23`. -/
theorem saddleTurned_tetraNeg (h1 : N.mem (𝟙_ C)) {q03 : C} (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C)
    (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C) (cv01 : 𝟙_ C ⟶ x01 ⊗ x01')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (p03 : q03 ⟶ x03) (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (eP13 : q13 ⊗ x13' ⟶ 𝟙_ C)
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (zQ02 : (𝟙 (x02' ⊗ x02) ⊗≫ (x02' ⊗ x02) ◁ cQ02 ⊗≫ x02' ◁ ev02 ▷ q02 ⊗≫ eQ02) = eR02)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (zP13 : (𝟙 (x13 ⊗ x13') ⊗≫ x13 ◁ cQ13 ▷ x13' ⊗≫ ev13 ▷ (q13 ⊗ x13') ⊗≫ eP13) = ev13)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02))
    {d : k} (hd : cv23 ≫ ev23 = d • 𝟙 (𝟙_ C)) :
    (x02 ⊗ (x12' ⊗ x13)) ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
          (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13))
          (coevThreeRight cQ03 cv02 cv23) (evThree eP13 eR12 eR23))
        (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).inv
        (coevThreeRight cQ13 cv12 cv23) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (leftCell (closeCell eR12 ev13) x02) (riseCell ev02 ev23 p03) =
    d • pairCell (shutCell N ev02 ev12 h) (riseCell ev01 ev13 p03) := by
  have H := saddleTurned_tetraNeg_cut N h1 ev01 eR01 cv01 ev02 eR02 cv02 cQ02 eQ02 ev12 eR12 cv12
    ev23 eR23 cv23 p03 eP03 cQ03 ev13 eR13 cv13 cQ13 eP13 z01 z02 zQ02 z12 z23 z03 z13 zP13 h h'
    (λ_ x23).inv ((ρ_ x02).hom ≫ (λ_ x02).inv) (ω := d • 𝟙 (𝟙_ C))
    (by
      rw [show cv23 ≫ (λ_ x23).inv ▷ x23' ≫ (α_ (𝟙_ C) x23 x23').hom ≫ 𝟙_ C ◁ ev23 ≫
          (ρ_ (𝟙_ C)).hom = d • 𝟙 (𝟙_ C) by rw [← hd]; monoidal]
      simp)
  rw [← cancel_mono (λ_ x03).inv]
  calc _ = _ := by simp only [pairCell, leftCell]; monoidal
    _ = _ := H
    _ = _ := by
      simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
      congr 1
      monoidal

end DefectTQFT.BookCells

end
