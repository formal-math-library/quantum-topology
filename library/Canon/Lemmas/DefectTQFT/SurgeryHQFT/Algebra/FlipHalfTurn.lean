/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipTurnMiddle

/-!
# Flips turned half round

A coupon with all four legs turned round carries the sweep of the two new triangles, both rising,
to that of the two old ones, times the loop of the middle edge that it creates.  When that edge
is cut between the two cells, the loop is that of the cut.

The pairings are arbitrary, with only the zigzags that are used.

## Main results

* `DefectTQFT.BookCells.halfTurned_tetraNeg_cut`, `halfTurned_tetra_cut`: the flips of the two
  coupons turned half round, with the edge that they create cut.
* `DefectTQFT.BookCells.halfTurned_tetraNeg`, `halfTurned_tetra`: without a cut, times the loop.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {x01 x01' x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' q02 q03 q13 Q Q' : C}

/-- **A negative coupon turned half round, with the new edge cut**: it carries the sweep of `012`
and `023` backwards, with `02` cut, to that of `123` and `013`, with the loop of the cut. -/
theorem halfTurned_tetraNeg_cut (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (p02 : q02 ⟶ x02)
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03) (p03 : q03 ⟶ x03)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (eP13 : q13 ⊗ x13' ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (z13' : p13 ▷ x13' ≫ ev13 = eP13)
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (h1 : N.mem (𝟙_ C)) (κ : x02 ⟶ Q ⊗ x02) {ω : 𝟙_ C ⟶ Q}
    (hω : cv02 ≫ κ ▷ x02' ≫ (α_ Q x02 x02').hom ≫ Q ◁ ev02 ≫ (ρ_ Q).hom = ω)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    ((x01 ⊗ x12) ⊗ x23) ◁ BookPicture.turnRight
        (BookPicture.turnRight (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
          (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13))
        (coevThreeRight cQ03 cv02 cv23) (evThree eP13 eR12 eR23) ≫
      pairCell (rightCell N (riseCell ev01 ev12 p02) h' x23 ≫ κ ▷ x23 ≫ (α_ Q x02 x23).hom)
        (leftCell (riseCell ev02 ev23 p03) Q) =
    (α_ x01 x12 x23).hom ▷ _ ≫
      pairCell (leftCell (riseCell ev12 ev23 p13) x01) (riseCell ev01 ev13 p03) ≫
        (λ_ x03).inv ≫ ω ▷ x03 := by
  set B : C := triangle x02' x01 x12
  set B' : C := (x12' ⊗ x01') ⊗ q02
  let cB : 𝟙_ C ⟶ B ⊗ B' := coevThreeRight cQ02 cv01 cv12
  let r : x02 ⟶ q02 := 𝟙 _ ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02
  have hr : r ≫ p02 = 𝟙 x02 := by rw [← z02]; simp only [r]; monoidal
  let H : x02 ⊗ x23 ⟶ x01 ⊗ (x12 ⊗ (x23 ⊗ B')) :=
    𝟙 _ ⊗≫ x02 ◁ (x23 ◁ cB ⊗≫ (N.β B h x23).inv ▷ B' ⊗≫ 𝟙 (B ⊗ x23 ⊗ B')) ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  -- the first edge of the coupon is turned straight
  let S : x01' ⊗ (x02 ⊗ x23) ⟶ x12 ⊗ (x23 ⊗ B') :=
    x01' ◁ H ⊗≫ eR01 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  have hS : S = 𝟙 _ ⊗≫ x01' ◁ r ▷ x23 ⊗≫ cv12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫
      x12 ◁ (N.β B' h' x23).hom := by
    calc S
        = 𝟙 _ ⊗≫ (x01' ⊗ x02) ◁ ((ρ_ x23).inv ≫ x23 ◁ cB ≫ (α_ x23 B B').inv ≫
              (N.β B h x23).inv ▷ B' ≫ (α_ B x23 B').hom ≫
              B ◁ ((N.β B' h' x23).inv ≫ (N.β B' h' x23).hom)) ⊗≫
            x01' ◁ ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ B') ⊗≫ eR01 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; simp only [S, H]; monoidal
      _ = 𝟙 _ ⊗≫ (x01' ⊗ x02) ◁ ((ρ_ x23).inv ≫ x23 ◁ cB ≫ (α_ x23 B B').inv ≫
              (N.β B h x23).inv ▷ B' ≫ (α_ B x23 B').hom ≫ B ◁ (N.β B' h' x23).inv ≫
              (α_ B B' x23).inv) ⊗≫
            (((x01' ⊗ x02) ⊗ x02') ⊗ x01 ⊗ x12) ◁ (N.β B' h' x23).hom ⊗≫
            ((𝟙 _ ⊗≫ x01' ◁ ev02 ▷ x01 ⊗≫ eR01 : ((x01' ⊗ x02) ⊗ x02') ⊗ x01 ⟶ 𝟙_ C) ▷
              x12) ▷ (x23 ⊗ B') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (x01' ⊗ x02) ◁ cB ▷ x23 ⊗≫
            (((((x01' ⊗ x02) ⊗ x02') ⊗ x01) ⊗ x12) ◁ (N.β B' h' x23).hom ≫
            ((𝟙 _ ⊗≫ x01' ◁ ev02 ▷ x01 ⊗≫ eR01 : ((x01' ⊗ x02) ⊗ x02') ⊗ x01 ⟶ 𝟙_ C) ▷
              x12) ▷ (x23 ⊗ B')) ⊗≫ 𝟙 _ := by
          rw [pass_coev N h1]; monoidal
      _ = 𝟙 _ ⊗≫ ((x01' ⊗ x02) ◁ cQ02 ⊗≫ x01' ◁ ((x02 ⊗ x02') ◁
              (cv01 ⊗≫ x01 ◁ cv12 ▷ x01') ≫
              ev02 ▷ (x01 ⊗ ((x12 ⊗ x12') ⊗ x01'))) ▷ q02 ⊗≫
            eR01 ▷ (x12 ⊗ x12' ⊗ x01' ⊗ q02)) ▷ x23 ⊗≫
            x12 ◁ (N.β B' h' x23).hom := by
          rw [whisker_exchange]; simp only [cB, coevThreeRight, B, B']; monoidal
      _ = 𝟙 _ ⊗≫ (x01' ◁ r ⊗≫ x01' ◁ cv01 ▷ q02 ⊗≫
            ((x01' ⊗ x01) ◁ cv12 ≫ eR01 ▷ (x12 ⊗ x12')) ▷ (x01' ⊗ q02)) ▷ x23 ⊗≫
            x12 ◁ (N.β B' h' x23).hom := by
          rw [whisker_exchange]; simp only [r]; monoidal
      _ = 𝟙 _ ⊗≫ (x01' ◁ r ⊗≫
            (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') ▷ q02 ⊗≫
            cv12 ▷ (x01' ⊗ q02)) ▷ x23 ⊗≫ x12 ◁ (N.β B' h' x23).hom := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [z01]; simp only [B']; monoidal
  let c : 𝟙_ C ⟶ (x02 ⊗ x23) ⊗ (x23' ⊗ x02') :=
    cv02 ⊗≫ x02 ◁ cv23 ▷ x02' ⊗≫ 𝟙 _
  let eQ : x02 ⊗ x02' ⟶ Q := κ ▷ x02' ≫ (α_ Q x02 x02').hom ≫ Q ◁ ev02 ≫ (ρ_ Q).hom
  have hQ : cv02 ≫ eQ = ω := hω
  have hend : (κ ▷ x23 ≫ (α_ Q x02 x23).hom) ▷ ((x23' ⊗ x02') ⊗ q03) ≫
      leftCell (riseCell ev02 ev23 p03) Q =
      𝟙 _ ⊗≫ x02 ◁ ev23 ▷ (x02' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Q ◁ p03 := by
    calc _ = 𝟙 _ ⊗≫ (κ ▷ (x23 ⊗ x23') ≫ (Q ⊗ x02) ◁ ev23) ▷ (x02' ⊗ q03) ⊗≫
          Q ◁ ev02 ▷ q03 ⊗≫ Q ◁ p03 := by simp only [leftCell, riseCell]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [eQ]; monoidal
  let rest : ((x01 ⊗ x12) ⊗ x23) ⊗ (B' ⊗ (x23' ⊗ x02')) ⟶ Q :=
    𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ▷ (x23' ⊗ x02') ⊗≫
      x01 ◁ ev12 ▷ (x01' ⊗ q02 ⊗ x23 ⊗ x23' ⊗ x02') ⊗≫
      ev01 ▷ (q02 ⊗ x23 ⊗ x23' ⊗ x02') ⊗≫ p02 ▷ (x23 ⊗ x23' ⊗ x02') ⊗≫
      x02 ◁ ev23 ▷ x02' ⊗≫ eQ
  let core : (((x01 ⊗ x12) ⊗ x23) ⊗ (x23' ⊗ x12')) ⊗ x01' ⟶ Q :=
    𝟙 _ ⊗≫ ((((x01 ⊗ x12) ⊗ x23) ⊗ (x23' ⊗ x12')) ⊗ x01') ◁ c ⊗≫
      (((x01 ⊗ x12) ⊗ x23) ⊗ (x23' ⊗ x12')) ◁ S ▷ (x23' ⊗ x02') ⊗≫
      (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁ eR12 ▷ (x23 ⊗ B' ⊗ x23' ⊗ x02') ⊗≫
      ((x01 ⊗ x12) ⊗ x23) ◁ eR23 ▷ (B' ⊗ x23' ⊗ x02') ⊗≫ rest
  let E : (((x01 ⊗ x12) ⊗ x23) ⊗ (x23' ⊗ x12')) ⊗ x01' ⟶ 𝟙_ C :=
    𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ ev23 ▷ (x12' ⊗ x01') ⊗≫ x01 ◁ ev12 ▷ x01' ⊗≫ ev01
  let D : C := (((x01 ⊗ x12) ⊗ x23) ⊗ (x23' ⊗ x12')) ⊗ x01'
  have hcore : core = E ≫ ω := by
    let T : D ⊗ x02 ⟶ ((((x01 ⊗ x12) ⊗ x23) ⊗ B') ⊗ x23') :=
      𝟙 _ ⊗≫ D ◁ r ⊗≫ ((x01 ⊗ x12) ⊗ x23) ◁ (N.β B' h' x23').inv ⊗≫ 𝟙 _
    calc core
        = 𝟙 _ ⊗≫ D ◁ c ⊗≫ D ◁ r ▷ (x23 ⊗ x23' ⊗ x02') ⊗≫
            (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁ (x12' ◁ cv12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫
              ((x12' ⊗ x12) ◁ (N.β B' h' x23).hom ≫ eR12 ▷ (x23 ⊗ B')) ⊗≫
              𝟙 (x23 ⊗ B')) ▷ (x23' ⊗ x02') ⊗≫
            ((x01 ⊗ x12) ⊗ x23) ◁ eR23 ▷ (B' ⊗ x23' ⊗ x02') ⊗≫ rest := by
          simp only [core, hS, D, B']; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ c ⊗≫ D ◁ r ▷ (x23 ⊗ x23' ⊗ x02') ⊗≫
            (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁
              (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') ▷
                (x01' ⊗ q02 ⊗ x23 ⊗ x23' ⊗ x02') ⊗≫
            ((x01 ⊗ x12) ⊗ x23) ◁ (x23' ◁ (N.β B' h' x23).hom ≫ (α_ x23' x23 B').inv ≫
              eR23 ▷ B' ≫ (λ_ B').hom) ▷ (x23' ⊗ x02') ⊗≫ rest := by
          rw [whisker_exchange]; simp only [B']; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ cv02 ⊗≫
            ((D ⊗ x02) ◁ cv23 ≫ T ▷ (x23 ⊗ x23')) ▷ x02' ⊗≫
            (((x01 ⊗ x12) ⊗ x23) ⊗ B') ◁ eR23 ▷ (x23' ⊗ x02') ⊗≫ rest := by
          rw [z12, N.β_ev eR23 B' h']; simp only [c, T, D, B']; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ cv02 ⊗≫ T ▷ x02' ⊗≫
            (((x01 ⊗ x12) ⊗ x23) ⊗ B') ◁
              (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') ▷ x02' ⊗≫ rest := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ cv02 ⊗≫ T ▷ x02' ⊗≫
            (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ▷ (x23' ⊗ x02') ⊗≫
            ((𝟙 _ ⊗≫ x01 ◁ ev12 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ p02 :
              (x01 ⊗ x12) ⊗ B' ⟶ x02) ▷ (x23 ⊗ x23') ≫ x02 ◁ ev23) ▷ x02' ⊗≫ eQ := by
          rw [z23]; simp only [rest, B']; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ cv02 ⊗≫ (D ◁ r ⊗≫
            (x01 ⊗ x12) ◁ (x23 ◁ (N.β B' h' x23').inv ≫ (α_ x23 B' x23').inv ≫
              (N.β B' h' x23).inv ▷ x23' ≫ (α_ B' x23 x23').hom ≫ B' ◁ ev23 ≫
              (ρ_ B').hom) ⊗≫
            (𝟙 _ ⊗≫ x01 ◁ ev12 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ p02 :
              (x01 ⊗ x12) ⊗ B' ⟶ x02)) ▷ x02' ⊗≫ eQ := by
          rw [← whisker_exchange]; simp only [T, D, B']; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ cv02 ⊗≫ (D ◁ r ≫ E ▷ q02) ▷ x02' ⊗≫ p02 ▷ x02' ⊗≫ eQ := by
          rw [pass_pair N ev23 B' h']; simp only [E, D, B']; monoidal
      _ = 𝟙 _ ⊗≫ (D ◁ cv02 ≫ E ▷ (x02 ⊗ x02')) ⊗≫ (r ≫ p02) ▷ x02' ⊗≫ eQ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ E ⊗≫ (cv02 ≫ eQ) := by
          rw [whisker_exchange, hr]; monoidal
      _ = _ := by rw [hQ]; monoidal
  let R : q03 ⟶ ((x01 ⊗ x13) ⊗ (x13' ⊗ (x12 ⊗ (x23 ⊗ B')))) ⊗ ((x23' ⊗ x02') ⊗ q03) :=
    𝟙 _ ⊗≫ c ▷ q03 ⊗≫ (H ⊗≫ x01 ◁ cv13 ▷ (x12 ⊗ x23 ⊗ B') :
      x02 ⊗ x23 ⟶ x01 ⊗ ((x13 ⊗ x13') ⊗ (x12 ⊗ (x23 ⊗ B')))) ▷ (x23' ⊗ x02' ⊗ q03) ⊗≫ 𝟙 _
  let M : x01' ⊗ q03 ⟶ (x12 ⊗ (x23 ⊗ B')) ⊗ ((x23' ⊗ x02') ⊗ q03) :=
    𝟙 _ ⊗≫ x01' ◁ c ▷ q03 ⊗≫ S ▷ (x23' ⊗ x02' ⊗ q03) ⊗≫ 𝟙 _
  let W : C := ((x01 ⊗ x12) ⊗ x23) ⊗ (x23' ⊗ x12')
  have hcells : pairCell (rightCell N (riseCell ev01 ev12 p02) h' x23 ≫ κ ▷ x23 ≫
        (α_ Q x02 x23).hom) (leftCell (riseCell ev02 ev23 p03) Q) =
      𝟙 _ ⊗≫ rightCell N (riseCell ev01 ev12 p02) h' x23 ▷ ((x23' ⊗ x02') ⊗ q03) ⊗≫
        x02 ◁ ev23 ▷ (x02' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Q ◁ p03 := by
    calc _ = 𝟙 _ ⊗≫ rightCell N (riseCell ev01 ev12 p02) h' x23 ▷ ((x23' ⊗ x02') ⊗ q03) ⊗≫
          ((κ ▷ x23 ≫ (α_ Q x02 x23).hom) ▷ ((x23' ⊗ x02') ⊗ q03) ≫
            leftCell (riseCell ev02 ev23 p03) Q) ⊗≫ 𝟙 _ := by simp only [pairCell]; monoidal
      _ = _ := by rw [hend]; monoidal
  calc _ = 𝟙 _ ⊗≫ (W ⊗ (q13 ⊗ x13' ⊗ x01' ⊗ q03)) ◁ cQ03 ⊗≫
        (W ⊗ (q13 ⊗ x13' ⊗ x01')) ◁ ((q03 ⊗ x03') ◁ R ≫
          eP03 ▷ (((x01 ⊗ x13) ⊗ (x13' ⊗ (x12 ⊗ (x23 ⊗ B')))) ⊗ ((x23' ⊗ x02') ⊗ q03))) ⊗≫
        (W ⊗ (q13 ⊗ x13')) ◁ eR01 ▷ (x13 ⊗ x13' ⊗ x12 ⊗ x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        (W ⊗ q13) ◁ eR13 ▷ (x13' ⊗ x12 ⊗ x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        W ◁ eP13 ▷ (x12 ⊗ x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁ eR12 ▷ (x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        ((x01 ⊗ x12) ⊗ x23) ◁ eR23 ▷ (B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q ◁ p03 := by
        rw [hcells]
        simp only [BookPicture.turnRight, coevThreeRight, evThree, tetraNeg,
          NeutralBraiding.uninsert, NeutralBraiding.split, rightCell, riseCell, R, H,
          cB, c, rest, W, B, B']
        monoidal
    _ = 𝟙 _ ⊗≫ (W ⊗ (q13 ⊗ x13' ⊗ x01')) ◁
          (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) ⊗≫
        (W ⊗ (q13 ⊗ x13' ⊗ x01')) ◁ c ▷ q03 ⊗≫
        (W ⊗ (q13 ⊗ x13' ⊗ x01')) ◁ H ▷ (x23' ⊗ x02' ⊗ q03) ⊗≫
        (W ⊗ (q13 ⊗ x13')) ◁ ((x01' ⊗ x01) ◁ (cv13 ▷ (x12 ⊗ x23 ⊗ B')) ≫
          eR01 ▷ ((x13 ⊗ x13') ⊗ (x12 ⊗ x23 ⊗ B'))) ▷ (x23' ⊗ x02' ⊗ q03) ⊗≫
        (W ⊗ q13) ◁ eR13 ▷ (x13' ⊗ x12 ⊗ x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        W ◁ eP13 ▷ (x12 ⊗ x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁ eR12 ▷ (x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        ((x01 ⊗ x12) ⊗ x23) ◁ eR23 ▷ (B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q ◁ p03 := by
        rw [whisker_exchange]; simp only [R]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ ((q13 ⊗ x13') ◁ M ⊗≫
          q13 ◁ (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') ▷
            ((x12 ⊗ x23 ⊗ B') ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
          eP13 ▷ ((x12 ⊗ x23 ⊗ B') ⊗ x23' ⊗ x02' ⊗ q03)) ⊗≫
        (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁ eR12 ▷ (x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        ((x01 ⊗ x12) ⊗ x23) ◁ eR23 ▷ (B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q ◁ p03 := by
        rw [z03, whisker_exchange]; simp only [M, S]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ ((q13 ⊗ x13') ◁ M ≫
          eP13 ▷ ((x12 ⊗ (x23 ⊗ B')) ⊗ ((x23' ⊗ x02') ⊗ q03))) ⊗≫
        (((x01 ⊗ x12) ⊗ x23) ⊗ x23') ◁ eR12 ▷ (x23 ⊗ B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        ((x01 ⊗ x12) ⊗ x23) ◁ eR23 ▷ (B' ⊗ x23' ⊗ x02' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q ◁ p03 := by
        rw [z13]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (p13 ▷ x13' ≫ ev13) ▷ (x01' ⊗ q03) ⊗≫ core ▷ q03 ⊗≫ Q ◁ p03 := by
        rw [whisker_exchange, z13']; simp only [M, core, W]; monoidal
    _ = (𝟙 _ ⊗≫ x01 ◁ (((x12 ⊗ x23) ⊗ (x23' ⊗ x12')) ◁ (p13 ▷ x13' ≫ ev13) ≫
          (𝟙 _ ⊗≫ x12 ◁ ev23 ▷ x12' ⊗≫ ev12 :
            (x12 ⊗ x23) ⊗ (x23' ⊗ x12') ⟶ 𝟙_ C) ▷ 𝟙_ C) ▷ (x01' ⊗ q03) ⊗≫
          ev01 ▷ q03) ⊗≫ (ω ▷ q03 ≫ Q ◁ p03) := by
        rw [hcore]; simp only [E, W]; monoidal
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange ω p03]
        simp only [pairCell, leftCell, riseCell]
        monoidal

/-- **A positive coupon turned half round, with the new edge cut**: it carries the sweep of `123`
and `013` backwards, with `13` cut and the cut moved past `01`, to that of `012` and `023`, with
the loop of the cut moved past `01`. -/
theorem halfTurned_tetra_cut (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (eP02 : q02 ⊗ x02' ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03) (p03 : q03 ⟶ x03)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13)
    (p13 : q13 ⟶ x13)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z02' : p02 ▷ x02' ≫ ev02 = eP02)
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (h1 : N.mem (𝟙_ C)) (κ : x13 ⟶ Q ⊗ x13) (mv : x01 ⊗ Q ⟶ Q' ⊗ x01) {ω : 𝟙_ C ⟶ Q'}
    (hω : (ρ_ x01).inv ≫ x01 ◁ (cv13 ≫ κ ▷ x13' ≫ (α_ Q x13 x13').hom ≫ Q ◁ ev13 ≫
      (ρ_ Q).hom) ≫ mv = (λ_ x01).inv ≫ ω ▷ x01)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ (x12 ⊗ x23)) ◁ BookPicture.turnRight
        (BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
          (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23))
        (coevThreeRight cQ03 cv01 cv13) (evThree eP02 eR01 eR12) ≫
      pairCell (leftCell (riseCell ev12 ev23 p13) x01 ≫ x01 ◁ κ ≫ (α_ x01 Q x13).inv ≫
          mv ▷ x13 ≫ (α_ Q' x01 x13).hom)
        (leftCell (riseCell ev01 ev13 p03) Q') =
    (α_ x01 x12 x23).inv ▷ _ ≫
      pairCell (rightCell N (riseCell ev01 ev12 p02) h' x23) (riseCell ev02 ev23 p03) ≫
        (λ_ x03).inv ≫ ω ▷ x03 := by
  set B : C := triangle x02' x01 x12
  set B' : C := (x12' ⊗ x01') ⊗ q02
  let r : x13 ⟶ q13 := 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13
  have hr : r ≫ p13 = 𝟙 x13 := by rw [← z13]; simp only [r]; monoidal
  let c123 : 𝟙_ C ⟶ (x13' ⊗ (x12 ⊗ x23)) ⊗ ((x23' ⊗ x12') ⊗ q13) :=
    coevThreeRight cQ13 cv12 cv23
  let L : x01 ⊗ x13 ⟶ x02 ⊗ (x23 ⊗ (B ⊗ ((x23' ⊗ x12') ⊗ q13))) :=
    𝟙 _ ⊗≫ (x01 ⊗ x13) ◁ c123 ⊗≫ x01 ◁ ev13 ▷ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12') ⊗ q13) ⊗≫
      cv02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ (x23' ⊗ x12') ⊗ q13) ⊗≫
      x02 ◁ (N.β B h x23).hom ▷ ((x23' ⊗ x12') ⊗ q13) ⊗≫ 𝟙 _
  let J : x02' ⊗ (x01 ⊗ x13) ⟶ x23 ⊗ (B ⊗ ((x23' ⊗ x12') ⊗ q13)) :=
    x02' ◁ L ⊗≫ eR02 ▷ (x23 ⊗ (B ⊗ ((x23' ⊗ x12') ⊗ q13))) ⊗≫ 𝟙 _
  have hJ : J = 𝟙 _ ⊗≫ (x02' ⊗ x01) ◁ r ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ q13 ⊗≫
      (x02' ⊗ (x01 ⊗ x12)) ◁ cv23 ▷ (x12' ⊗ q13) ⊗≫
      (N.β B h x23).hom ▷ ((x23' ⊗ x12') ⊗ q13) ⊗≫ 𝟙 _ := by
    calc J
        = 𝟙 _ ⊗≫ (x02' ⊗ x01) ◁ (x13 ◁ cQ13 ⊗≫ ((x13 ⊗ x13') ◁
              (cv12 ⊗≫ x12 ◁ cv23 ▷ x12') ≫
              ev13 ▷ (x12 ⊗ ((x23 ⊗ x23') ⊗ x12'))) ▷ q13) ⊗≫
            x02' ◁ cv02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ (x23' ⊗ x12') ⊗ q13) ⊗≫
            ((x02' ⊗ x02) ◁ ((N.β B h x23).hom ▷ ((x23' ⊗ x12') ⊗ q13)) ≫
              eR02 ▷ ((x23 ⊗ B) ⊗ ((x23' ⊗ x12') ⊗ q13))) ⊗≫ 𝟙 _ := by
          simp only [J, L, c123, coevThreeRight, B]; monoidal
      _ = 𝟙 _ ⊗≫ (x02' ⊗ x01) ◁ r ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ q13 ⊗≫
            (x02' ⊗ (x01 ⊗ x12)) ◁ cv23 ▷ (x12' ⊗ q13) ⊗≫
            (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') ▷
              ((x01 ⊗ x12) ⊗ x23 ⊗ (x23' ⊗ x12') ⊗ q13) ⊗≫
            (N.β B h x23).hom ▷ ((x23' ⊗ x12') ⊗ q13) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; simp only [r, B]; monoidal
      _ = _ := by rw [z02]; simp only [B]; monoidal
  let K : x23' ⊗ (x02' ⊗ (x01 ⊗ x13)) ⟶ B ⊗ ((x23' ⊗ x12') ⊗ q13) :=
    x23' ◁ J ⊗≫ eR23 ▷ (B ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫ 𝟙 _
  have hK : K = 𝟙 _ ⊗≫ (x23' ⊗ x02' ⊗ x01) ◁ (r ⊗≫ cv12 ▷ q13) ⊗≫
      (N.β B h x23').inv ▷ (x12' ⊗ q13) ⊗≫ 𝟙 _ := by
    calc K
        = 𝟙 _ ⊗≫ (x23' ⊗ x02' ⊗ x01) ◁ (r ⊗≫ cv12 ▷ q13) ⊗≫
            (x23' ⊗ B) ◁ cv23 ▷ (x12' ⊗ q13) ⊗≫
            (x23' ◁ (N.β B h x23).hom ≫ (α_ x23' x23 B).inv ≫ eR23 ▷ B ≫ (λ_ B).hom) ▷
              ((x23' ⊗ x12') ⊗ q13) ⊗≫ 𝟙 _ := by
          simp only [K, hJ, B]; monoidal
      _ = 𝟙 _ ⊗≫ (x23' ⊗ x02' ⊗ x01) ◁ (r ⊗≫ cv12 ▷ q13) ⊗≫
            ((x23' ⊗ B) ◁ cv23 ≫ (N.β B h x23').inv ▷ (x23 ⊗ x23')) ▷ (x12' ⊗ q13) ⊗≫
            B ◁ eR23 ▷ ((x23' ⊗ x12') ⊗ q13) ⊗≫ 𝟙 _ := by
          rw [N.β_ev eR23 B h]; simp only [B]; monoidal
      _ = 𝟙 _ ⊗≫ (x23' ⊗ x02' ⊗ x01) ◁ (r ⊗≫ cv12 ▷ q13) ⊗≫
            (N.β B h x23').inv ▷ (x12' ⊗ q13) ⊗≫
            B ◁ (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') ▷ (x12' ⊗ q13) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [B]; monoidal
      _ = _ := by rw [z23]; simp only [B]; monoidal
  let U : C := x01 ⊗ (x12 ⊗ x23)
  let c : 𝟙_ C ⟶ (x01 ⊗ x13) ⊗ (x13' ⊗ x01') :=
    cv01 ⊗≫ x01 ◁ cv13 ▷ x01' ⊗≫ 𝟙 _
  let eB : B' ⊗ B ⟶ 𝟙_ C := evThree eP02 eR01 eR12
  let eQ : x13 ⊗ x13' ⟶ Q := κ ▷ x13' ≫ (α_ Q x13 x13').hom ≫ Q ◁ ev13 ≫ (ρ_ Q).hom
  have hQ : (ρ_ x01).inv ≫ x01 ◁ (cv13 ≫ eQ) ≫ mv = (λ_ x01).inv ≫ ω ▷ x01 := hω
  have hend : (x01 ◁ κ ≫ (α_ x01 Q x13).inv ≫ mv ▷ x13 ≫ (α_ Q' x01 x13).hom) ▷
        ((x13' ⊗ x01') ⊗ q03) ≫ leftCell (riseCell ev01 ev13 p03) Q' =
      𝟙 _ ⊗≫ x01 ◁ eQ ▷ (x01' ⊗ q03) ⊗≫ mv ▷ (x01' ⊗ q03) ⊗≫ Q' ◁ ev01 ▷ q03 ⊗≫
        Q' ◁ p03 := by
    calc _ = 𝟙 _ ⊗≫ x01 ◁ κ ▷ (x13' ⊗ x01' ⊗ q03) ⊗≫
          (mv ▷ (x13 ⊗ x13') ≫ (Q' ⊗ x01) ◁ ev13) ▷ (x01' ⊗ q03) ⊗≫
          Q' ◁ ev01 ▷ q03 ⊗≫ Q' ◁ p03 := by simp only [leftCell, riseCell]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [eQ]; monoidal
  let rest : U ⊗ (((x23' ⊗ x12') ⊗ q13) ⊗ (x13' ⊗ x01')) ⟶ Q' :=
    𝟙 _ ⊗≫ x01 ◁ (x12 ◁ ev23 ▷ (x12' ⊗ q13) ⊗≫ ev12 ▷ q13 ⊗≫ p13) ▷ (x13' ⊗ x01') ⊗≫
      x01 ◁ eQ ▷ x01' ⊗≫ mv ▷ x01' ⊗≫ Q' ◁ ev01 ⊗≫ 𝟙 Q'
  let core : (U ⊗ x23') ⊗ (B' ⊗ x02') ⟶ Q' :=
    𝟙 _ ⊗≫ ((U ⊗ x23') ⊗ (B' ⊗ x02')) ◁ c ⊗≫
      ((U ⊗ x23') ⊗ B' ⊗ x02' ⊗ x01) ◁ (r ⊗≫ cv12 ▷ q13) ▷ (x13' ⊗ x01') ⊗≫
      (U ⊗ x23') ◁ eB ▷ (x12' ⊗ q13 ⊗ x13' ⊗ x01') ⊗≫ rest
  let E0 : (x12 ⊗ x23) ⊗ (x23' ⊗ x12') ⟶ 𝟙_ C := 𝟙 _ ⊗≫ x12 ◁ ev23 ▷ x12' ⊗≫ ev12
  have hcore : core = (𝟙 _ ⊗≫ ((U ⊗ x23') ⊗ (x12' ⊗ x01')) ◁ eP02 ⊗≫
      x01 ◁ E0 ▷ x01' ⊗≫ ev01) ≫ ω := by
    let Z : 𝟙_ C ⟶ x12 ⊗ (x12' ⊗ (q13 ⊗ x13')) :=
      cv13 ⊗≫ (r ⊗≫ cv12 ▷ q13) ▷ x13' ⊗≫ 𝟙 _
    let Y : 𝟙_ C ⟶ x01 ⊗ ((x12 ⊗ (x12' ⊗ (q13 ⊗ x13'))) ⊗ x01') :=
      cv01 ⊗≫ x01 ◁ Z ▷ x01' ⊗≫ 𝟙 _
    let W : C := (U ⊗ x23') ⊗ x12'
    calc core
        = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ ((q02 ⊗ x02') ◁ Y ≫
              eP02 ▷ (x01 ⊗ ((x12 ⊗ (x12' ⊗ (q13 ⊗ x13'))) ⊗ x01'))) ⊗≫
            W ◁ eR01 ▷ ((x12 ⊗ (x12' ⊗ (q13 ⊗ x13'))) ⊗ x01') ⊗≫
            (U ⊗ x23') ◁ eR12 ▷ (x12' ⊗ q13 ⊗ x13' ⊗ x01') ⊗≫ rest := by
          simp only [core, c, eB, evThree, Y, Z, W, B, B']; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ eP02 ⊗≫ (W ⊗ x01') ◁ cv01 ⊗≫
            W ◁ ((x01' ⊗ x01) ◁ Z ≫ eR01 ▷ (x12 ⊗ (x12' ⊗ (q13 ⊗ x13')))) ▷ x01' ⊗≫
            (U ⊗ x23') ◁ eR12 ▷ (x12' ⊗ q13 ⊗ x13' ⊗ x01') ⊗≫ rest := by
          rw [whisker_exchange]; simp only [Y]; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ eP02 ⊗≫
            W ◁ (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') ⊗≫
            W ◁ cv13 ▷ x01' ⊗≫ W ◁ r ▷ (x13' ⊗ x01') ⊗≫
            (U ⊗ x23') ◁ (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') ▷
              (q13 ⊗ x13' ⊗ x01') ⊗≫ rest := by
          rw [whisker_exchange]; simp only [Z, W]; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ eP02 ⊗≫
            x01 ◁ (((x12 ⊗ x23) ⊗ (x23' ⊗ x12')) ◁ (cv13 ≫ r ▷ x13') ≫
              E0 ▷ (q13 ⊗ x13')) ▷ x01' ⊗≫
            x01 ◁ (p13 ▷ x13' ≫ eQ) ▷ x01' ⊗≫ mv ▷ x01' ⊗≫
            Q' ◁ ev01 ⊗≫ 𝟙 Q' := by
          rw [z01, z12]; simp only [rest, E0, W, U]; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ eP02 ⊗≫ x01 ◁ E0 ▷ x01' ⊗≫
            x01 ◁ (cv13 ≫ (r ≫ p13) ▷ x13' ≫ eQ) ▷ x01' ⊗≫ mv ▷ x01' ⊗≫
            Q' ◁ ev01 ⊗≫ 𝟙 Q' := by
          rw [whisker_exchange]; simp only [W, U]; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ eP02 ⊗≫ x01 ◁ E0 ▷ x01' ⊗≫
            ((ρ_ x01).inv ≫ x01 ◁ (cv13 ≫ eQ) ≫ mv) ▷ x01' ⊗≫ Q' ◁ ev01 ⊗≫
            𝟙 Q' := by
          rw [hr, MonoidalCategory.id_whiskerRight, Category.id_comp]
          simp only [W, U]; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ x01') ◁ eP02 ⊗≫ x01 ◁ E0 ▷ x01' ⊗≫
            (ω ▷ (x01 ⊗ x01') ≫ Q' ◁ ev01) ⊗≫ 𝟙 _ := by
          rw [hQ]; simp only [W, U]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [W, U]; monoidal
  let R : q03 ⟶ (x02 ⊗ (x23 ⊗ (B ⊗ ((x23' ⊗ x12') ⊗ q13)))) ⊗ ((x13' ⊗ x01') ⊗ q03) :=
    𝟙 _ ⊗≫ c ▷ q03 ⊗≫ L ▷ (x13' ⊗ x01' ⊗ q03) ⊗≫ 𝟙 _
  let X : x02' ⊗ q03 ⟶ B ⊗ (x12' ⊗ q13 ⊗ x13' ⊗ x01' ⊗ q03) :=
    𝟙 _ ⊗≫ x02' ◁ c ▷ q03 ⊗≫ (x02' ⊗ x01) ◁ (r ⊗≫ cv12 ▷ q13) ▷ (x13' ⊗ x01' ⊗ q03) ⊗≫ 𝟙 _
  have hcells : pairCell (leftCell (riseCell ev12 ev23 p13) x01 ≫ x01 ◁ κ ≫
        (α_ x01 Q x13).inv ≫ mv ▷ x13 ≫ (α_ Q' x01 x13).hom)
        (leftCell (riseCell ev01 ev13 p03) Q') =
      𝟙 _ ⊗≫ leftCell (riseCell ev12 ev23 p13) x01 ▷ ((x13' ⊗ x01') ⊗ q03) ⊗≫
        x01 ◁ eQ ▷ (x01' ⊗ q03) ⊗≫ mv ▷ (x01' ⊗ q03) ⊗≫ Q' ◁ ev01 ▷ q03 ⊗≫ Q' ◁ p03 := by
    calc _ = 𝟙 _ ⊗≫ leftCell (riseCell ev12 ev23 p13) x01 ▷ ((x13' ⊗ x01') ⊗ q03) ⊗≫
          ((x01 ◁ κ ≫ (α_ x01 Q x13).inv ≫ mv ▷ x13 ≫ (α_ Q' x01 x13).hom) ▷
              ((x13' ⊗ x01') ⊗ q03) ≫ leftCell (riseCell ev01 ev13 p03) Q') ⊗≫ 𝟙 _ := by
          simp only [pairCell]; monoidal
      _ = _ := by rw [hend]; monoidal
  calc _ = 𝟙 _ ⊗≫ ((U ⊗ B') ⊗ (x23' ⊗ x02' ⊗ q03)) ◁ cQ03 ⊗≫
        ((U ⊗ B') ⊗ (x23' ⊗ x02')) ◁ ((q03 ⊗ x03') ◁ R ≫
          eP03 ▷ ((x02 ⊗ (x23 ⊗ (B ⊗ ((x23' ⊗ x12') ⊗ q13)))) ⊗ ((x13' ⊗ x01') ⊗ q03))) ⊗≫
        ((U ⊗ B') ⊗ x23') ◁ eR02 ▷
          (x23 ⊗ B ⊗ ((x23' ⊗ x12') ⊗ q13) ⊗ x13' ⊗ x01' ⊗ q03) ⊗≫
        (U ⊗ B') ◁ eR23 ▷ (B ⊗ ((x23' ⊗ x12') ⊗ q13) ⊗ x13' ⊗ x01' ⊗ q03) ⊗≫
        U ◁ eB ▷ (((x23' ⊗ x12') ⊗ q13) ⊗ x13' ⊗ x01' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q' ◁ p03 := by
        rw [hcells]
        simp only [BookPicture.turnRight, evThree, tetra, merge, NeutralBraiding.insert,
          leftCell, riseCell, R, L, c, c123, coevThreeRight, eB, rest, U, B, B']
        monoidal
    _ = 𝟙 _ ⊗≫ ((U ⊗ B') ⊗ (x23' ⊗ x02')) ◁
          (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) ⊗≫
        ((U ⊗ B') ⊗ (x23' ⊗ x02')) ◁ c ▷ q03 ⊗≫
        (U ⊗ B') ◁ K ▷ (x13' ⊗ x01' ⊗ q03) ⊗≫
        U ◁ eB ▷ (((x23' ⊗ x12') ⊗ q13) ⊗ x13' ⊗ x01' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q' ◁ p03 := by
        rw [whisker_exchange]; simp only [R, K, J]; monoidal
    _ = 𝟙 _ ⊗≫ ((U ⊗ B') ⊗ (x23' ⊗ x02')) ◁ c ▷ q03 ⊗≫
        ((U ⊗ B') ⊗ (x23' ⊗ x02' ⊗ x01)) ◁ (r ⊗≫ cv12 ▷ q13) ▷ (x13' ⊗ x01' ⊗ q03) ⊗≫
        U ◁ ((α_ B' x23' B).hom ≫ B' ◁ (N.β B h x23').inv ≫ (α_ B' B x23').inv ≫
          eB ▷ x23' ≫ (λ_ x23').hom) ▷ (x12' ⊗ q13 ⊗ x13' ⊗ x01' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q' ◁ p03 := by
        rw [z03, hK]; simp only [B, B']; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((B' ⊗ x23') ◁ X ≫
          (N.β B' h' x23').hom ▷ (B ⊗ (x12' ⊗ q13 ⊗ x13' ⊗ x01' ⊗ q03))) ⊗≫
        (U ⊗ x23') ◁ eB ▷ (x12' ⊗ q13 ⊗ x13' ⊗ x01' ⊗ q03) ⊗≫
        rest ▷ q03 ⊗≫ Q' ◁ p03 := by
        rw [← N.β_turn h1 h' h eB x23']; simp only [X, B, B']; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (N.β B' h' x23').hom ▷ (x02' ⊗ q03) ⊗≫ core ▷ q03 ⊗≫ Q' ◁ p03 := by
        rw [whisker_exchange]; simp only [X, core, B, B']; monoidal
    _ = (𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ x23 ◁ (N.β B' h' x23').hom ▷ (x02' ⊗ q03) ⊗≫
        (x01 ⊗ x12) ◁ ((x23 ⊗ x23') ◁
            (𝟙 _ ⊗≫ (x12' ⊗ x01') ◁ eP02 ⊗≫ 𝟙 _ : B' ⊗ x02' ⟶ x12' ⊗ x01') ≫
          ev23 ▷ (x12' ⊗ x01')) ▷ q03 ⊗≫
        x01 ◁ ev12 ▷ (x01' ⊗ q03) ⊗≫ ev01 ▷ q03) ⊗≫ (ω ▷ q03 ≫ Q' ◁ p03) := by
        rw [hcore]; simp only [E0, U, B']; monoidal
    _ = 𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (x23 ◁ (N.β B' h' x23').hom ≫ (α_ x23 x23' B').inv ≫
          ev23 ▷ B' ≫ (λ_ B').hom) ▷ (x02' ⊗ q03) ⊗≫
        (((x01 ⊗ x12) ⊗ (x12' ⊗ x01')) ◁ (p02 ▷ x02' ≫ ev02) ≫
          (𝟙 _ ⊗≫ x01 ◁ ev12 ▷ x01' ⊗≫ ev01 :
            (x01 ⊗ x12) ⊗ (x12' ⊗ x01') ⟶ 𝟙_ C) ▷ 𝟙_ C) ▷ q03 ⊗≫ p03 ⊗≫ ω ▷ x03 := by
        rw [z02', whisker_exchange, ← whisker_exchange ω p03]; simp only [B']; monoidal
    _ = 𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ▷ (x23' ⊗ x02' ⊗ q03) ⊗≫
        (((x01 ⊗ x12) ⊗ B') ◁ ev23 ≫ (𝟙 _ ⊗≫ x01 ◁ ev12 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ p02 :
            (x01 ⊗ x12) ⊗ B' ⟶ x02) ▷ 𝟙_ C) ▷ (x02' ⊗ q03) ⊗≫
        ev02 ▷ q03 ⊗≫ p03 ⊗≫ ω ▷ x03 := by
        rw [N.β_ev ev23 B' h', whisker_exchange]; simp only [B']; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, rightCell, riseCell]
        simp only [B']
        monoidal

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A negative coupon turned half round**, from the triangles `123` and `013` backwards: it
carries the sweep of `012` and `023` backwards to theirs, times the loop of `02`. -/
theorem halfTurned_tetraNeg (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (p02 : q02 ⟶ x02)
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03) (p03 : q03 ⟶ x03)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (eP13 : q13 ⊗ x13' ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (z13' : p13 ▷ x13' ≫ ev13 = eP13)
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (h1 : N.mem (𝟙_ C)) {d : k} (hd : cv02 ≫ ev02 = d • 𝟙 (𝟙_ C))
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    ((x01 ⊗ x12) ⊗ x23) ◁ BookPicture.turnRight
        (BookPicture.turnRight (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
          (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13))
        (coevThreeRight cQ03 cv02 cv23) (evThree eP13 eR12 eR23) ≫
      pairCell (rightCell N (riseCell ev01 ev12 p02) h' x23) (riseCell ev02 ev23 p03) =
    d • ((α_ x01 x12 x23).hom ▷ _ ≫
      pairCell (leftCell (riseCell ev12 ev23 p13) x01) (riseCell ev01 ev13 p03)) := by
  have H := halfTurned_tetraNeg_cut N (x23 := x23) ev01 eR01 cv01 ev02 cv02 cQ02 p02 eP03 cQ03 p03
    ev12 eR12 cv12 ev13 eR13 cv13 eP13 p13 ev23 eR23 cv23 z01 z02 z03 z12 z13 z13' z23 h1
    (λ_ x02).inv (ω := d • 𝟙 (𝟙_ C)) (by rw [← hd]; monoidal) h h'
  rw [← cancel_mono (λ_ x03).inv]
  calc _ = _ := by simp only [pairCell, leftCell]; monoidal
    _ = _ := H
    _ = _ := by
      simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
      congr 1
      monoidal

/-- **A positive coupon turned half round**, from the triangles `012` and `023` backwards: it
carries the sweep of `123` and `013` backwards to theirs, times the loop of `13`. -/
theorem halfTurned_tetra (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (eP02 : q02 ⊗ x02' ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03) (p03 : q03 ⟶ x03)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13)
    (p13 : q13 ⟶ x13)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z02' : p02 ▷ x02' ≫ ev02 = eP02)
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (h1 : N.mem (𝟙_ C)) {d : k} (hd : cv13 ≫ ev13 = d • 𝟙 (𝟙_ C))
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ (x12 ⊗ x23)) ◁ BookPicture.turnRight
        (BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
          (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23))
        (coevThreeRight cQ03 cv01 cv13) (evThree eP02 eR01 eR12) ≫
      pairCell (leftCell (riseCell ev12 ev23 p13) x01) (riseCell ev01 ev13 p03) =
    d • ((α_ x01 x12 x23).inv ▷ _ ≫
      pairCell (rightCell N (riseCell ev01 ev12 p02) h' x23) (riseCell ev02 ev23 p03)) := by
  have H := halfTurned_tetra_cut N (x23 := x23) ev01 eR01 cv01 ev02 eR02 cv02 eP02 p02 eP03 cQ03
    p03 ev12 eR12 cv12 ev13 cv13 cQ13 p13 ev23 eR23 cv23 z01 z02 z02' z03 z12 z13 z23 h1
    (λ_ x13).inv ((ρ_ x01).hom ≫ (λ_ x01).inv) (ω := d • 𝟙 (𝟙_ C))
    (by
      rw [show cv13 ≫ (λ_ x13).inv ▷ x13' ≫ (α_ (𝟙_ C) x13 x13').hom ≫ 𝟙_ C ◁ ev13 ≫
          (ρ_ (𝟙_ C)).hom = d • 𝟙 (𝟙_ C) by rw [← hd]; monoidal]
      simp) h h'
  rw [← cancel_mono (λ_ x03).inv]
  calc _ = _ := by simp only [pairCell, leftCell]; monoidal
    _ = _ := H
    _ = _ := by
      simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
      congr 1
      monoidal

end DefectTQFT.BookCells
