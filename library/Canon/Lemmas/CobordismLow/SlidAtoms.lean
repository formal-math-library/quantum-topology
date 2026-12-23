import Canon.Lemmas.CobordismLow.SlidPowers

/-!
# Separate saddles are merges and splittings of circles

Let powers slide off a 1-morphism `ev` with a left adjoint `L`. If a 1-morphism `X` into the
source of `ev` is `L` followed by a power and a 1-morphism `Y` out of it is a power followed by
`ev`, then `X ≫ ev`, `L ≫ Y` and `X ≫ Y` are circles. In these coordinates the counit between `X`
and `Y` merges two circles. With a right adjoint which is `L` followed by the square, the unit
between them splits a circle.

## Main definitions

* `CobordismLow.SlidPowers.closeLeft`, `closeRight`, `join`: the circles of such a pair.
* `CobordismLow.SlidPowers.closeRight'`: the same with the right adjoint.

## Main results

* `CobordismLow.SlidPowers.counit_between_eq_mul`: the counit between them is a merge.
* `CobordismLow.SlidPowers.one_splitting`: a disc split is a pair.
* `CobordismLow.SlidPowers.unit_between_eq_splitting`: the unit between them is a splitting.
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLow.SlidPowers

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o} (S : SlidPowers ev)
  {L : o ⟶ P} (adj : L ⊣ ev) {X : o ⟶ P} {Y : P ⟶ o} {p q : ℤ}
  (a : X ≅ L ≫ S.pow (p, 0)) (b : Y ≅ S.pow (q, 0) ≫ ev)

/-- The first 1-morphism closed is a circle. -/
abbrev closeLeft : X ≫ ev ≅ S.circle adj p := whiskerRightIso a ev

/-- The second 1-morphism after the left adjoint is a circle. -/
abbrev closeRight : L ≫ Y ≅ S.circle adj q := whiskerLeftIso L b ≪≫ (α_ _ _ _).symm

/-- The two 1-morphisms composed are a circle. -/
abbrev join {s : ℤ} (h : p + q = s) : X ≫ Y ≅ S.circle adj s :=
  whiskerRightIso a Y ≪≫ whiskerLeftIso _ b ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ L _ _ ≪≫ whiskerLeftIso L
      (S.add (show ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) by simp [h]))) ev

/-- The counit between the two 1-morphisms merges the two circles. -/
theorem counit_between_eq_mul {s : ℤ} (h : p + q = s) :
    𝟙 ((X ≫ ev) ≫ (L ≫ Y)) ⊗≫ X ◁ adj.counit ▷ Y ⊗≫ (S.join adj a b h).hom =
      (S.closeLeft adj a).hom ▷ (L ≫ Y) ≫ S.circle adj p ◁ (S.closeRight adj b).hom ≫
        S.mul adj h := by
  have e : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) := by simp [h]
  calc _ = 𝟙 _ ⊗≫ (X ◁ (adj.counit ▷ Y) ≫ a.hom ▷ (𝟙 P ≫ Y)) ⊗≫
        (L ≫ S.pow (p, 0)) ◁ b.hom ⊗≫ L ◁ (S.add e).hom ▷ ev ⊗≫ 𝟙 _ := by
          dsimp [join, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ a.hom ▷ ((ev ≫ L) ≫ Y) ⊗≫
        (L ≫ S.pow (p, 0)) ◁ (adj.counit ▷ Y ≫ 𝟙 P ◁ b.hom) ⊗≫
          L ◁ (S.add e).hom ▷ ev ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by
          rw [← whisker_exchange]
          dsimp [mul, act, closeLeft, closeRight, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory

variable {R : o ⟶ P} (adj' : ev ⊣ R) (e : L ≫ S.pow (2, 0) ≅ R)

/-- The second 1-morphism after the right adjoint is a circle. -/
abbrev closeRight' {j : ℤ} (hj : 2 + q = j) : R ≫ Y ≅ S.circle adj j :=
  whiskerRightIso e.symm Y ≪≫ whiskerLeftIso _ b ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ L _ _ ≪≫ whiskerLeftIso L
      (S.add (show ((2, 0) : ℤ × ℤ) + (q, 0) = (j, 0) by simp [hj]))) ev

/-- Two opposite members born in front of a member, the second multiplied with it, are the inverse
of multiplication. -/
theorem splitZero_add {c d u v : ℤ × ℤ} (h : c + d = 0) (hu : d + u = v) (hv : c + v = u) :
    (λ_ (S.pow u)).inv ≫ S.splitZero h ▷ S.pow u ≫ (α_ _ _ _).hom ≫ S.pow c ◁ (S.add hu).hom =
      (S.add hv).inv := by
  rw [← cancel_mono (S.add hv).hom, Iso.inv_hom_id]
  simp only [Category.assoc]
  rw [← S.add_assoc h (_root_.zero_add u) hu hv, ← comp_whiskerRight_assoc,
    show S.splitZero h ≫ (S.add h).hom = S.zero.inv by simp [splitZero], S.zero_add,
    inv_hom_whiskerRight_assoc, Iso.inv_hom_id]

/-- The unit between the two 1-morphisms splits their circle. -/
theorem unit_between_eq_splitting {s i j : ℤ} (h : p + q = s) (hi : s + i = p) (hij : i + j = 2)
    (hj : 2 + q = j) :
    (S.join adj a b h).inv ⊗≫ X ◁ adj'.unit ▷ Y ⊗≫
        ((S.closeLeft adj a).hom ▷ (R ≫ Y) ≫
          S.circle adj p ◁ (S.closeRight' adj b e hj).hom) =
      (ρ_ (S.circle adj s)).inv ≫ S.circle adj s ◁ S.pair adj adj' e hij ≫ (α_ _ _ _).inv ≫
        S.mul adj hi ▷ S.circle adj j := by
  have h' : p + (2 - p) = 2 := by omega
  have hl : ((s, 0) : ℤ × ℤ) + (i, 0) = (p, 0) := by simp [hi]
  have hr : ((2 - p, 0) : ℤ × ℤ) + (s, 0) = (j, 0) := by simp; omega
  have h₀ : ((p, 0) : ℤ × ℤ) + (-p, 0) = 0 := by simp
  have h₂ : ((2, 0) : ℤ × ℤ) + (-p, 0) = (2 - p, 0) := by simp; omega
  have hm : ((-p, 0) : ℤ × ℤ) + (s, 0) = (q, 0) := by simp; omega
  have hq : ((2, 0) : ℤ × ℤ) + (q, 0) = (j, 0) := by simp [hj]
  have hpq : ((p, 0) : ℤ × ℤ) + (q, 0) = (s, 0) := by simp [h]
  let σ : 𝟙 P ⟶ ev ≫ L ≫ S.pow (2, 0) := adj'.unit ≫ ev ◁ e.inv
  rw [S.pair_mul adj adj' e hij hi hl, S.saddle_pass adj' e hij h' hl hr]
  calc _ = 𝟙 _ ⊗≫ L ◁ (S.add hpq).inv ▷ ev ⊗≫ (L ≫ S.pow (p, 0)) ◁ b.inv ⊗≫
        (a.inv ▷ (𝟙 P ≫ Y) ≫ X ◁ (adj'.unit ▷ Y)) ⊗≫ a.hom ▷ (ev ≫ R ≫ Y) ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev) ◁ (S.closeRight' adj b e hj).hom ⊗≫ 𝟙 _ := by
          dsimp [join, closeLeft, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ L ◁ (S.add hpq).inv ▷ ev ⊗≫ (L ≫ S.pow (p, 0)) ◁ b.inv ⊗≫
        (L ≫ S.pow (p, 0)) ◁ adj'.unit ▷ Y ⊗≫ (a.inv ≫ a.hom) ▷ (ev ≫ R ≫ Y) ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev) ◁ (S.closeRight' adj b e hj).hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          dsimp [whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ L ◁ (S.add hpq).inv ▷ ev ⊗≫
        (L ≫ S.pow (p, 0)) ◁ (𝟙 P ◁ b.inv ≫ σ ▷ Y) ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L ≫ S.pow (2, 0)) ◁ b.hom ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L) ◁ (S.add hq).hom ▷ ev ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]
          dsimp [closeRight', σ, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ L ◁ (S.add hpq).inv ▷ ev ⊗≫ (L ≫ S.pow (p, 0)) ◁ σ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L ≫ S.pow (2, 0)) ◁ (b.inv ≫ b.hom) ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L) ◁ (S.add hq).hom ▷ ev ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ L ◁ ((λ_ _).inv ≫ S.splitZero h₀ ▷ S.pow (s, 0) ≫ (α_ _ _ _).hom ≫
          S.pow (p, 0) ◁ (S.add hm).hom) ▷ ev ⊗≫
        (L ≫ S.pow (p, 0)) ◁ σ ▷ (S.pow (q, 0) ≫ ev) ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L) ◁ (S.add hq).hom ▷ ev ⊗≫ 𝟙 _ := by
          rw [S.splitZero_add h₀ hm hpq, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ S.pow (s, 0) ▷ ev ⊗≫
        (L ≫ S.pow (p, 0)) ◁ (𝟙 P ◁ (S.add hm).hom ≫ σ ▷ S.pow (q, 0)) ▷ ev ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L) ◁ (S.add hq).hom ▷ ev ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ L ◁ S.splitZero h₀ ▷ S.pow (s, 0) ▷ ev ⊗≫
        (L ≫ S.pow (p, 0)) ◁ σ ▷ (S.pow (-p, 0) ≫ S.pow (s, 0)) ▷ ev ⊗≫
        (L ≫ S.pow (p, 0) ≫ ev ≫ L) ◁ ((α_ _ _ _).hom ≫ S.pow (2, 0) ◁ (S.add hm).hom ≫
          (S.add hq).hom) ▷ ev ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [← S.add_assoc h₂ hr hm hq]; dsimp [saddle, σ]; bicategory


/-- A disc split is a pair. -/
theorem one_splitting {i j : ℤ} (hij : i + j = 2) :
    S.one adj ≫ (ρ_ (S.circle adj 0)).inv ≫ S.circle adj 0 ◁ S.pair adj adj' e hij ≫
        (α_ _ _ _).inv ≫ S.mul adj (_root_.zero_add i) ▷ S.circle adj j =
      S.pair adj adj' e hij := by
  calc _ = 𝟙 _ ⊗≫ (S.one adj ▷ 𝟙 o ≫ S.circle adj 0 ◁ S.pair adj adj' e hij) ⊗≫
        S.mul adj (_root_.zero_add i) ▷ S.circle adj j := by bicategory
    _ = 𝟙 _ ⊗≫ S.pair adj adj' e hij ⊗≫
        ((λ_ (S.circle adj i)).inv ≫ S.one adj ▷ S.circle adj i ≫
          S.mul adj (_root_.zero_add i)) ▷ S.circle adj j := by
          rw [← whisker_exchange]; bicategory
    _ = _ := by rw [S.one_mul]; bicategory

end CobordismLow.SlidPowers
