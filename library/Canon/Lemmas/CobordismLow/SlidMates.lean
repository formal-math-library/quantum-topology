import Canon.Lemmas.CobordismLow.SlidShift

/-!
# Slides of one side and their mates at a cup

In a family of slid powers a power of the first generator slides off the 1-morphism to the inverse
power of the second. Mates of these slides at a cup give slides of the diagonal at the cup. The
shift of a trace by such a slide is the passage of the power around it.

## Main definitions

* `CobordismLow.SlidPowers.slideSide`: the slide of a power of the first generator.
* `CobordismLow.SlidPowers.carry`: a 2-morphism between powers after the cup, carried along a
  further power.
* `CobordismLow.SlidPowers.cupSlide`: the slide of the diagonal at the cup.

## Main results

* `CobordismLow.SlidPowers.add_shift_cupSlide`: shifts by these slides are passages of powers.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o}

namespace SlidPowers

variable (S : SlidPowers ev) {C : o ⟶ P}

/-- A power of the first generator slides off to the inverse power of the second. -/
def slideSide (k : ℤ) : S.pow (k, 0) ≫ ev ≅ S.pow (0, -k) ≫ ev :=
  whiskerRightIso (S.add (show ((0, -k) : ℤ × ℤ) + (k, k) = (k, 0) by simp)).symm ev ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (S.slide k)

/-! ### Carrying -/

/-- A 2-morphism between powers after the cup, carried along a further power. -/
def carry {a b : ℤ × ℤ} (E : C ≫ S.pow a ⟶ C ≫ S.pow b) {c s t : ℤ × ℤ} (h : a + c = s)
    (h' : b + c = t) : C ≫ S.pow s ⟶ C ≫ S.pow t :=
  C ◁ (S.add h).inv ≫ (α_ _ _ _).inv ≫ E ▷ S.pow c ≫ (α_ _ _ _).hom ≫ C ◁ (S.add h').hom

/-- Multiplying after carrying is carrying after multiplying. -/
theorem add_carry {a b : ℤ × ℤ} (E : C ≫ S.pow a ⟶ C ≫ S.pow b) {c s t : ℤ × ℤ}
    (h : a + c = s) (h' : b + c = t) :
    (α_ _ _ _).hom ≫ C ◁ (S.add h).hom ≫ S.carry E h h' =
      E ▷ S.pow c ≫ (α_ _ _ _).hom ≫ C ◁ (S.add h').hom := by
  simp [carry]

/-- Carrying along two powers is carrying along their sum. -/
theorem carry_carry {a b : ℤ × ℤ} (E : C ≫ S.pow a ⟶ C ≫ S.pow b) {c s t d e x y : ℤ × ℤ}
    (h : a + c = s) (h' : b + c = t) (g : s + d = x) (g' : t + d = y) (he : c + d = e)
    (k : a + e = x) (k' : b + e = y) :
    S.carry (S.carry E h h') g g' = S.carry E k k' := by
  refine (cancel_epi ((α_ C (S.pow s) (S.pow d)).hom ≫ C ◁ (S.add g).hom)).1 ?_
  rw [Category.assoc, S.add_carry]
  refine (cancel_epi ((α_ C (S.pow a) (S.pow c)).hom ▷ S.pow d ≫
    (C ◁ (S.add h).hom) ▷ S.pow d)).1 ?_
  calc _ = ((α_ C (S.pow a) (S.pow c)).hom ≫ C ◁ (S.add h).hom ≫ S.carry E h h') ▷ S.pow d ≫
        (α_ _ _ _).hom ≫ C ◁ (S.add g').hom := by simp
    _ = 𝟙 _ ⊗≫ E ▷ S.pow c ▷ S.pow d ⊗≫
        C ◁ ((S.add h').hom ▷ S.pow d ≫ (S.add g').hom) := by rw [S.add_carry]; bicategory
    _ = 𝟙 _ ⊗≫ (E ▷ (S.pow c ≫ S.pow d) ≫ (C ≫ S.pow b) ◁ (S.add he).hom) ⊗≫
        C ◁ (S.add k').hom := by
          rw [S.add_assoc h' g' he k']; bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ S.pow a) ◁ (S.add he).hom ⊗≫
        (E ▷ S.pow e ≫ (α_ _ _ _).hom ≫ C ◁ (S.add k').hom) := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ (S.pow a ◁ (S.add he).hom ≫ (S.add k).hom) ⊗≫ S.carry E k k' := by
          rw [← S.add_carry E k k']; bicategory
    _ = _ := by rw [S.add_assoc' h g he k]; bicategory

/-! ### The slides at the cup -/

/-- The slide of the diagonal at the cup, from a mate of the slide of one side. -/
def cupSlide {k : ℤ} (e : C ≫ S.pow (0, -k) ≅ C ≫ S.pow (k, 0)) : C ⟶ C ≫ S.pow (k, k) :=
  (ρ_ C).inv ≫ C ◁ S.zero.inv ≫
    S.carry e.hom (c := (0, k)) (show ((0, -k) : ℤ × ℤ) + (0, k) = 0 by ext <;> simp)
      (show ((k, 0) : ℤ × ℤ) + (0, k) = (k, k) by simp)

/-- A slide at the cup followed by a power is the mate carried along. -/
theorem cupSlide_carry {k : ℤ} (e : C ≫ S.pow (0, -k) ≅ C ≫ S.pow (k, 0)) {x y : ℤ × ℤ}
    (h' : (k, k) + x = y) {c : ℤ × ℤ}
    (hc : (0, k) + x = c) (g : (0, -k) + c = x) (g' : (k, 0) + c = y) :
    S.cupSlide e ▷ S.pow x ≫ (α_ _ _ _).hom ≫ C ◁ (S.add h').hom = S.carry e.hom g g' := by
  calc _ = (ρ_ C).inv ▷ S.pow x ≫ (C ◁ S.zero.inv) ▷ S.pow x ≫
        (S.carry e.hom (c := (0, k)) (show ((0, -k) : ℤ × ℤ) + (0, k) = 0 by ext <;> simp)
          (show ((k, 0) : ℤ × ℤ) + (0, k) = (k, k) by simp) ▷ S.pow x ≫
          (α_ _ _ _).hom ≫ C ◁ (S.add h').hom) := by simp [cupSlide]
    _ = 𝟙 _ ⊗≫ C ◁ (S.zero.inv ▷ S.pow x ≫ (S.add (_root_.zero_add x)).hom) ⊗≫
        S.carry e.hom g g' := by
          rw [← S.add_carry _ (_root_.zero_add x) h', S.carry_carry _ _ _ _ _ hc g g']; bicategory
    _ = _ := by rw [S.zero_add, ← comp_whiskerRight_assoc, Iso.inv_hom_id]; bicategory

/-- The shift of a trace by a power is that power passed around it: slid off the 1-morphism,
exchanged with the rest and moved back at the cup. -/
theorem add_shift_cupSlide {i j n : ℤ} (e : C ≫ S.pow (0, -j) ≅ C ≫ S.pow (j, 0))
    (h : ((i, 0) : ℤ × ℤ) + (j, 0) = (n, 0))
    (h' : ((j, 0) : ℤ × ℤ) + (i, 0) = (n, 0)) :
    (C ◁ (S.add h).hom) ▷ ev ≫ S.shift (S.cupSlide e) n =
      𝟙 _ ⊗≫ (C ≫ S.pow (i, 0)) ◁ (S.slideSide j).hom ⊗≫
        C ◁ (S.swap (i, 0) (0, -j)).hom ▷ ev ⊗≫ e.hom ▷ S.pow (i, 0) ▷ ev ⊗≫
          (C ◁ (S.add h').hom) ▷ ev := by
  obtain rfl : i + j = n := congrArg Prod.fst h
  have h₁ : ((j, j) : ℤ × ℤ) + (i + j, 0) = (i + j + j, j) := by simp; omega
  have h₂ : ((i + j, 0) : ℤ × ℤ) + (j, j) = (i + j + j, j) := by simp
  have hc : ((0, j) : ℤ × ℤ) + (i + j, 0) = (i + j, j) := by simp
  have g : ((0, -j) : ℤ × ℤ) + (i + j, j) = (i + j, 0) := by simp
  have g' : ((j, 0) : ℤ × ℤ) + (i + j, j) = (i + j + j, j) := by simp; omega
  have gb : ((0, -j) : ℤ × ℤ) + (j, j) = (j, 0) := by simp
  have gu : ((i, 0) : ℤ × ℤ) + (0, -j) = (i, -j) := by simp
  have gu' : ((0, -j) : ℤ × ℤ) + (i, 0) = (i, -j) := by simp
  have gv : ((i, 0) : ℤ × ℤ) + (j, j) = (i + j, j) := by simp
  have gw : ((i, -j) : ℤ × ℤ) + (j, j) = (i + j, 0) := by simp
  have hs : (S.swap (j, j) (i + j, 0)).hom = (S.add h₁).hom ≫ (S.add h₂).inv := by
    rw [← S.swap_add h₁ h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₁ : (S.add h).hom ≫ (S.add g).inv =
      S.pow (i, 0) ◁ (S.add gb).inv ≫ (α_ _ _ _).inv ≫
        (S.swap (i, 0) (0, -j)).hom ▷ S.pow (j, j) ≫ (α_ _ _ _).hom ≫
          S.pow (0, -j) ◁ (S.add gv).hom := by
    rw [← cancel_mono (S.add g).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← S.add_assoc gu' gw gv g, ← comp_whiskerRight_assoc, S.swap_add gu gu',
      S.add_assoc gu gw gb h, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
  let θ := e.hom ▷ S.pow (i, 0) ≫ (α_ C (S.pow (j, 0)) (S.pow (i, 0))).hom ≫
    C ◁ (S.add h').hom
  calc _ = 𝟙 _ ⊗≫ (C ◁ (S.add h).hom ≫ (S.cupSlide e ▷ S.pow (i + j, 0) ≫
          (α_ _ _ _).hom ≫ C ◁ (S.add h₁).hom)) ▷ ev ⊗≫
        C ◁ (S.add h₂).inv ▷ ev ⊗≫ (C ≫ S.pow (i + j, 0)) ◁ (S.slide j).hom := by
          rw [shift, hs]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ ((S.add h).hom ≫ (S.add g).inv) ▷ ev ⊗≫
        e.hom ▷ S.pow (i + j, j) ▷ ev ⊗≫
        C ◁ ((S.add g').hom ≫ (S.add h₂).inv) ▷ ev ⊗≫
        (C ≫ S.pow (i + j, 0)) ◁ (S.slide j).hom := by
          rw [S.cupSlide_carry e h₁ hc g g', carry]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ S.pow (i, 0) ◁ (S.add gb).inv ▷ ev ⊗≫
        C ◁ (S.swap (i, 0) (0, -j)).hom ▷ S.pow (j, j) ▷ ev ⊗≫
        ((C ≫ S.pow (0, -j)) ◁ (S.add gv).hom ≫ e.hom ▷ S.pow (i + j, j)) ▷ ev ⊗≫
        C ◁ ((S.add g').hom ≫ (S.add h₂).inv) ▷ ev ⊗≫
        (C ≫ S.pow (i + j, 0)) ◁ (S.slide j).hom := by
          rw [e₁]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ S.pow (i, 0) ◁ (S.add gb).inv ▷ ev ⊗≫
        C ◁ (S.swap (i, 0) (0, -j)).hom ▷ S.pow (j, j) ▷ ev ⊗≫
        e.hom ▷ (S.pow (i, 0) ≫ S.pow (j, j)) ▷ ev ⊗≫
        C ◁ ((S.pow (j, 0) ◁ (S.add gv).hom ≫ (S.add g').hom) ≫ (S.add h₂).inv) ▷ ev ⊗≫
        (C ≫ S.pow (i + j, 0)) ◁ (S.slide j).hom := by
          rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ S.pow (i, 0) ◁ (S.add gb).inv ▷ ev ⊗≫
        C ◁ (S.swap (i, 0) (0, -j)).hom ▷ S.pow (j, j) ▷ ev ⊗≫
        e.hom ▷ (S.pow (i, 0) ≫ S.pow (j, j)) ▷ ev ⊗≫
        C ◁ ((S.add h').hom ▷ S.pow (j, j) ≫ ((S.add h₂).hom ≫ (S.add h₂).inv)) ▷ ev ⊗≫
        (C ≫ S.pow (i + j, 0)) ◁ (S.slide j).hom := by
          rw [S.add_assoc' h' h₂ gv g']; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ S.pow (i, 0) ◁ (S.add gb).inv ▷ ev ⊗≫
        C ◁ (S.swap (i, 0) (0, -j)).hom ▷ S.pow (j, j) ▷ ev ⊗≫
        (θ ▷ (S.pow (j, j) ≫ ev) ≫ (C ≫ S.pow (i + j, 0)) ◁ (S.slide j).hom) ⊗≫
          𝟙 ((C ≫ S.pow (i + j, 0)) ≫ ev) := by
          rw [Iso.hom_inv_id]; dsimp [θ]; bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ S.pow (i, 0)) ◁ (S.add gb).inv ▷ ev ⊗≫
        (C ◁ (S.swap (i, 0) (0, -j)).hom ▷ (S.pow (j, j) ≫ ev) ⊗≫
          ((C ≫ S.pow (0, -j)) ≫ S.pow (i, 0)) ◁ (S.slide j).hom) ⊗≫
        θ ▷ ev := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ S.pow (i, 0)) ◁ (S.add gb).inv ▷ ev ⊗≫
        ((C ◁ (S.swap (i, 0) (0, -j)).hom) ▷ (S.pow (j, j) ≫ ev) ≫
          (C ≫ S.pow (0, -j) ≫ S.pow (i, 0)) ◁ (S.slide j).hom) ⊗≫
        θ ▷ ev := by bicategory
    _ = _ := by
          rw [← whisker_exchange]
          simp only [θ, slideSide, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
            Iso.symm_hom]
          bicategory

end SlidPowers

end CobordismLow
