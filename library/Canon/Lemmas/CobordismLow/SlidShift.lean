import Canon.Lemmas.CobordismLow.SlidPowers

/-!
# Circles of slid powers as traces and rotations as shifts

A cup `C` off which the diagonal of slid powers slides closes the powers to traces, on which a
power acts by being shifted around. For a left adjoint `C ≫ pow (-1, 0)` of the 1-morphism whose
mates of the slides are the transported slides of the cup, the circle of degree `q` is the trace of
the power `q - 1`, and its rotations are the shifts.

## Main definitions

* `CobordismLow.SlidPowers.powerTrace`, `CobordismLow.SlidPowers.shift`: traces and their shifts.
* `CobordismLow.SlidPowers.toTrace`: circles as traces.

## Main results

* `CobordismLow.SlidPowers.turn_eq_toTurn`: the mates are the transported slides.
* `CobordismLow.SlidPowers.rotate_toTrace_of_shift`: rotations are shifts.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o}

namespace SlidPowers

variable (S : SlidPowers ev) {C : o ⟶ P}

/-- The closing of a power between a cup and the 1-morphism. -/
abbrev powerTrace (C : o ⟶ P) (n : ℤ) : o ⟶ o :=
  (C ≫ S.pow (n, 0)) ≫ ev

/-- The shift of a diagonal power, born by `ψ` at the cup, around a trace. -/
def shift {k : ℤ} (ψ : C ⟶ C ≫ S.pow (k, k)) (n : ℤ) : S.powerTrace C n ⟶ S.powerTrace C n :=
  ψ ▷ S.pow (n, 0) ▷ ev ⊗≫ C ◁ (S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫
    (C ≫ S.pow (n, 0)) ◁ (S.slide k).hom

variable {L : o ⟶ P} (adj : L ⊣ ev) (ℓ : L ≅ C ≫ S.pow (-1, 0))

/-- A rotation of a circle is the shift born by the mate of the slide. -/
theorem rotate_eq_shift (k q : ℤ) : S.rotate adj k q = S.shift (S.turn adj k) q :=
  rfl

/-- A slide at the cup moved to the left adjoint. -/
def toTurn {k : ℤ} (ψ : C ⟶ C ≫ S.pow (k, k)) : L ⟶ L ≫ S.pow (k, k) :=
  ℓ.hom ⊗≫ ψ ▷ S.pow (-1, 0) ⊗≫ C ◁ (S.swap (k, k) (-1, 0)).hom ⊗≫ ℓ.inv ▷ S.pow (k, k)

/-- A 2-morphism at the left adjoint fixes the unit as far as the moved slide does on the trace of
the power minus one. -/
theorem unit_toTurn {k : ℤ} (ψ : C ⟶ C ≫ S.pow (k, k)) :
    adj.unit ≫ S.toTurn ℓ ψ ▷ ev ⊗≫ L ◁ (S.slide k).hom =
      (adj.unit ≫ ℓ.hom ▷ ev) ≫ S.shift ψ (-1) ≫ ℓ.inv ▷ ev := by
  calc _ = adj.unit ⊗≫ ℓ.hom ▷ ev ⊗≫ ψ ▷ S.pow (-1, 0) ▷ ev ⊗≫
        C ◁ (S.swap (k, k) (-1, 0)).hom ▷ ev ⊗≫
        (ℓ.inv ▷ (S.pow (k, k) ≫ ev) ≫ L ◁ (S.slide k).hom) := by
          dsimp [toTurn]; bicategory
    _ = _ := by rw [← whisker_exchange]; dsimp [shift]; bicategory

/-- Where the shift of the trace of the power minus one is the identity, the mate of the slide is
the moved slide. -/
theorem turn_eq_toTurn {k : ℤ} (ψ : C ⟶ C ≫ S.pow (k, k))
    (hψ : S.shift ψ (-1) = 𝟙 (S.powerTrace C (-1))) : S.turn adj k = S.toTurn ℓ ψ := by
  refine (S.eq_turn adj _ ?_).symm
  rw [S.unit_toTurn, hψ, Category.id_comp, Category.assoc, hom_inv_whiskerRight,
    Category.comp_id]

/-- A circle as the trace of one power less. -/
def toTrace {q n : ℤ} (h : -1 + q = n) :
    S.circle adj q ≅ S.powerTrace C n :=
  whiskerRightIso (whiskerRightIso ℓ (S.pow (q, 0)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso C (S.add (show ((-1, 0) : ℤ × ℤ) + (q, 0) = (n, 0) by simp [h]))) ev

/-- A rotation is the shift born by any slide at the cup whose shift of the trace of the power
minus one is the identity. -/
theorem rotate_toTrace_of_shift {q n : ℤ} (h : -1 + q = n) {k : ℤ} (ψ : C ⟶ C ≫ S.pow (k, k))
    (hψ : S.shift ψ (-1) = 𝟙 (S.powerTrace C (-1))) :
    S.rotate adj k q ≫ (S.toTrace adj ℓ h).hom = (S.toTrace adj ℓ h).hom ≫ S.shift ψ n := by
  have e : ((-1, 0) : ℤ × ℤ) + (q, 0) = (n, 0) := by simp [h]
  rw [S.rotate_eq_shift, S.turn_eq_toTurn adj ℓ ψ hψ]
  calc _ = ℓ.hom ▷ S.pow (q, 0) ▷ ev ⊗≫ ψ ▷ S.pow (-1, 0) ▷ S.pow (q, 0) ▷ ev ⊗≫
        C ◁ (S.swap (k, k) (-1, 0)).hom ▷ S.pow (q, 0) ▷ ev ⊗≫
        (ℓ.inv ▷ (S.pow (k, k) ≫ S.pow (q, 0)) ≫ L ◁ (S.swap (k, k) (q, 0)).hom) ▷ ev ⊗≫
        ((L ≫ S.pow (q, 0)) ◁ (S.slide k).hom ≫ (ℓ.hom ▷ S.pow (q, 0)) ▷ ev) ⊗≫
        C ◁ (S.add e).hom ▷ ev ⊗≫ 𝟙 (S.powerTrace C n) := by
          simp only [shift, toTurn, toTrace, Iso.trans_hom, whiskerRightIso_hom,
            whiskerLeftIso_hom]
          bicategory
    _ = ℓ.hom ▷ S.pow (q, 0) ▷ ev ⊗≫ ψ ▷ S.pow (-1, 0) ▷ S.pow (q, 0) ▷ ev ⊗≫
        C ◁ (S.swap (k, k) (-1, 0)).hom ▷ S.pow (q, 0) ▷ ev ⊗≫
        (C ≫ S.pow (-1, 0)) ◁ (S.swap (k, k) (q, 0)).hom ▷ ev ⊗≫
        ((ℓ.inv ≫ ℓ.hom) ▷ S.pow (q, 0)) ▷ (S.pow (k, k) ≫ ev) ⊗≫
        C ◁ ((S.pow (-1, 0) ≫ S.pow (q, 0)) ◁ (S.slide k).hom ≫ (S.add e).hom ▷ ev) ⊗≫
        𝟙 (S.powerTrace C n) := by
          rw [← whisker_exchange, whisker_exchange (η := (ℓ.hom ▷ S.pow (q, 0)))]; bicategory
    _ = ℓ.hom ▷ S.pow (q, 0) ▷ ev ⊗≫ ψ ▷ (S.pow (-1, 0) ≫ S.pow (q, 0)) ▷ ev ⊗≫
        C ◁ ((α_ _ _ _).inv ≫ (S.swap (k, k) (-1, 0)).hom ▷ S.pow (q, 0) ≫ (α_ _ _ _).hom ≫
          S.pow (-1, 0) ◁ (S.swap (k, k) (q, 0)).hom ≫ (α_ _ _ _).inv ≫
            (S.add e).hom ▷ S.pow (k, k)) ▷ ev ⊗≫
        (C ≫ S.pow (n, 0)) ◁ (S.slide k).hom := by
          rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = ℓ.hom ▷ S.pow (q, 0) ▷ ev ⊗≫
        (ψ ▷ (S.pow (-1, 0) ≫ S.pow (q, 0)) ≫ (C ≫ S.pow (k, k)) ◁ (S.add e).hom) ▷ ev ⊗≫
        C ◁ (S.swap (k, k) (n, 0)).hom ▷ ev ⊗≫ (C ≫ S.pow (n, 0)) ◁ (S.slide k).hom := by
          rw [S.swap_add_right e]; bicategory
    _ = _ := by
          rw [← whisker_exchange]
          simp only [shift, toTrace, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
          bicategory

end SlidPowers

end CobordismLow
