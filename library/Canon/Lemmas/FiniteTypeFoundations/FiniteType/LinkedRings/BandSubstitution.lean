/-
A hooked band takes the place of a ring.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Substitution

/-!
# A hooked band takes the place of a ring

An arc whose left leg runs through an event family and which is clasped with an arc hooking a band
may be removed with that arc, up to replacement, and the family evaluated at the band.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.passRight`: the variable passes an inserted object.
* `FiniteTypeFoundations.LinkedRings.claspArcs`, `hookBand`: the clasp and the hook.

## Main results

* `FiniteTypeFoundations.LinkedRings.claspArcs_eq`: the clasp with the arc from above on the left.
* `FiniteTypeFoundations.LinkedRings.IsEventFamily.claspHook`: the band takes the place.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- The variable passes an object inserted before it. -/
def passRight {X Y : C} (Z : C) (F : ∀ a, X ⊗ a ⟶ Y ⊗ a) (a : C) :
    (X ⊗ Z) ⊗ a ⟶ (Y ⊗ Z) ⊗ a :=
  𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ X ◁ (β_ a Z).inv ⊗≫ F a ▷ Z ⊗≫ Y ◁ (β_ a Z).hom ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a)

/-- An event passes an object. -/
theorem passRight_eventForm {X Y Q' Q : C} (U : X ⟶ Y ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C)
    (Z a : C) :
    passRight Z (eventForm U c) a =
      eventForm (𝟙 (X ⊗ Z) ⊗≫ U ▷ Z ⊗≫ (Y ⊗ Q') ◁ (β_ Q Z).hom ⊗≫
        Y ◁ ((β_ Q' Z).hom ▷ Q) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ (Q' ⊗ Q))) c a := by
  have hcap : (β_ Q' Z).inv ▷ Q ⊗≫ Q' ◁ (β_ Q Z).inv ⊗≫ c ▷ Z =
      𝟙 ((Z ⊗ Q') ⊗ Q) ⊗≫ Z ◁ c ⊗≫ 𝟙 (𝟙_ C ⊗ Z) := by
    have h := BraidedCategory.braiding_inv_naturality_right Z c
    rw [BraidedCategory.braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at h
    calc _ = 𝟙 ((Z ⊗ Q') ⊗ Q) ⊗≫ (((α_ Z Q' Q).inv ≫ (β_ Q' Z).inv ▷ Q ≫ (α_ Q' Z Q).hom ≫
          Q' ◁ (β_ Q Z).inv ≫ (α_ Q' Q Z).inv) ≫ c ▷ Z) := by monoidal
      _ = _ := by rw [← h]; monoidal
  calc passRight Z (eventForm U c) a
      = 𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ (X ◁ (β_ a Z).inv ≫ U ▷ (a ⊗ Z)) ⊗≫
          Y ◁ Q' ◁ (Pivotal.monodromy Q a ▷ Z) ⊗≫
            Y ◁ (c ▷ (a ⊗ Z) ≫ 𝟙_ C ◁ (β_ a Z).hom) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a) := by
        simp only [passRight, eventForm]; monoidal
    _ = 𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ U ▷ (Z ⊗ a) ⊗≫
          Y ◁ Q' ◁ (𝟙 ((Q ⊗ Z) ⊗ a) ⊗≫ Q ◁ (β_ a Z).inv ⊗≫ Pivotal.monodromy Q a ▷ Z ⊗≫
            Q ◁ (β_ a Z).hom ⊗≫ 𝟙 ((Q ⊗ Z) ⊗ a)) ⊗≫
            Y ◁ (c ▷ (Z ⊗ a)) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a) := by
        rw [whisker_exchange, ← whisker_exchange c]; monoidal
    _ = 𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ U ▷ (Z ⊗ a) ⊗≫ (Y ⊗ Q') ◁ ((β_ Q Z).hom ▷ a) ⊗≫
          Y ◁ (((β_ Q' Z).hom ≫ (β_ Q' Z).inv) ▷ (Q ⊗ a) ≫
            (Q' ⊗ Z) ◁ Pivotal.monodromy Q a) ⊗≫ (Y ⊗ Q') ◁ ((β_ Q Z).inv ▷ a) ⊗≫
            Y ◁ (c ▷ (Z ⊗ a)) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a) := by
        rw [← braiding_conj_monodromy, Iso.hom_inv_id]; monoidal
    _ = 𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ U ▷ (Z ⊗ a) ⊗≫ (Y ⊗ Q') ◁ ((β_ Q Z).hom ▷ a) ⊗≫
          Y ◁ ((β_ Q' Z).hom ▷ (Q ⊗ a) ≫ ((β_ Q' Z).inv ▷ (Q ⊗ a) ≫
            (Q' ⊗ Z) ◁ Pivotal.monodromy Q a)) ⊗≫ (Y ⊗ Q') ◁ ((β_ Q Z).inv ▷ a) ⊗≫
            Y ◁ (c ▷ (Z ⊗ a)) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a) := by monoidal
    _ = 𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ U ▷ (Z ⊗ a) ⊗≫ (Y ⊗ Q') ◁ ((β_ Q Z).hom ▷ a) ⊗≫
          Y ◁ ((β_ Q' Z).hom ▷ (Q ⊗ a)) ⊗≫ (Y ⊗ Z) ◁ (Q' ◁ Pivotal.monodromy Q a) ⊗≫
            Y ◁ (((β_ Q' Z).inv ▷ Q ⊗≫ Q' ◁ (β_ Q Z).inv ⊗≫ c ▷ Z) ▷ a) ⊗≫
              𝟙 ((Y ⊗ Z) ⊗ a) := by
        rw [← whisker_exchange (β_ Q' Z).inv]; monoidal
    _ = _ := by rw [hcap, eventForm]; monoidal

/-- An event family stays one when the variable passes an object. -/
theorem IsEventFamily.passRight {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (Z : C) : IsEventFamily Ψ (LinkedRings.passRight Z F) := by
  obtain ⟨Q', Q, U, c, hF⟩ := hF
  refine ⟨Q', Q, 𝟙 (X ⊗ Z) ⊗≫ U ▷ Z ⊗≫ (Y ⊗ Q') ◁ (β_ Q Z).hom ⊗≫
    Y ◁ ((β_ Q' Z).hom ▷ Q) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ (Q' ⊗ Q)), c, fun a => ?_⟩
  have key : ∀ u : X ⊗ a ⟶ Y ⊗ a,
      𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ X ◁ (β_ a Z).inv ⊗≫ u ▷ Z ⊗≫ Y ◁ (β_ a Z).hom ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a) =
        (𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ X ◁ (β_ a Z).inv ⊗≫ 𝟙 ((𝟙_ C ⊗ (X ⊗ a)) ⊗ Z)) ≫
          (𝟙_ C ◁ u) ▷ Z ≫
            (𝟙 ((𝟙_ C ⊗ (Y ⊗ a)) ⊗ Z) ⊗≫ Y ◁ (β_ a Z).hom ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a)) := fun u => by
    monoidal
  exact ((SlotEq.of_eq (key _)).trans (((hF a).frame _ _ _ _).trans
    (.of_eq (key _).symm))).trans (.of_eq (passRight_eventForm U c Z a))

/-- An event read with a negative double braiding. -/
theorem eventForm_eq_negative {X Y Q' Q : C} (U : X ⟶ Y ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C) (a : C) :
    eventForm U c a = (U ≫ Y ◁ (β_ Q Q').inv) ▷ a ⊗≫ Y ◁ (Q ◁ clasp false Q' a) ⊗≫
      Y ◁ (((β_ Q Q').hom ≫ c) ▷ a) ⊗≫ 𝟙 (Y ⊗ a) := by
  have h : Q' ◁ Pivotal.monodromy Q a ⊗≫ c ▷ a =
      (α_ Q' Q a).inv ≫ ((β_ Q Q').inv ▷ a ⊗≫ Q ◁ clasp false Q' a ⊗≫ (β_ Q Q').hom ▷ a) ≫
        c ▷ a := by
    have h := @clasp_false_cap C _ _ (reverseBraiding C) Q' Q c a
    calc _ = (α_ Q' Q a).inv ≫ ((α_ Q' Q a).hom ≫ Q' ◁ Pivotal.monodromy Q a ≫ (α_ Q' Q a).inv ≫
          c ▷ a) := by monoidal
      _ = _ := congrArg (fun u => (α_ Q' Q a).inv ≫ u) h
  calc eventForm U c a
      = U ▷ a ⊗≫ Y ◁ (Q' ◁ Pivotal.monodromy Q a ⊗≫ c ▷ a) ⊗≫ 𝟙 (Y ⊗ a) := by
        simp only [eventForm]; monoidal
    _ = _ := by rw [h]; monoidal

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- The clasp of an arc from below with an arc from above. -/
def claspArcs : s ⊗ s' ⟶ s ⊗ s' :=
  (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ⊗≫ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
    ev ▷ (s ⊗ s') ≫ (λ_ (s ⊗ s')).hom

/-- The clasp drawn with the arc from above on the left of the arc from below. -/
theorem claspArcs_eq :
    claspArcs η ev = (λ_ (s ⊗ s')).inv ≫ η ▷ (s ⊗ s') ⊗≫ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
      (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom := by
  have cup := cup_pass η s'
  have cup' : (ρ_ s).inv ≫ s ◁ η ⊗≫ (β_ s s).inv ▷ s' =
      (λ_ s).inv ≫ η ▷ s ⊗≫ s ◁ (β_ s' s).hom ⊗≫ 𝟙 ((s ⊗ s) ⊗ s') :=
    @cup_pass C _ _ (reverseBraiding C) s s' η s
  have cap := cap_pass ev s'
  have cap' : (β_ s s).inv ▷ s' ⊗≫ s ◁ ev ≫ (ρ_ s).hom =
      𝟙 ((s ⊗ s) ⊗ s') ⊗≫ s ◁ (β_ s s').hom ⊗≫ ev ▷ s ≫ (λ_ s).hom :=
    @cap_pass C _ _ (reverseBraiding C) s s' ev s
  calc claspArcs η ev
      = 𝟙 _ ⊗≫ s ◁ ((ρ_ s').inv ≫ s' ◁ η ⊗≫ (β_ s' s).hom ▷ s') ⊗≫
          (s ◁ (β_ s s').hom) ▷ s' ⊗≫ ev ▷ (s ⊗ s') ⊗≫ 𝟙 (s ⊗ s') := by
        simp only [claspArcs, Pivotal.monodromy]; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ ((λ_ s').inv ≫ η ▷ s') ⊗≫ (s ⊗ s) ◁ (β_ s' s').inv ⊗≫
          (𝟙 ((s ⊗ s) ⊗ s') ⊗≫ s ◁ (β_ s s').hom ⊗≫ ev ▷ s ≫ (λ_ s).hom) ▷ s' ⊗≫
            𝟙 (s ⊗ s') := by
        rw [cup]; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ ((λ_ s').inv ≫ η ▷ s') ⊗≫
          ((s ⊗ s) ◁ (β_ s' s').inv ≫ (β_ s s).inv ▷ (s' ⊗ s')) ⊗≫ s ◁ ev ▷ s' ⊗≫
            𝟙 (s ⊗ s') := by
        rw [← cap']; monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ s).inv ≫ s ◁ η ⊗≫ (β_ s s).inv ▷ s') ▷ s' ⊗≫
          (s ⊗ s) ◁ (β_ s' s').inv ⊗≫ s ◁ ev ▷ s' ⊗≫ 𝟙 (s ⊗ s') := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ s') ⊗≫ (s ◁ (β_ s' s).hom) ▷ s' ⊗≫
          s ◁ (𝟙 ((s ⊗ s') ⊗ s') ⊗≫ s ◁ (β_ s' s').inv ⊗≫ ev ▷ s' ≫ (λ_ s').hom) ⊗≫
            𝟙 (s ⊗ s') := by
        rw [cup']; monoidal
    _ = _ := by
        rw [← cap]; simp only [Pivotal.monodromy]; monoidal

/-- An arc from below which hooks the band `P` on its right. -/
def hookBand (P : C) : (s ⊗ s') ⊗ P ⟶ P :=
  𝟙 ((s ⊗ s') ⊗ P) ⊗≫ s ◁ clasp false s' P ⊗≫ ev ▷ P ≫ (λ_ P).hom

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **A hooked band takes the place of the leg of an arc clasped with the hook.** -/
theorem IsEventFamily.claspHook {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (P : C) :
    SlotEq Ψ (X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ F s ▷ (s' ⊗ P) ⊗≫
      Y ◁ (claspArcs η ev ▷ P ≫ hookBand ev P)) (F P) := by
  obtain ⟨Q', Q, U, c, hF⟩ := hF
  set U' := U ≫ Y ◁ (β_ Q Q').inv with hU'
  set c' := (β_ Q Q').hom ≫ c with hc'
  set g := chain η ev (Pivotal.monodromy s' s) (clasp false s' P) with hg
  have hG : ∀ u : X ⊗ s ⟶ Y ⊗ s, X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ u ▷ (s' ⊗ P) ⊗≫
      Y ◁ (claspArcs η ev ▷ P ≫ hookBand ev P) =
        X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ (u ⊗ₘ g) ⊗≫ Y ◁ (ev ▷ P ≫ (λ_ P).hom) := fun u => by
    calc _ = X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ u ▷ (s' ⊗ P) ⊗≫
          (Y ⊗ s) ◁ ((λ_ (s' ⊗ P)).inv ≫ 𝟙 _ ⊗≫ s' ◁ (η ▷ P) ⊗≫
            Pivotal.monodromy s' s ▷ (s' ⊗ P)) ⊗≫
            Y ◁ (ev ▷ ((s ⊗ s') ⊗ P) ≫ 𝟙_ C ◁ hookBand ev P) ⊗≫ 𝟙 (Y ⊗ P) := by
          simp only [claspArcs]; monoidal
      _ = _ := by
          rw [← whisker_exchange ev]
          simp only [hg, chain, hookBand, tensorHom_def]
          monoidal
  have h1 : SlotEq Ψ (X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ (F s ⊗ₘ g) ⊗≫ Y ◁ (ev ▷ P ≫ (λ_ P).hom))
      (X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ (eventForm U c s ⊗ₘ g) ⊗≫
        Y ◁ (ev ▷ P ≫ (λ_ P).hom)) := by
    have key : ∀ u : X ⊗ s ⟶ Y ⊗ s,
        X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ (u ⊗ₘ g) ⊗≫ Y ◁ (ev ▷ P ≫ (λ_ P).hom) =
        (X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ 𝟙 ((𝟙_ C ⊗ (X ⊗ s)) ⊗ (s' ⊗ P))) ≫
          (𝟙_ C ◁ u) ▷ (s' ⊗ P) ≫
            (𝟙 ((𝟙_ C ⊗ (Y ⊗ s)) ⊗ (s' ⊗ P)) ⊗≫ (Y ⊗ s) ◁ g ⊗≫
              Y ◁ (ev ▷ P ≫ (λ_ P).hom)) := fun u => by
      simp only [tensorHom_def]; monoidal
    rw [key, key]
    exact (hF s).frame _ _ _ _
  have h2 : X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ (eventForm U c s ⊗ₘ g) ⊗≫
      Y ◁ (ev ▷ P ≫ (λ_ P).hom) =
      U' ▷ P ⊗≫ Y ◁ (Q ◁ chain η ev (clasp false Q' s) g) ⊗≫ Y ◁ (c' ▷ P) ⊗≫
        𝟙 (Y ⊗ P) := by
    rw [eventForm_eq_negative, ← hU', ← hc']
    calc _ = (X ◁ ((λ_ P).inv ≫ η ▷ P) ≫ U' ▷ ((s ⊗ s') ⊗ P)) ⊗≫
            Y ◁ Q ◁ (clasp false Q' s ▷ (s' ⊗ P)) ⊗≫
              (Y ◁ (c' ▷ (s ⊗ (s' ⊗ P))) ≫ Y ◁ (𝟙_ C ◁ (s ◁ g ⊗≫ (ev ▷ P ≫ (λ_ P).hom)))) ⊗≫
                𝟙 (Y ⊗ P) := by
          simp only [tensorHom_def]; monoidal
      _ = (U' ▷ P ≫ (Y ⊗ (Q ⊗ Q')) ◁ ((λ_ P).inv ≫ η ▷ P)) ⊗≫
            Y ◁ Q ◁ (clasp false Q' s ▷ (s' ⊗ P)) ⊗≫
              Y ◁ ((Q ⊗ Q') ◁ (s ◁ g ⊗≫ (ev ▷ P ≫ (λ_ P).hom)) ≫ c' ▷ P) ⊗≫
                𝟙 (Y ⊗ P) := by
          rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange c', ← whisker_exchange U']
      _ = _ := by simp only [chain, tensorHom_def]; monoidal
  have h3 : SlotEq Ψ (chain η ev (clasp false Q' s) g) (clasp false Q' P) := hpair false Q' P
  have h4 : SlotEq Ψ (U' ▷ P ⊗≫ Y ◁ (Q ◁ chain η ev (clasp false Q' s) g) ⊗≫ Y ◁ (c' ▷ P) ⊗≫
      𝟙 (Y ⊗ P)) (eventForm U c P) := by
    have key : ∀ u : Q' ⊗ P ⟶ Q' ⊗ P,
        U' ▷ P ⊗≫ Y ◁ (Q ◁ u) ⊗≫ Y ◁ (c' ▷ P) ⊗≫ 𝟙 (Y ⊗ P) =
          (U' ▷ P ⊗≫ 𝟙 (((Y ⊗ Q) ⊗ (Q' ⊗ P)) ⊗ 𝟙_ C)) ≫ ((Y ⊗ Q) ◁ u) ▷ 𝟙_ C ≫
            (𝟙 (((Y ⊗ Q) ⊗ (Q' ⊗ P)) ⊗ 𝟙_ C) ⊗≫ Y ◁ (c' ▷ P) ⊗≫ 𝟙 (Y ⊗ P)) := fun u => by
      monoidal
    rw [eventForm_eq_negative, ← hU', ← hc', key, key]
    exact h3.frame _ _ _ _
  exact ((((SlotEq.of_eq (hG _)).trans h1).trans (.of_eq h2)).trans h4).trans (hF P).symm

end FiniteTypeFoundations.LinkedRings

end
