/-
An object takes the place of a ring that it is linked with.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Contraction
import Canon.Lemmas.Pivotal.LeftLoop

/-!
# Substitution of a band for a ring

A family of morphisms in one variable, in which the variable meets the other objects only by
double braidings and their inverses, has up to replacement the form of an event: a morphism which
does not see the variable, one double braiding with the variable, and a cap.  Indeed a double
braiding is replaced by two linked rings, and events compose.  So when the leg of a loop runs
through such a family and the other leg is linked with a ring around `P`, the loop and the ring
may be removed and the family evaluated at `P`: this is the slam dunk of a band.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.eventForm`, `IsEventFamily`.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsEventFamily.comp`, `isEventFamily_clasp`.
* `FiniteTypeFoundations.LinkedRings.IsEventFamily.substitute`: the slam dunk of a band.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- Replacement after a morphism. -/
theorem SlotEq.comp_left {P X Y : C} {x y : X ⟶ Y} (h : SlotEq Ψ x y) (a : P ⟶ X) :
    SlotEq Ψ (a ≫ x) (a ≫ y) := by
  have key : ∀ u : X ⟶ Y, a ≫ u = (a ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ 𝟙_ C)) ≫ (𝟙_ C ◁ u) ▷ 𝟙_ C ≫
      (𝟙 ((𝟙_ C ⊗ Y) ⊗ 𝟙_ C) ⊗≫ 𝟙 Y) := fun u => by monoidal
  rw [key, key]
  exact h.frame _ _ _ _

/-- Replacement beside an object. -/
theorem SlotEq.whiskerLeft {X Y : C} {x y : X ⟶ Y} (h : SlotEq Ψ x y) (Z : C) :
    SlotEq Ψ (Z ◁ x) (Z ◁ y) := by
  have key : ∀ u : X ⟶ Y, Z ◁ u = (𝟙 (Z ⊗ X) ⊗≫ 𝟙 ((Z ⊗ X) ⊗ 𝟙_ C)) ≫ (Z ◁ u) ▷ 𝟙_ C ≫
      (𝟙 ((Z ⊗ Y) ⊗ 𝟙_ C) ⊗≫ 𝟙 (Z ⊗ Y)) := fun u => by monoidal
  exact (SlotEq.of_eq (key x)).trans ((h.frame _ _ _ _).trans (.of_eq (key y).symm))

/-- Both morphisms of a composite may be replaced. -/
theorem SlotEq.comp {X Y Z : C} {x x' : X ⟶ Y} {y y' : Y ⟶ Z} (h : SlotEq Ψ x x')
    (h' : SlotEq Ψ y y') : SlotEq Ψ (x ≫ y) (x' ≫ y') :=
  (h.comp_right y).trans (h'.comp_left x')

variable [BraidedCategory C]

/-- An object carried under another before its double braiding. -/
theorem braiding_conj_monodromy (Q Q' a : C) :
    (β_ Q Q').hom ▷ a ⊗≫ Q' ◁ Pivotal.monodromy Q a ⊗≫ (β_ Q Q').inv ▷ a =
      𝟙 _ ⊗≫ Q ◁ (β_ a Q').inv ⊗≫ Pivotal.monodromy Q a ▷ Q' ⊗≫ Q ◁ (β_ a Q').hom ⊗≫
        𝟙 ((Q ⊗ Q') ⊗ a) := by
  have h := BraidedCategory.braiding_naturality_left (Pivotal.monodromy Q a) Q'
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  calc (β_ Q Q').hom ▷ a ⊗≫ Q' ◁ Pivotal.monodromy Q a ⊗≫ (β_ Q Q').inv ▷ a
      = 𝟙 _ ⊗≫ Q ◁ ((β_ a Q').inv ≫ (β_ a Q').hom) ⊗≫ (β_ Q Q').hom ▷ a ⊗≫
          Q' ◁ Pivotal.monodromy Q a ⊗≫ (β_ Q Q').inv ▷ a := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ (β_ a Q').inv ⊗≫
          (((α_ Q a Q').hom ≫ Q ◁ (β_ a Q').hom ≫ (α_ Q Q' a).inv ≫ (β_ Q Q').hom ▷ a ≫
            (α_ Q' Q a).hom) ≫ Q' ◁ Pivotal.monodromy Q a) ⊗≫ (β_ Q Q').inv ▷ a := by monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ (β_ a Q').inv ⊗≫ Pivotal.monodromy Q a ▷ Q' ⊗≫ Q ◁ (β_ a Q').hom ⊗≫
          ((β_ Q Q').hom ≫ (β_ Q Q').inv) ▷ a := by
        rw [← h]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- A double braiding passes what dies beside it. -/
theorem monodromy_pass_cap {Q Q' Q₁ : C} (c : Q' ⊗ Q₁ ⟶ 𝟙_ C) (a : C) :
    𝟙 (Q ⊗ Q' ⊗ Q₁ ⊗ a) ⊗≫ Q ◁ (c ▷ a) ⊗≫ Pivotal.monodromy Q a =
      𝟙 (Q ⊗ Q' ⊗ Q₁ ⊗ a) ⊗≫ (Q ⊗ Q') ◁ (β_ a Q₁).inv ⊗≫
        ((β_ Q Q').hom ▷ a ⊗≫ Q' ◁ Pivotal.monodromy Q a ⊗≫ (β_ Q Q').inv ▷ a) ▷ Q₁ ⊗≫
          (Q ⊗ Q') ◁ (β_ a Q₁).hom ⊗≫ Q ◁ (c ▷ a) ⊗≫ 𝟙 (Q ⊗ a) := by
  have hc : c ▷ a = (β_ a (Q' ⊗ Q₁)).inv ≫ a ◁ c ≫ (ρ_ a).hom ≫ (λ_ a).inv := by
    have h := BraidedCategory.braiding_naturality_right a c
    rw [braiding_tensorUnit_right] at h
    rw [h, Iso.inv_hom_id_assoc]
  have hc' : (β_ a (Q' ⊗ Q₁)).hom ≫ c ▷ a = a ◁ c ≫ (ρ_ a).hom ≫ (λ_ a).inv := by
    rw [hc, Iso.hom_inv_id_assoc]
  rw [braiding_conj_monodromy]
  calc 𝟙 (Q ⊗ Q' ⊗ Q₁ ⊗ a) ⊗≫ Q ◁ (c ▷ a) ⊗≫ Pivotal.monodromy Q a
      = 𝟙 (Q ⊗ Q' ⊗ Q₁ ⊗ a) ⊗≫ Q ◁ (β_ a (Q' ⊗ Q₁)).inv ⊗≫
          ((Q ⊗ a) ◁ c ≫ Pivotal.monodromy Q a ▷ (𝟙_ C)) ⊗≫ 𝟙 (Q ⊗ a) := by
        rw [hc]; monoidal
    _ = 𝟙 (Q ⊗ Q' ⊗ Q₁ ⊗ a) ⊗≫ Q ◁ (β_ a (Q' ⊗ Q₁)).inv ⊗≫
          Pivotal.monodromy Q a ▷ (Q' ⊗ Q₁) ⊗≫
            Q ◁ ((β_ a (Q' ⊗ Q₁)).hom ≫ c ▷ a) ⊗≫ 𝟙 (Q ⊗ a) := by
        rw [whisker_exchange, hc']; monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
        monoidal

/-- The double braidings of two objects with a third are that of their tensor product. -/
theorem monodromy_pair (Q₂ Q₁ a : C) :
    𝟙 _ ⊗≫ Q₂ ◁ Pivotal.monodromy Q₁ a ⊗≫ Q₂ ◁ (β_ a Q₁).inv ⊗≫
        Pivotal.monodromy Q₂ a ▷ Q₁ ⊗≫ Q₂ ◁ (β_ a Q₁).hom ⊗≫ 𝟙 _ =
      Pivotal.monodromy (Q₂ ⊗ Q₁) a := by
  symm
  calc Pivotal.monodromy (Q₂ ⊗ Q₁) a
      = (α_ _ _ _).hom ≫ ((α_ Q₂ Q₁ a).inv ≫ Pivotal.monodromy (Q₂ ⊗ Q₁) a ≫
          (α_ Q₂ Q₁ a).hom) ≫ (α_ _ _ _).inv := by simp
    _ = 𝟙 _ ⊗≫ Q₂ ◁ (β_ Q₁ a).hom ⊗≫ Pivotal.monodromy Q₂ a ▷ Q₁ ⊗≫ Q₂ ◁ (β_ a Q₁).hom ⊗≫
          𝟙 _ := by rw [Pivotal.monodromy_tensor_left]; monoidal
    _ = 𝟙 _ ⊗≫ Q₂ ◁ ((β_ Q₁ a).hom ≫ ((β_ a Q₁).hom ≫ (β_ a Q₁).inv)) ⊗≫
          Pivotal.monodromy Q₂ a ▷ Q₁ ⊗≫ Q₂ ◁ (β_ a Q₁).hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, Category.comp_id]
    _ = _ := by simp only [Pivotal.monodromy]; monoidal

/-- An event: `U` does not see the variable `a`, then `a` is doubly braided with `Q`, and `c`
removes `Q` and its companion `Q'`. -/
def eventForm {X Y Q' Q : C} (U : X ⟶ Y ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C) (a : C) :
    X ⊗ a ⟶ Y ⊗ a :=
  U ▷ a ⊗≫ Y ◁ (Q' ◁ Pivotal.monodromy Q a) ⊗≫ Y ◁ (c ▷ a) ⊗≫ 𝟙 (Y ⊗ a)

/-- Events compose to an event. -/
theorem eventForm_comp {X Y Z Q' Q R' R : C} (U : X ⟶ Y ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C)
    (U' : Y ⟶ Z ⊗ (R' ⊗ R)) (c' : R' ⊗ R ⟶ 𝟙_ C) (a : C) :
    eventForm U c a ≫ eventForm U' c' a =
      eventForm (Q' := R' ⊗ Q') (Q := R ⊗ Q)
        (U ⊗≫ U' ▷ (Q' ⊗ Q) ⊗≫ (Z ⊗ R') ◁ (β_ R Q').hom ▷ Q ⊗≫
          𝟙 (Z ⊗ ((R' ⊗ Q') ⊗ (R ⊗ Q))))
        (𝟙 _ ⊗≫ R' ◁ (β_ R Q').inv ▷ Q ⊗≫ (R' ⊗ R) ◁ c ⊗≫ c') a := by
  calc eventForm U c a ≫ eventForm U' c' a
      = U ▷ a ⊗≫ Y ◁ (Q' ◁ Pivotal.monodromy Q a) ⊗≫ (Y ◁ (c ▷ a) ≫ U' ▷ ((𝟙_ C) ⊗ a)) ⊗≫
          Z ◁ (R' ◁ Pivotal.monodromy R a) ⊗≫ Z ◁ (c' ▷ a) ⊗≫ 𝟙 (Z ⊗ a) := by
        simp only [eventForm]; monoidal
    _ = U ▷ a ⊗≫ (Y ◁ (Q' ◁ Pivotal.monodromy Q a) ≫ U' ▷ (Q' ⊗ Q ⊗ a)) ⊗≫
          (Z ⊗ R') ◁ (𝟙 (R ⊗ Q' ⊗ Q ⊗ a) ⊗≫ R ◁ (c ▷ a) ⊗≫ Pivotal.monodromy R a) ⊗≫
            Z ◁ (c' ▷ a) ⊗≫ 𝟙 (Z ⊗ a) := by
        rw [whisker_exchange]; monoidal
    _ = U ▷ a ⊗≫ U' ▷ (Q' ⊗ Q ⊗ a) ⊗≫ (Z ⊗ R') ◁ (((β_ R Q').hom ≫ (β_ R Q').inv) ▷ (Q ⊗ a) ≫
            (R ⊗ Q') ◁ Pivotal.monodromy Q a) ⊗≫
          (Z ⊗ R') ◁ (𝟙 (R ⊗ Q' ⊗ Q ⊗ a) ⊗≫ (R ⊗ Q') ◁ (β_ a Q).inv ⊗≫
            ((β_ R Q').hom ▷ a ⊗≫ Q' ◁ Pivotal.monodromy R a ⊗≫ (β_ R Q').inv ▷ a) ▷ Q ⊗≫
              (R ⊗ Q') ◁ (β_ a Q).hom ⊗≫ R ◁ (c ▷ a) ⊗≫ 𝟙 (R ⊗ a)) ⊗≫
            Z ◁ (c' ▷ a) ⊗≫ 𝟙 (Z ⊗ a) := by
        rw [whisker_exchange, monodromy_pass_cap, Iso.hom_inv_id]; monoidal
    _ = U ▷ a ⊗≫ U' ▷ (Q' ⊗ Q ⊗ a) ⊗≫
          (Z ⊗ R') ◁ ((β_ R Q').hom ▷ (Q ⊗ a) ≫ ((β_ R Q').inv ▷ (Q ⊗ a) ≫
            (R ⊗ Q') ◁ (Pivotal.monodromy Q a ≫ (β_ a Q).inv)) ⊗≫
            (β_ R Q').hom ▷ (a ⊗ Q) ⊗≫ Q' ◁ Pivotal.monodromy R a ▷ Q ⊗≫
              ((β_ R Q').inv ▷ (a ⊗ Q) ≫ (R ⊗ Q') ◁ (β_ a Q).hom)) ⊗≫
          (Z ⊗ R') ◁ (R ◁ (c ▷ a)) ⊗≫ Z ◁ (c' ▷ a) ⊗≫ 𝟙 (Z ⊗ a) := by monoidal
    _ = U ▷ a ⊗≫ U' ▷ (Q' ⊗ Q ⊗ a) ⊗≫ (Z ⊗ R') ◁ (β_ R Q').hom ▷ (Q ⊗ a) ⊗≫
          (Z ⊗ R') ◁ (Q' ◁ R ◁ (Pivotal.monodromy Q a ≫ (β_ a Q).inv) ⊗≫
            ((β_ R Q').inv ≫ (β_ R Q').hom) ▷ (a ⊗ Q) ⊗≫
              Q' ◁ Pivotal.monodromy R a ▷ Q ⊗≫ Q' ◁ R ◁ (β_ a Q).hom ⊗≫
                (β_ R Q').inv ▷ (Q ⊗ a)) ⊗≫
          (Z ⊗ R') ◁ (R ◁ (c ▷ a)) ⊗≫ Z ◁ (c' ▷ a) ⊗≫ 𝟙 (Z ⊗ a) := by
        rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by
        rw [Iso.inv_hom_id, eventForm, ← monodromy_pair]; monoidal

/-- A morphism which does not see the variable is an event. -/
theorem whiskerRight_eq_eventForm {X Y : C} (g : X ⟶ Y) (a : C) :
    g ▷ a = eventForm (g ⊗≫ 𝟙 (Y ⊗ (𝟙_ C ⊗ 𝟙_ C))) (λ_ (𝟙_ C)).hom a := by
  simp only [eventForm, Pivotal.monodromy, braiding_tensorUnit_left, braiding_tensorUnit_right]
  monoidal

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A chain which ends with a positive clasp is an event. -/
theorem chain_monodromy_eq_eventForm {A : C} (f : A ⊗ s ⟶ A ⊗ s) (a : C) :
    chain η ev f (Pivotal.monodromy s' a) =
      eventForm ((ρ_ A).inv ≫ A ◁ η ⊗≫ f ▷ s' ⊗≫ 𝟙 (A ⊗ (s ⊗ s'))) ev a := by
  simp only [chain, tensorHom_def, eventForm]
  monoidal

omit [BraidedCategory C] in
/-- The clasp on a leg dies with its cap. -/
theorem cap_comp_eq {X : C} {m : (s ⊗ s') ⊗ X ⟶ (s ⊗ s') ⊗ X} (h : m ≫ ev ▷ X = ev ▷ X)
    {n k : (s ⊗ s') ⊗ X ⟶ (s ⊗ s') ⊗ X} (hnk : n ≫ m = k) : n ≫ ev ▷ X = k ≫ ev ▷ X := by
  rw [← hnk, Category.assoc, h]

/-- A negative clasp below the cap of a loop is a positive one on the other leg. -/
theorem clasp_false_cap (X : C) :
    (α_ s s' X).hom ≫ s ◁ clasp false s' X ≫ (α_ s s' X).inv ≫ ev ▷ X =
      ((β_ s s').hom ▷ X ⊗≫ s' ◁ Pivotal.monodromy s X ⊗≫ (β_ s s').inv ▷ X) ≫ ev ▷ X := by
  have h : Pivotal.monodromy (s ⊗ s') X ≫ ev ▷ X = ev ▷ X := by
    rw [← Pivotal.monodromy_naturality_left]
    simp [Pivotal.monodromy]
  rw [← Category.assoc (s ◁ clasp false s' X), ← Category.assoc]
  refine cap_comp_eq ev h ?_
  rw [← monodromy_pair, braiding_conj_monodromy]
  calc _ = 𝟙 _ ⊗≫ s ◁ (clasp false s' X ≫ clasp (!false) s' X) ⊗≫
        s ◁ (β_ X s').inv ⊗≫ Pivotal.monodromy s X ▷ s' ⊗≫ s ◁ (β_ X s').hom ⊗≫ 𝟙 _ := by
        simp only [Bool.not_false]; simp only [clasp]; monoidal
    _ = _ := by rw [clasp_comp_not]; monoidal

/-- A chain which ends with a negative clasp is an event. -/
theorem chain_clasp_false_eq_eventForm {A : C} (f : A ⊗ s ⟶ A ⊗ s) (a : C) :
    chain η ev f (clasp false s' a) =
      eventForm ((ρ_ A).inv ≫ A ◁ η ⊗≫ f ▷ s' ⊗≫ A ◁ (β_ s s').hom)
        ((β_ s s').inv ≫ ev) a := by
  calc chain η ev f (clasp false s' a)
      = ((ρ_ A).inv ≫ A ◁ η) ▷ a ⊗≫ f ▷ (s' ⊗ a) ⊗≫
          A ◁ ((α_ s s' a).hom ≫ s ◁ clasp false s' a ≫ (α_ s s' a).inv ≫ ev ▷ a) ⊗≫
            𝟙 (A ⊗ a) := by
        simp only [chain, tensorHom_def]; monoidal
    _ = _ := by rw [clasp_false_cap]; simp only [eventForm]; monoidal

variable (Ψ) in
/-- A family of morphisms in one variable which is, up to replacement, one event. -/
def IsEventFamily {X Y : C} (F : ∀ a, X ⊗ a ⟶ Y ⊗ a) : Prop :=
  ∃ (Q' Q : C) (U : X ⟶ Y ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C),
    ∀ a, SlotEq Ψ (F a) (eventForm U c a)

/-- A morphism which does not see the variable. -/
theorem isEventFamily_whiskerRight {X Y : C} (g : X ⟶ Y) :
    IsEventFamily Ψ fun a => g ▷ a :=
  ⟨_, _, _, _, fun a => .of_eq (whiskerRight_eq_eventForm g a)⟩

/-- Event families compose. -/
theorem IsEventFamily.comp {X Y Z : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} {G : ∀ a, Y ⊗ a ⟶ Z ⊗ a}
    (hF : IsEventFamily Ψ F) (hG : IsEventFamily Ψ G) :
    IsEventFamily Ψ fun a => F a ≫ G a := by
  obtain ⟨Q', Q, U, c, hF⟩ := hF
  obtain ⟨R', R, U', c', hG⟩ := hG
  exact ⟨_, _, _, _, fun a =>
    ((hF a).comp (hG a)).trans (.of_eq (eventForm_comp U c U' c' a))⟩

/-- A family equal to an event family. -/
theorem IsEventFamily.congr {X Y : C} {F G : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (h : ∀ a, F a = G a) : IsEventFamily Ψ G := by
  rwa [← funext h]

/-- An event family beside an object. -/
theorem IsEventFamily.whiskerLeft {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (Z : C) :
    IsEventFamily Ψ fun a => (α_ Z X a).hom ≫ Z ◁ F a ≫ (α_ Z Y a).inv := by
  obtain ⟨Q', Q, U, c, hF⟩ := hF
  refine ⟨Q', Q, Z ◁ U ≫ (α_ Z Y (Q' ⊗ Q)).inv, c, fun a => ?_⟩
  refine ((((hF a).whiskerLeft Z).comp_right _).comp_left _).trans (.of_eq ?_)
  simp only [eventForm]
  monoidal

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- The double braiding with the variable, and its inverse. -/
theorem isEventFamily_clasp (σ : Bool) (A : C) : IsEventFamily Ψ fun a => clasp σ A a := by
  cases σ
  · exact ⟨_, _, _, _, fun a => (hpair false A a).symm.trans (.of_eq (by
      rw [linkedPair, ← chain_assoc]; exact chain_clasp_false_eq_eventForm η ev _ a))⟩
  · exact ⟨_, _, _, _, fun a => (hpair true A a).symm.trans (.of_eq (by
      rw [linkedPair, ← chain_assoc]; exact chain_monodromy_eq_eventForm η ev _ a))⟩

/-- A family run by the leg of a loop whose other leg is linked with a ring around `P`. -/
def ringSlot {X Y : C} (f : X ⊗ s ⟶ Y ⊗ s) (P : C) : X ⊗ P ⟶ Y ⊗ P :=
  X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫
    (f ⊗ₘ chain η ev (clasp false s' s) (Pivotal.monodromy s' P)) ⊗≫
      Y ◁ (ev ▷ P ≫ (λ_ P).hom)

include hpair in
/-- **A band takes the place of a ring that it is linked with.** -/
theorem IsEventFamily.substitute {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (P : C) : SlotEq Ψ (ringSlot η ev (F s) P) (F P) := by
  obtain ⟨Q', Q, U, c, hF⟩ := hF
  set g := chain η ev (clasp false s' s) (Pivotal.monodromy s' P) with hg
  have h1 : SlotEq Ψ (ringSlot η ev (F s) P) (ringSlot η ev (eventForm U c s) P) := by
    have key : ∀ u : X ⊗ s ⟶ Y ⊗ s, ringSlot η ev u P =
        (X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ 𝟙 ((𝟙_ C ⊗ (X ⊗ s)) ⊗ (s' ⊗ P))) ≫
          (𝟙_ C ◁ u) ▷ (s' ⊗ P) ≫
            (𝟙 ((𝟙_ C ⊗ (Y ⊗ s)) ⊗ (s' ⊗ P)) ⊗≫ (Y ⊗ s) ◁ g ⊗≫
              Y ◁ (ev ▷ P ≫ (λ_ P).hom)) := fun u => by
      simp only [ringSlot, ← hg, tensorHom_def]; monoidal
    rw [key, key]
    exact (hF s).frame _ _ _ _
  have h2 : ringSlot η ev (eventForm U c s) P =
      U ▷ P ⊗≫ Y ◁ (Q' ◁ chain η ev (Pivotal.monodromy Q s) g) ⊗≫ Y ◁ (c ▷ P) ⊗≫
        𝟙 (Y ⊗ P) := by
    calc ringSlot η ev (eventForm U c s) P
        = (X ◁ ((λ_ P).inv ≫ η ▷ P) ≫ U ▷ ((s ⊗ s') ⊗ P)) ⊗≫
            Y ◁ Q' ◁ (Pivotal.monodromy Q s ▷ (s' ⊗ P)) ⊗≫
              (Y ◁ (c ▷ (s ⊗ (s' ⊗ P))) ≫ Y ◁ (𝟙_ C ◁ (s ◁ g ⊗≫ (ev ▷ P ≫ (λ_ P).hom)))) ⊗≫
                𝟙 (Y ⊗ P) := by
          simp only [ringSlot, ← hg, tensorHom_def, eventForm]; monoidal
      _ = (U ▷ P ≫ (Y ⊗ (Q' ⊗ Q)) ◁ ((λ_ P).inv ≫ η ▷ P)) ⊗≫
            Y ◁ Q' ◁ (Pivotal.monodromy Q s ▷ (s' ⊗ P)) ⊗≫
              Y ◁ ((Q' ⊗ Q) ◁ (s ◁ g ⊗≫ (ev ▷ P ≫ (λ_ P).hom)) ≫ c ▷ P) ⊗≫
                𝟙 (Y ⊗ P) := by
          rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange c, ← whisker_exchange U]
      _ = _ := by simp only [chain, tensorHom_def]; monoidal
  have h3 : SlotEq Ψ (chain η ev (Pivotal.monodromy Q s) g) (Pivotal.monodromy Q P) :=
    hpair true Q P
  have h4 : SlotEq Ψ
      (U ▷ P ⊗≫ Y ◁ (Q' ◁ chain η ev (Pivotal.monodromy Q s) g) ⊗≫ Y ◁ (c ▷ P) ⊗≫ 𝟙 (Y ⊗ P))
      (eventForm U c P) := by
    have key : ∀ u : Q ⊗ P ⟶ Q ⊗ P,
        U ▷ P ⊗≫ Y ◁ (Q' ◁ u) ⊗≫ Y ◁ (c ▷ P) ⊗≫ 𝟙 (Y ⊗ P) =
          (U ▷ P ⊗≫ 𝟙 (((Y ⊗ Q') ⊗ (Q ⊗ P)) ⊗ 𝟙_ C)) ≫ ((Y ⊗ Q') ◁ u) ▷ 𝟙_ C ≫
            (𝟙 (((Y ⊗ Q') ⊗ (Q ⊗ P)) ⊗ 𝟙_ C) ⊗≫ Y ◁ (c ▷ P) ⊗≫ 𝟙 (Y ⊗ P)) := fun u => by
      monoidal
    rw [eventForm, key, key]
    exact h3.frame _ _ _ _
  exact ((h1.trans (.of_eq h2)).trans h4).trans (hF P).symm

end FiniteTypeFoundations.LinkedRings

end
