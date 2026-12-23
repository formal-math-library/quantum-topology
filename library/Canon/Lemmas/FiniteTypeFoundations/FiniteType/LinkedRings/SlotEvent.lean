/-
A deep morphism between two linked events is deleted.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.RingPass

/-!
# A deep morphism between linked events

An object `Q` of an event form passes a morphism in which it is a variable band and is then linked
with a leg of a loop.  When `Q` is replaced by two rings, the event form becomes a family taken at
two legs, carried over what is between them.  So a part of the morphism which commutes with that
family, and which dies at the cap of the loop, may be deleted.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.inEvent`: a morphism inside an event form.
* `FiniteTypeFoundations.LinkedRings.carriedOver`: a family at two legs carried over an object.

## Main results

* `FiniteTypeFoundations.LinkedRings.inEvent_slotEq_of_comm`: the part is deleted.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X Q' Q : C}

/-- A morphism in which the object of an event form goes on. -/
def inEvent (U : X ⟶ X ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C) {A B : C} (h : Q ⊗ A ⟶ Q ⊗ B) :
    X ⊗ A ⟶ X ⊗ B :=
  U ▷ A ⊗≫ X ◁ (Q' ◁ h) ⊗≫ X ◁ (c ▷ B) ⊗≫ 𝟙 (X ⊗ B)

variable (U : X ⟶ X ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C)

/-- A morphism before the object of the event form. -/
theorem inEvent_whiskerLeft_comp {A A' B : C} (b : A ⟶ A') (h : Q ⊗ A' ⟶ Q ⊗ B) :
    inEvent U c (Q ◁ b ≫ h) = X ◁ b ≫ inEvent U c h := by
  calc _ = 𝟙 _ ⊗≫ (U ▷ A ≫ (X ⊗ Q' ⊗ Q) ◁ b) ⊗≫ X ◁ (Q' ◁ h) ⊗≫ X ◁ (c ▷ B) ⊗≫
        𝟙 (X ⊗ B) := by simp only [inEvent]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [inEvent]; monoidal

/-- A morphism after the object of the event form. -/
theorem inEvent_comp_whiskerLeft {A B B' : C} (h : Q ⊗ A ⟶ Q ⊗ B) (b : B ⟶ B') :
    inEvent U c (h ≫ Q ◁ b) = inEvent U c h ≫ X ◁ b := by
  calc _ = U ▷ A ⊗≫ X ◁ (Q' ◁ h) ⊗≫ X ◁ ((Q' ⊗ Q) ◁ b ≫ c ▷ B') ⊗≫ 𝟙 (X ⊗ B') := by
        simp only [inEvent]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [inEvent]; monoidal

/-- Replacement inside an event form. -/
theorem SlotEq.inEvent {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α} {A B : C} {h h' : Q ⊗ A ⟶ Q ⊗ B}
    (H : SlotEq Ψ h h') :
    SlotEq Ψ (LinkedRings.inEvent U c h) (LinkedRings.inEvent U c h') := by
  have key : ∀ m : Q ⊗ A ⟶ Q ⊗ B, LinkedRings.inEvent U c m =
      (U ▷ A ⊗≫ 𝟙 (((X ⊗ Q') ⊗ (Q ⊗ A)) ⊗ 𝟙_ C)) ≫ ((X ⊗ Q') ◁ m) ▷ 𝟙_ C ≫
        (𝟙 (((X ⊗ Q') ⊗ (Q ⊗ B)) ⊗ 𝟙_ C) ⊗≫ X ◁ (c ▷ B) ⊗≫ 𝟙 (X ⊗ B)) := fun m => by
    simp only [LinkedRings.inEvent]; monoidal
  rw [key, key]
  exact H.frame _ _ _ _

variable [BraidedCategory C]

/-- The linked pair with a tensor product is that with its first and then its second factor. -/
theorem monodromy_pair_right (V A B : C) :
    (α_ V A B).inv ≫ Pivotal.monodromy V A ▷ B ≫ (α_ V A B).hom ≫ V ◁ (β_ A B).hom ≫
        (α_ V B A).inv ≫ Pivotal.monodromy V B ▷ A ≫ (α_ V B A).hom ≫ V ◁ (β_ A B).inv =
      Pivotal.monodromy V (A ⊗ B) := by
  have hn : A ◁ Pivotal.monodromy V B ≫ (β_ A (V ⊗ B)).hom =
      (β_ A (V ⊗ B)).hom ≫ Pivotal.monodromy V B ▷ A :=
    BraidedCategory.braiding_naturality_right A _
  have ht : Pivotal.monodromy V (A ⊗ B) = (α_ V A B).inv ≫
      ((β_ V A).hom ▷ B ≫ ((α_ A V B).hom ≫ A ◁ Pivotal.monodromy V B ≫ (α_ A V B).inv) ≫
        (β_ A V).hom ▷ B) ≫ (α_ V A B).hom := by
    rw [← Pivotal.monodromy_tensor]; simp
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ V A).hom ▷ B ⊗≫ A ◁ Pivotal.monodromy V B ⊗≫ (β_ A V).hom ▷ B ⊗≫
        V ◁ ((β_ A B).hom ≫ (β_ A B).inv) ⊗≫ 𝟙 _ := by
        rw [ht, Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V A).hom ▷ B ⊗≫
        (A ◁ Pivotal.monodromy V B ≫ (β_ A (V ⊗ B)).hom) ⊗≫ V ◁ (β_ A B).inv := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = _ := by
        rw [hn, BraidedCategory.braiding_tensor_right_hom]
        simp only [Pivotal.monodromy]
        monoidal

variable {s s' : C}

/-- A family at two legs, the second carried over `T`. -/
def carriedOver (F : ∀ a, X ⊗ a ⟶ X ⊗ a) (T R : C) :
    X ⊗ (s ⊗ (T ⊗ (s ⊗ R))) ⟶ X ⊗ (s ⊗ (T ⊗ (s ⊗ R))) :=
  X ◁ s ◁ ((α_ T s R).inv ≫ (β_ T s).hom ▷ R ≫ (α_ s T R).hom) ⊗≫ F (s ⊗ s) ▷ (T ⊗ R) ⊗≫
    X ◁ s ◁ ((α_ s T R).inv ≫ (β_ T s).inv ▷ R ≫ (α_ T s R).hom)

/-- What the family is carried over may change. -/
theorem carriedOver_natural (F : ∀ a, X ⊗ a ⟶ X ⊗ a) {T T' : C} (τ : T ⟶ T') (R : C) :
    X ◁ s ◁ τ ▷ (s ⊗ R) ≫ carriedOver (s := s) F T' R =
      carriedOver (s := s) F T R ≫ X ◁ s ◁ τ ▷ (s ⊗ R) := by
  have h1 : τ ▷ s ≫ (β_ T' s).hom = (β_ T s).hom ≫ s ◁ τ :=
    BraidedCategory.braiding_naturality_left τ s
  have h2 : s ◁ τ ≫ (β_ T' s).inv = (β_ T s).inv ≫ τ ▷ s :=
    BraidedCategory.braiding_inv_naturality_right s τ
  calc _ = X ◁ s ◁ ((α_ T s R).inv ≫ (τ ▷ s ≫ (β_ T' s).hom) ▷ R ≫ (α_ s T' R).hom) ⊗≫
        F (s ⊗ s) ▷ (T' ⊗ R) ⊗≫
        X ◁ s ◁ ((α_ s T' R).inv ≫ (β_ T' s).inv ▷ R ≫ (α_ T' s R).hom) := by
        simp only [carriedOver]; monoidal
    _ = X ◁ s ◁ ((α_ T s R).inv ≫ (β_ T s).hom ▷ R ≫ (α_ s T R).hom) ⊗≫
        ((X ⊗ (s ⊗ s)) ◁ (τ ▷ R) ≫ F (s ⊗ s) ▷ (T' ⊗ R)) ⊗≫
        X ◁ s ◁ ((α_ s T' R).inv ≫ (β_ T' s).inv ▷ R ≫ (α_ T' s R).hom) := by
        rw [h1]; monoidal
    _ = X ◁ s ◁ ((α_ T s R).inv ≫ (β_ T s).hom ▷ R ≫ (α_ s T R).hom) ⊗≫
        F (s ⊗ s) ▷ (T ⊗ R) ⊗≫
        X ◁ s ◁ ((α_ s T R).inv ≫ (s ◁ τ ≫ (β_ T' s).inv) ▷ R ≫ (α_ T' s R).hom) := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [h2]; simp only [carriedOver]; monoidal

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {R : C}

/-- The link of `Q` with the first leg of a loop, then the cap of the loop. -/
def linkCap (Q R : C) : Q ⊗ (s ⊗ (s' ⊗ R)) ⟶ Q ⊗ R :=
  (α_ Q s (s' ⊗ R)).inv ≫ Pivotal.monodromy Q s ▷ (s' ⊗ R) ≫ (α_ Q s (s' ⊗ R)).hom ≫
    Q ◁ ((α_ s s' R).inv ≫ ev ▷ R ≫ (λ_ R).hom)

/-- The cap of a loop at the band of the first leg. -/
def bandCap (a R : C) : a ⊗ (s ⊗ (s' ⊗ R)) ⟶ a ⊗ R :=
  a ◁ ((α_ s s' R).inv ≫ ev ▷ R ≫ (λ_ R).hom)

/-- Two links of `Q` joined by a cap are the link with the two legs carried over the partner. -/
theorem link_cap_link (Q : C) :
    (α_ Q s (s' ⊗ (s ⊗ (s' ⊗ R)))).inv ≫
        Pivotal.monodromy Q s ▷ (s' ⊗ (s ⊗ (s' ⊗ R))) ≫ (α_ Q s _).hom ≫
        Q ◁ ((α_ s s' _).inv ≫ ev ▷ (s ⊗ (s' ⊗ R)) ≫ (λ_ _).hom) ≫ linkCap ev Q R =
      Q ◁ s ◁ ((α_ s' s (s' ⊗ R)).inv ≫ (β_ s' s).hom ▷ (s' ⊗ R)) ⊗≫
        Pivotal.monodromy Q (s ⊗ s) ▷ (s' ⊗ (s' ⊗ R)) ⊗≫
        Q ◁ s ◁ ((β_ s' s).inv ▷ (s' ⊗ R) ≫ (α_ s' s (s' ⊗ R)).hom) ⊗≫
        Q ◁ (ev ▷ (s ⊗ (s' ⊗ R))) ⊗≫ Q ◁ ((α_ s s' R).inv ≫ ev ▷ R ≫ (λ_ R).hom) := by
  have h1 : ev ▷ s ≫ (β_ (𝟙_ C) s).hom = (β_ (s ⊗ s') s).hom ≫ s ◁ ev :=
    BraidedCategory.braiding_naturality_left ev s
  have h2 : s ◁ ev ≫ (β_ (𝟙_ C) s).inv = (β_ (s ⊗ s') s).inv ≫ ev ▷ s :=
    BraidedCategory.braiding_inv_naturality_right s ev
  calc _ = 𝟙 _ ⊗≫ Pivotal.monodromy Q s ▷ (s' ⊗ (s ⊗ (s' ⊗ R))) ⊗≫
        Q ◁ ((ev ▷ s ≫ (β_ (𝟙_ C) s).hom) ▷ (s' ⊗ R)) ⊗≫
        Pivotal.monodromy Q s ▷ (s' ⊗ R) ⊗≫ Q ◁ (ev ▷ R) ⊗≫ 𝟙 (Q ⊗ R) := by
        simp only [linkCap, braiding_tensorUnit_left]; monoidal
    _ = 𝟙 _ ⊗≫ Pivotal.monodromy Q s ▷ (s' ⊗ (s ⊗ (s' ⊗ R))) ⊗≫
        Q ◁ (β_ (s ⊗ s') s).hom ▷ (s' ⊗ R) ⊗≫
        ((Q ⊗ s) ◁ (ev ▷ (s' ⊗ R)) ≫ Pivotal.monodromy Q s ▷ (𝟙_ C ⊗ (s' ⊗ R))) ⊗≫
        Q ◁ (ev ▷ R) ⊗≫ 𝟙 (Q ⊗ R) := by rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ Pivotal.monodromy Q s ▷ (s' ⊗ (s ⊗ (s' ⊗ R))) ⊗≫
        Q ◁ (β_ (s ⊗ s') s).hom ▷ (s' ⊗ R) ⊗≫
        Pivotal.monodromy Q s ▷ ((s ⊗ s') ⊗ (s' ⊗ R)) ⊗≫
        Q ◁ ((s ◁ ev ≫ (β_ (𝟙_ C) s).inv) ▷ (s' ⊗ R)) ⊗≫
        Q ◁ (ev ▷ R) ⊗≫ 𝟙 (Q ⊗ R) := by
        rw [whisker_exchange]; simp only [braiding_inv_tensorUnit_left]; monoidal
    _ = 𝟙 _ ⊗≫ (Pivotal.monodromy Q s ▷ (s' ⊗ s) ≫ (Q ⊗ s) ◁ (β_ s' s).hom) ▷ (s' ⊗ R) ⊗≫
        Q ◁ (β_ s s).hom ▷ (s' ⊗ (s' ⊗ R)) ⊗≫
        Pivotal.monodromy Q s ▷ (s ⊗ (s' ⊗ (s' ⊗ R))) ⊗≫
        Q ◁ (β_ s s).inv ▷ (s' ⊗ (s' ⊗ R)) ⊗≫
        Q ◁ s ◁ (β_ s' s).inv ▷ (s' ⊗ R) ⊗≫
        Q ◁ (ev ▷ (s ⊗ (s' ⊗ R))) ⊗≫ Q ◁ (ev ▷ R) ⊗≫ 𝟙 (Q ⊗ R) := by
        rw [h2, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, ← monodromy_pair_right]; monoidal

variable {η ev}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- The event form with `Q` linked to the loop, rewritten with two rings in place of `Q`. -/
theorem inEvent_slotEq_rings (F : ∀ a, X ⊗ a ⟶ X ⊗ a)
    (hF : ∀ a, SlotEq Ψ (F a) (eventForm U c a)) {A : C} (b : A ⟶ s ⊗ (s' ⊗ R))
    (W : ∀ a, a ⊗ (s ⊗ (s' ⊗ R)) ⟶ a ⊗ (s ⊗ (s' ⊗ R)))
    (hW : IsEventFamily Ψ fun a =>
      (β_ (s ⊗ (s' ⊗ R)) a).hom ≫ W a ≫ (β_ (s ⊗ (s' ⊗ R)) a).inv) :
    SlotEq Ψ (inEvent U c (Q ◁ b ≫ W Q ≫ linkCap ev Q R))
      (X ◁ (b ≫ (λ_ _).inv ≫ η ▷ _ ⊗≫ s ◁ chain η ev (clasp false s' s) (W s')) ⊗≫
        carriedOver (s := s) F s' (s' ⊗ R) ⊗≫
          X ◁ ((α_ s s' _).inv ≫ ev ▷ _ ≫ (λ_ _).hom ≫ (α_ s s' R).inv ≫ ev ▷ R ≫
            (λ_ R).hom)) := by
  set K := chain η ev (clasp false s' s) (W s')
  refine (((((ringLeg_slotEq η ev hpair W hW Q).symm.comp_right _).comp_left _).inEvent U c)).trans
    ?_
  have e1 : chain η ev (Pivotal.monodromy Q s) K =
      Q ◁ ((λ_ (s ⊗ s' ⊗ R)).inv ≫ η ▷ (s ⊗ s' ⊗ R) ⊗≫ s ◁ K) ⊗≫
        Pivotal.monodromy Q s ▷ (s' ⊗ (s ⊗ s' ⊗ R)) ⊗≫
        Q ◁ (ev ▷ (s ⊗ s' ⊗ R) ≫ (λ_ (s ⊗ s' ⊗ R)).hom) := chain_eq_cup η ev _ _
  let x : A ⟶ (s ⊗ s) ⊗ (s' ⊗ (s' ⊗ R)) :=
    b ≫ (λ_ (s ⊗ s' ⊗ R)).inv ≫ η ▷ (s ⊗ s' ⊗ R) ⊗≫ s ◁ K ⊗≫
      s ◁ (β_ s' s).hom ▷ (s' ⊗ R) ⊗≫ 𝟙 _
  let y : (s ⊗ s) ⊗ (s' ⊗ (s' ⊗ R)) ⟶ R :=
    𝟙 _ ⊗≫ s ◁ (β_ s' s).inv ▷ (s' ⊗ R) ⊗≫ ev ▷ (s ⊗ s' ⊗ R) ≫ (λ_ (s ⊗ s' ⊗ R)).hom ≫
      (α_ s s' R).inv ≫ ev ▷ R ≫ (λ_ R).hom
  have e2 : Q ◁ b ≫ chain η ev (Pivotal.monodromy Q s) K ≫ linkCap ev Q R =
      Q ◁ x ⊗≫ Pivotal.monodromy Q (s ⊗ s) ▷ (s' ⊗ (s' ⊗ R)) ⊗≫ Q ◁ y := by
    rw [e1]
    calc _ = Q ◁ (b ≫ (λ_ (s ⊗ s' ⊗ R)).inv ≫ η ▷ (s ⊗ s' ⊗ R) ⊗≫ s ◁ K) ⊗≫
          ((α_ Q s (s' ⊗ (s ⊗ s' ⊗ R))).inv ≫
            Pivotal.monodromy Q s ▷ (s' ⊗ (s ⊗ s' ⊗ R)) ≫ (α_ Q s _).hom ≫
            Q ◁ ((α_ s s' _).inv ≫ ev ▷ (s ⊗ s' ⊗ R) ≫ (λ_ _).hom) ≫ linkCap ev Q R) := by
          monoidal
      _ = _ := by rw [link_cap_link]; simp only [x, y]; monoidal
  refine (SlotEq.of_eq (congrArg (inEvent U c) e2)).trans ?_
  have e3 : inEvent U c (Q ◁ x ⊗≫ Pivotal.monodromy Q (s ⊗ s) ▷ (s' ⊗ (s' ⊗ R)) ⊗≫ Q ◁ y) =
      X ◁ x ⊗≫ eventForm U c (s ⊗ s) ▷ (s' ⊗ (s' ⊗ R)) ⊗≫ X ◁ y := by
    have e : Q ◁ x ⊗≫ Pivotal.monodromy Q (s ⊗ s) ▷ (s' ⊗ (s' ⊗ R)) ⊗≫ Q ◁ y =
        Q ◁ x ≫ ((α_ Q _ _).inv ≫ Pivotal.monodromy Q (s ⊗ s) ▷ (s' ⊗ (s' ⊗ R)) ≫
          (α_ Q _ _).hom) ≫ Q ◁ y := by monoidal
    rw [e, inEvent_whiskerLeft_comp, inEvent_comp_whiskerLeft]
    simp only [inEvent, eventForm]
    monoidal
  have e4 : ∀ u : X ⊗ (s ⊗ s) ⟶ X ⊗ (s ⊗ s),
      X ◁ x ⊗≫ u ▷ (s' ⊗ (s' ⊗ R)) ⊗≫ X ◁ y =
      (X ◁ x ⊗≫ 𝟙 ((𝟙_ C ⊗ (X ⊗ (s ⊗ s))) ⊗ (s' ⊗ (s' ⊗ R)))) ≫
        (𝟙_ C ◁ u) ▷ (s' ⊗ (s' ⊗ R)) ≫
        (𝟙 ((𝟙_ C ⊗ (X ⊗ (s ⊗ s))) ⊗ (s' ⊗ (s' ⊗ R))) ⊗≫ X ◁ y) := fun u => by monoidal
  refine (SlotEq.of_eq (e3.trans (e4 _))).trans ((((hF (s ⊗ s)).symm).frame _ _ _ _).trans
    (.of_eq ((e4 _).symm.trans ?_)))
  simp only [carriedOver, x, y]
  monoidal

include hpair in
/-- **A part which commutes with the family and dies at the cap is deleted.** -/
theorem inEvent_slotEq_of_comm (F : ∀ a, X ⊗ a ⟶ X ⊗ a)
    (hF : ∀ a, SlotEq Ψ (F a) (eventForm U c a)) {A : C} (b : A ⟶ s ⊗ (s' ⊗ R))
    (W E : ∀ a, a ⊗ (s ⊗ (s' ⊗ R)) ⟶ a ⊗ (s ⊗ (s' ⊗ R)))
    (hW : IsEventFamily Ψ fun a =>
      (β_ (s ⊗ (s' ⊗ R)) a).hom ≫ W a ≫ (β_ (s ⊗ (s' ⊗ R)) a).inv)
    (hWE : IsEventFamily Ψ fun a =>
      (β_ (s ⊗ (s' ⊗ R)) a).hom ≫ (W a ≫ E a) ≫ (β_ (s ⊗ (s' ⊗ R)) a).inv)
    (hE : E s' ≫ bandCap ev s' R = bandCap ev s' R)
    (hcomm : SlotEq Ψ
      (X ◁ s ◁ (𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ R))) ⊗≫ (s' ⊗ s) ◁ E s' ⊗≫
          𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ R)))) ≫
        carriedOver (s := s) F (s' ⊗ (s ⊗ s')) (s' ⊗ R))
      (carriedOver (s := s) F (s' ⊗ (s ⊗ s')) (s' ⊗ R) ≫
        X ◁ s ◁ (𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ R))) ⊗≫ (s' ⊗ s) ◁ E s' ⊗≫
          𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ (s' ⊗ R)))))) :
    SlotEq Ψ (inEvent U c (Q ◁ b ≫ (W Q ≫ E Q) ≫ linkCap ev Q R))
      (inEvent U c (Q ◁ b ≫ W Q ≫ linkCap ev Q R)) := by
  refine (inEvent_slotEq_rings U c hpair F hF b _ hWE).trans (SlotEq.trans ?_
    (inEvent_slotEq_rings U c hpair F hF b _ hW).symm)
  let τ : s' ⊗ (s ⊗ s') ⟶ s' := s' ◁ ev ≫ (ρ_ s').hom
  -- what is before the part and what is after it
  let pre : X ⊗ A ⟶ X ⊗ (s ⊗ ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ s' ⊗ R))) :=
    X ◁ (b ≫ (λ_ (s ⊗ s' ⊗ R)).inv ≫ η ▷ (s ⊗ s' ⊗ R) ⊗≫
      s ◁ (s' ◁ ((λ_ (s ⊗ s' ⊗ R)).inv ≫ η ▷ (s ⊗ s' ⊗ R)) ⊗≫
        clasp false s' s ▷ (s' ⊗ (s ⊗ s' ⊗ R)) ⊗≫ (s' ⊗ s) ◁ W s' ⊗≫
          𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ s' ⊗ R))))
  let post : X ⊗ (s ⊗ ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ s' ⊗ R))) ⟶ X ⊗ R :=
    X ◁ s ◁ τ ▷ (s ⊗ s' ⊗ R) ⊗≫
      X ◁ ((α_ s s' _).inv ≫ ev ▷ _ ≫ (λ_ _).hom ≫ (α_ s s' R).inv ≫ ev ▷ R ≫ (λ_ R).hom)
  let mid : (a : C) → (a ⊗ (s ⊗ s' ⊗ R) ⟶ a ⊗ (s ⊗ s' ⊗ R)) →
      (X ⊗ (s ⊗ ((s' ⊗ (s ⊗ a)) ⊗ (s ⊗ s' ⊗ R))) ⟶
      X ⊗ (s ⊗ ((s' ⊗ (s ⊗ a)) ⊗ (s ⊗ s' ⊗ R)))) := fun a e =>
    X ◁ s ◁ (𝟙 ((s' ⊗ (s ⊗ a)) ⊗ (s ⊗ s' ⊗ R)) ⊗≫ (s' ⊗ s) ◁ e ⊗≫ 𝟙 ((s' ⊗ (s ⊗ a)) ⊗ (s ⊗ s' ⊗ R)))
  let D := carriedOver (s := s) F (s' ⊗ (s ⊗ s')) (s' ⊗ R)
  have main : ∀ e : s' ⊗ (s ⊗ s' ⊗ R) ⟶ s' ⊗ (s ⊗ s' ⊗ R),
      X ◁ (b ≫ (λ_ _).inv ≫ η ▷ _ ⊗≫ s ◁ chain η ev (clasp false s' s) (W s' ≫ e)) ⊗≫
        carriedOver (s := s) F s' (s' ⊗ R) ⊗≫
          X ◁ ((α_ s s' _).inv ≫ ev ▷ _ ≫ (λ_ _).hom ≫ (α_ s s' R).inv ≫ ev ▷ R ≫
            (λ_ R).hom) = pre ≫ (mid s' e ≫ D) ≫ post := fun e => by
    have hn := carriedOver_natural (s := s) F τ (s' ⊗ R)
    calc _ = pre ≫ mid s' e ≫ X ◁ s ◁ τ ▷ (s ⊗ (s' ⊗ R)) ≫
          carriedOver (s := s) F s' (s' ⊗ R) ⊗≫
          X ◁ ((α_ s s' _).inv ≫ ev ▷ _ ≫ (λ_ _).hom ≫ (α_ s s' R).inv ≫ ev ▷ R ≫
            (λ_ R).hom) := by
          simp only [pre, mid, τ, chain, MonoidalCategory.tensorHom_def]; monoidal
      _ = pre ≫ mid s' e ≫ (X ◁ s ◁ τ ▷ (s ⊗ (s' ⊗ R)) ≫
          carriedOver (s := s) F s' (s' ⊗ R)) ⊗≫
          X ◁ ((α_ s s' _).inv ≫ ev ▷ _ ≫ (λ_ _).hom ≫ (α_ s s' R).inv ≫ ev ▷ R ≫
            (λ_ R).hom) := by monoidal
      _ = _ := by rw [hn]; simp only [post, D]; monoidal
  have dies : mid s' (E s') ≫ post = post := by
    have hpost : post =
        X ◁ s ◁ (𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ s' ⊗ R)) ⊗≫ (s' ⊗ s) ◁ bandCap ev s' R) ⊗≫
        X ◁ s ◁ τ ▷ R ⊗≫ X ◁ (ev ▷ R) ⊗≫ 𝟙 (X ⊗ R) := by
      calc post = 𝟙 _ ⊗≫ X ◁ s ◁ τ ▷ (s ⊗ s' ⊗ R) ⊗≫
          X ◁ (ev ▷ (s ⊗ s' ⊗ R) ≫ 𝟙_ C ◁ ((α_ s s' R).inv ≫
            ev ▷ R ≫ (λ_ R).hom)) ⊗≫ 𝟙 (X ⊗ R) := by
            simp only [post]; monoidal
        _ = 𝟙 _ ⊗≫ X ◁ s ◁ (τ ▷ (s ⊗ s' ⊗ R) ≫ s' ◁ ((α_ s s' R).inv ≫ ev ▷ R ≫ (λ_ R).hom)) ⊗≫
            X ◁ (ev ▷ R) ⊗≫ 𝟙 (X ⊗ R) := by
            rw [← whisker_exchange]; monoidal
        _ = _ := by
            rw [← whisker_exchange]; simp only [bandCap]; monoidal
    rw [hpost]
    calc _ = X ◁ s ◁ (𝟙 ((s' ⊗ (s ⊗ s')) ⊗ (s ⊗ s' ⊗ R)) ⊗≫ (s' ⊗ s) ◁ (E s' ≫ bandCap ev s' R)) ⊗≫
          X ◁ s ◁ τ ▷ R ⊗≫ X ◁ (ev ▷ R) ⊗≫ 𝟙 (X ⊗ R) := by
          simp only [mid]; monoidal
      _ = _ := by rw [hE]
  have hid : mid s' (𝟙 _) = 𝟙 _ := by simp only [mid]; monoidal
  have r1 := main (E s')
  have r2 := main (𝟙 _)
  rw [Category.comp_id, hid, Category.id_comp] at r2
  refine (SlotEq.of_eq r1).trans ((((hcomm.comp_right post).comp_left pre).trans
    (.of_eq ?_)).trans (.of_eq r2.symm))
  show pre ≫ (D ≫ mid s' (E s')) ≫ post = _
  rw [Category.assoc, dies]

end FiniteTypeFoundations.LinkedRings

end
