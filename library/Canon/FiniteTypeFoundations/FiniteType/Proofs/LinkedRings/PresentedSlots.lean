/-
The classes presented by morphisms do not see framed rings in slots.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BlowDown.Slot
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.RingTranspose
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Ribbon
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Rebracket
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing

/-!
# Presented classes in slots

A morphism of the ribbon category presents the classes which its words present.  A circle
twisted with a cable may be put in or left out, so for the presented classes, exactly and hence up
to `Y_k`-equivalence, every framed ring is a twist of what it surrounds.

## Main definitions

* `FiniteTypeFoundations.presentedUpTo`: the presented classes up to `Y_k`-equivalence.

## Main results

* `FiniteTypeFoundations.presentsHom_ring`: framed rings are twists.
* `FiniteTypeFoundations.presentedUpTo_ring`: framed rings are twists up to `Y_k`-equivalence.
* `FiniteTypeFoundations.presentsHom_linkedPair`: two linked rings are a clasp.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings (SlotEq closeLoop twistSign clasp)

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} {v u : List Bool}

/-- A morphism presents a class when a word of it does. -/
def PresentsHom (φ : ofList v ⟶ ofList u) (x : CobordismClass g f) : Prop :=
  ∃ (W : List (Slab RibbonCat.sig)) (h : IsPath v W u), ofWord W h = φ ∧ PresentsWord v u W x

/-- The classes presented by a morphism, up to `Y_k`-equivalence. -/
def presentedUpTo (g f k : ℕ) (φ : ofList v ⟶ ofList u) : Set (CobordismClass g f) :=
  {a | ∃ b, PresentsHom φ b ∧ YkEquivalent k a b}

/-- Every morphism is that of a word. -/
theorem exists_ofWord_eq (φ : ofList v ⟶ ofList u) :
    ∃ (W : List (Slab RibbonCat.sig)) (h : IsPath v W u), ofWord W h = φ := by
  induction φ using MonoidalQuotient.hom_induction with | _ a =>
  induction a using Autonomous.WordCat.hom_induction with | _ b =>
  exact ⟨b.1, b.2, rfl⟩

/-- A tangle of the class of a morphism with standard ends presents a class of the morphism. -/
theorem presentsHom_of_isClassOf {c : ℕ} {S : FramedTangleB (g + f) c} {x : CobordismClass g f}
    {φ : ofList v ⟶ ofList u} (hx : IsPresentedClass S x)
    (hS : (FramedHom.stacking.real φ).IsClassOf S) {t b : NonAssocWord Bool}
    (ht : boundarySigns t = u) (hb : boundarySigns b = v) : PresentsHom φ x := by
  obtain ⟨W, h, rfl⟩ := exists_ofWord_eq φ
  subst ht hb
  obtain ⟨n, D₀, hW, rfl, rfl⟩ := exists_slabWord_eq (t := t) (b := b) h
  rw [FramedHom.Stacking.real_ofWord] at hS
  obtain ⟨D, hl, htop, hbot, hD⟩ := QTangleDecomposition.exists_presents_of_isClassOf D₀
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))) hW rfl rfl hS
  obtain ⟨B, M, hB, hM, hx'⟩ := id hx
  have hword : D.slabWord = W := by
    rw [← hW, QTangleDecomposition.slabWord, QTangleDecomposition.slabWord, hl]
  exact ⟨W, h, rfl, c, S, D, hB.hasStandardEnds, hD, hx, congrArg boundarySigns hbot,
    hword ▸ h, h, ofWord_congr hword _ _⟩

/-- A presented class has a tangle of the class of the morphism. -/
theorem PresentsHom.exists_isClassOf {φ : ofList v ⟶ ofList u} {x : CobordismClass g f}
    (h : PresentsHom φ x) :
    ∃ (c : ℕ) (S : FramedTangleB (g + f) c) (t b : NonAssocWord Bool),
      boundarySigns t = u ∧ boundarySigns b = v ∧
        (FramedHom.stacking.real φ).IsClassOf S ∧ IsPresentedClass S x := by
  obtain ⟨W, h, rfl, c, S, D, -, hP, hx, rfl, hD, hW, he⟩ := h
  obtain rfl : boundarySigns D.top = u := isPath_target_eq D.isPath_slabWord hD
  refine ⟨c, S, D.top, D.bottom, rfl, rfl, ?_, hx⟩
  rw [← he, FramedHom.Stacking.real_ofWord]
  exact hP.isClassOf_slabWord

/-- **A twisted circle in a slot may be put in or left out.** -/
theorem presentsHom_twistedCircle_iff {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {w p : List Bool}
    (L : ofList v ⟶ ofList w ⊗ ofList p) (U : ofList w ⊗ ofList p ⟶ ofList u)
    (x : CobordismClass g f) :
    PresentsHom (L ≫ twistedCircle ε w ▷ ofList p ≫ U) x ↔ PresentsHom (L ≫ U) x := by
  constructor <;> intro h <;> obtain ⟨c, S, t, b, ht, hb, hS, hx⟩ := h.exists_isClassOf
  · obtain ⟨c', S', hS', hx'⟩ :=
      BlowDown.exists_withoutCircle_isPresentedClass hε L U hx hS
    exact presentsHom_of_isClassOf hx' hS' ht hb
  · obtain ⟨S', hS', hx'⟩ := BlowDown.exists_withCircle_isPresentedClass hε L U hx hS
    exact presentsHom_of_isClassOf hx' hS' ht hb

variable {k : ℕ}

/-- A twisted circle beside other strands on either side does nothing. -/
theorem presentsHom_circle (e : Bool) (X : RibbonCat) :
    SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      (closeLoop (cup false) (cap' false) (twistSign twist e (X ⊗ pt false))) (𝟙 X) := by
  intro L R a b
  set ε : ℤ := if e then 1 else -1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by cases e <;> simp [hεdef]
  have hc : closeLoop (cup false) (cap' false) (twistSign twist e (X ⊗ pt false)) =
      twistedCircle ε X := by
    cases e <;> simp [closeLoop, twistedCircle, monoidalComp, twistSign, twistWordAut, hεdef]
    · erw [zpow_neg_one]; rfl
    · erw [zpow_one]; rfl
  rw [hc]
  let a' : ofList v ⟶ X ⊗ (L ⊗ R) := a ≫ (β_ L X).hom ▷ R ≫ (α_ X L R).hom
  let b' : X ⊗ (L ⊗ R) ⟶ ofList u := (α_ X L R).inv ≫ (β_ L X).inv ▷ R ≫ b
  have key : ∀ y : X ⟶ X, a ≫ (L ◁ y) ▷ R ≫ b = a' ≫ y ▷ (L ⊗ R) ≫ b' := fun y => by
    simp [a', b', ← comp_whiskerRight_assoc]
  refine (congrArg (fun φ => {x | PresentsHom φ x}) (key _)).trans
    (Eq.trans ?_ (congrArg (fun φ => {x | PresentsHom φ x}) (key _)).symm)
  simp only [id_whiskerRight, Category.id_comp]
  exact Set.ext fun c =>
    presentsHom_twistedCircle_iff hε (w := X) (p := (L ⊗ R : RibbonCat)) a' b' c

/-- The twists are compatible with duals. -/
theorem twistSign_rightDual (e : Bool) (X : RibbonCat) :
    twistSign twist e (Xᘁ) ▷ X ≫ ε_ X (Xᘁ) = Xᘁ ◁ twistSign twist e X ≫ ε_ X (Xᘁ) := by
  have h : ((twistApp (Xᘁ)) ▷ X ≫ ε_ X (Xᘁ) : Xᘁ ⊗ X ⟶ _) = Xᘁ ◁ twistApp X ≫ ε_ X (Xᘁ) := by
    rw [← rightAdjointMate_twistApp]
    exact rightAdjointMate_comp_evaluation _
  have key : ∀ {P Q Z : RibbonCat} {p pi : P ⟶ P} {q qi : Q ⟶ Q} {c : P ⊗ Q ⟶ Z},
      pi ≫ p = 𝟙 P → qi ≫ q = 𝟙 Q → p ▷ Q ≫ c = P ◁ q ≫ c → pi ▷ Q ≫ c = P ◁ qi ≫ c := by
    intro P Q Z p pi q qi c hp hq hc
    calc pi ▷ Q ≫ c = pi ▷ Q ≫ P ◁ qi ≫ P ◁ q ≫ c := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hq]; simp
      _ = (pi ▷ Q ≫ P ◁ qi) ≫ p ▷ Q ≫ c := by rw [hc]; simp
      _ = P ◁ qi ≫ c := by
          rw [← whisker_exchange, Category.assoc, ← comp_whiskerRight_assoc, hp]
          simp
  cases e
  · exact key (p := twistApp (Xᘁ)) (q := twistApp X) (twist.inv_hom_id_app (Xᘁ))
      (twist.inv_hom_id_app X) h
  · exact h

/-- **Framed rings are twists of what they surround.** -/
theorem presentsHom_ring (e σ : Bool) (X : RibbonCat) :
    SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      (closeLoop (cup false) (cap' false)
        (clasp σ X (pt false) ≫ X ◁ twistSign twist e (pt false))) (twistSign twist (!e) X) :=
  LinkedRings.ring_of_ring_self twistSign_rightDual (fun e X => by
    have h : clasp e X (pt false) ≫ X ◁ twistSign twist e (pt false) =
        twistSign twist e (X ⊗ pt false) ≫ twistSign twist (!e) X ▷ pt false := by
      rw [LinkedRings.twistSign_tensor twistApp_tensor e, Category.assoc, ← tensorHom_id,
        tensorHom_comp_tensorHom, LinkedRings.twistSign_comp_not, Category.comp_id,
        id_tensorHom]
    rw [h, LinkedRings.closeLoop_comp_whiskerRight]
    exact ((presentsHom_circle e X).comp_right _).trans (.of_eq (Category.id_comp _))) e σ X

/-- Framed rings are twists up to `Y_k`-equivalence. -/
theorem presentedUpTo_ring (e σ : Bool) (X : RibbonCat) :
    SlotEq (presentedUpTo g f k (v := v) (u := u))
      (closeLoop (cup false) (cap' false)
        (clasp σ X (pt false) ≫ X ◁ twistSign twist e (pt false))) (twistSign twist (!e) X) :=
  fun L R a b => congrArg (fun s => {x | ∃ y, y ∈ s ∧ YkEquivalent k x y})
    (presentsHom_ring e σ X L R a b)

/-- Rings closed by the cup and cap of the other orientation are twists as well. -/
theorem presentsHom_ring_true (e σ : Bool) (X : RibbonCat) :
    SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      (closeLoop (cup true) (cap' true)
        (clasp σ X (pt true) ≫ X ◁ twistSign twist e (pt true))) (twistSign twist (!e) X) := by
  cases σ
  · change SlotEq _ (closeLoop (cup' false) (cap false)
      (clasp false X (pt (!false)) ≫ X ◁ twistSign twist e (pt (!false)))) _
    rw [← LinkedRings.closeLoop_flip false e X]
    exact presentsHom_ring e true X
  · rw [LinkedRings.closeLoop_flip true e X]
    exact presentsHom_ring e false X

/-- **Two linked rings are a clasp of what they surround**, for the presented classes. -/
theorem presentsHom_linkedPair' (σ : Bool) (B E : RibbonCat) :
    SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      (LinkedRings.linkedPair (cup true) (cap' true) σ B E) (clasp σ B E) :=
  LinkedRings.linkedPair_slotEq _ _ (θ := twist) twistApp_tensor
    (LinkedRings.cup_comp_twistSign true) (fun e τ X => presentsHom_ring_true e τ X) σ B E

/-- Two linked rings are a clasp of what they surround, for the presented Lagrangian classes
without bottom genus. -/
theorem presentsHom_linkedPair (n : ℕ) (σ : Bool) (B E : RibbonCat) :
    SlotEq (fun φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n) =>
        {c : LagrangianClass n 0 | PresentsHom φ c.1})
      (LinkedRings.linkedPair (cup true) (cap' true) σ B E) (clasp σ B E) :=
  fun L R a b => congrArg
    (Set.preimage (Subtype.val : LagrangianClass n 0 → CobordismClass n 0))
    (presentsHom_linkedPair' σ B E L R a b)

end FiniteTypeFoundations

end
