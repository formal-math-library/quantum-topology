/-
The place of a torus removed from a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.InsertionPosition
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The place of a removed torus

For two segment twists with the segment cut open and joined again between them, a bubble, a twist
between two tori and the removal of one of them is the same cut on either side.  So a torus
removed one place further is the word of twists of neighbouring places read backwards, followed
by the removal at the place before.

## Main results

* `Position.remove_left`, `Position.remove_right`: a torus removed on either side.
* `BordismPresentation.MappingClass.removeAt_succ_eq`: removals at neighbouring places.
-/

universe w v u u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

namespace Position

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {m : y ⟶ x} {d : x ⟶ y}
  (εd : 𝟙 x ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 y) (ε : d ≫ m ⟶ 𝟙 x)

/-- A bubble on the first torus, a twist in the middle and the first torus removed. -/
theorem slide_before (s t : m ≫ d ⟶ m ≫ d) :
    𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ torusBubbleBack εd ε s ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫
        ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) =
      𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ handleBetween εd ε s t ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫
        𝟙 (d ≫ m) := by
  simp only [torusBubbleBack, handleBetween]
  calc _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫ d ◁ s ▷ (m ≫ d ≫ m) ⊗≫
        (ε ▷ (d ≫ (m ≫ d) ≫ m) ≫ 𝟙 x ◁ (d ◁ t ▷ m)) ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫ d ◁ s ▷ (m ≫ d ≫ m) ⊗≫
        (d ≫ m ≫ d) ◁ t ▷ m ⊗≫ (ε ▷ (d ≫ m) ≫ 𝟙 x ◁ ε) ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A bubble on the second torus, a twist in the middle and the second torus removed. -/
theorem slide_after (s t : m ≫ d ⟶ m ≫ d) :
    𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ (d ≫ m) ◁ torusBubble εd ε t ⊗≫ d ◁ s ▷ m ⊗≫
        (d ≫ m) ◁ ε ⊗≫ 𝟙 (d ≫ m) =
      𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ handleBetween εd ε s t ▷ m ⊗≫ (d ≫ m) ◁ ε ⊗≫
        𝟙 (d ≫ m) := by
  simp only [torusBubble, handleBetween]
  calc _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫ (d ≫ m ≫ d) ◁ t ▷ m ⊗≫
        ((d ≫ (m ≫ d) ≫ m) ◁ ε ≫ (d ◁ s ▷ m) ▷ 𝟙 x) ⊗≫ (d ≫ m) ◁ ε ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫
        d ◁ ((m ≫ d) ◁ t ≫ s ▷ (m ≫ d)) ▷ m ⊗≫
          (d ≫ m) ◁ ((d ≫ m) ◁ ε ≫ ε ▷ 𝟙 x) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange, whisker_exchange ε ε]; bicategory

/-- A torus twisted and removed before, when the handle cuts through the counit. -/
theorem remove_left {s t : m ≫ d ⟶ m ≫ d} {X : 𝟙 y ⟶ m ≫ d}
    (hst : handleBetween εd ε s t = ηd ≫ X)
    (hX : 𝟙 d ⊗≫ d ◁ X ⊗≫ ε ▷ d ⊗≫ 𝟙 d = 𝟙 d) :
    𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ torusBubbleBack εd ε s ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫
        ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) =
      𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ ηd ▷ m ⊗≫ 𝟙 (d ≫ m) := by
  rw [slide_before, hst]
  calc _ = 𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ ηd ▷ m ⊗≫
        (𝟙 d ⊗≫ d ◁ X ⊗≫ ε ▷ d ⊗≫ 𝟙 d) ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hX]; bicategory

/-- A torus twisted and removed after, when the handle cuts through the counit. -/
theorem remove_right {s t : m ≫ d ⟶ m ≫ d} {X : 𝟙 y ⟶ m ≫ d}
    (hst : handleBetween εd ε s t = ηd ≫ X)
    (hX : 𝟙 m ⊗≫ X ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m = 𝟙 m) :
    𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ (d ≫ m) ◁ torusBubble εd ε t ⊗≫ d ◁ s ▷ m ⊗≫
        (d ≫ m) ◁ ε ⊗≫ 𝟙 (d ≫ m) =
      𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ ηd ▷ m ⊗≫ 𝟙 (d ≫ m) := by
  rw [slide_after, hst]
  calc _ = 𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ ηd ▷ m ⊗≫
        d ◁ (𝟙 m ⊗≫ X ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hX]; bicategory

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

open Planar in
/-- The inverse of `A` opened on the other side. -/
theorem dehnTwistAInv_eq_torusBubbleBack (h : D.IsRibbon) :
    StandardHandle.dehnTwistAInv D =
      torusBubbleBack D.epsilonDagger D.epsilon D.dehnTwistII := by
  have e := (segmentLoopLeft_eq_right h).1
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  rw [← torusBubble_rotate D.epsilonDagger D.etaDagger D.eta D.epsilon hB.1.1 hB.2.2.1.1,
    dehnTwistII_eq, rotate_segmentLoopLeft D hR hB, ← e, ← dehnTwistII_eq]
  rfl

/-- **A torus removed before a torus**, after the inverse twists of its loop and of the tube
between the two, is one removed after it, after the inverse twists there. -/
theorem remove_torus (h : D.IsModular) :
    StandardHandle.dehnTwistAInv D ▷ torus D ≫ (joinTube D h.1).inv ≫ D.epsilon ▷ torus D ≫
        (λ_ (torus D)).hom =
      torus D ◁ StandardHandle.dehnTwistAInv D ≫ (joinTube D h.1).inv ≫ torus D ◁ D.epsilon ≫
        (ρ_ (torus D)).hom := by
  obtain ⟨h₁, h₂⟩ := handleBetween_twist h
  have hB := biadjointLaw_of_isRibbon h.1
  have hl := remove_left D.epsilonDagger D.etaDagger D.epsilon h₁ (by
    calc _ = 𝟙 D.comul ⊗≫ rightZigzag D.eta D.epsilon ⊗≫ 𝟙 D.comul := by
          simp only [rightZigzag]; bicategory
      _ = _ := by rw [hB.1.2]; bicategory)
  have hr := remove_right D.epsilonDagger D.etaDagger D.epsilon h₂ (by
    calc _ = 𝟙 D.mul ⊗≫ leftZigzag D.eta D.epsilon ⊗≫ 𝟙 D.mul := by
          simp only [leftZigzag]; bicategory
      _ = _ := by rw [hB.1.1]; bicategory)
  rw [← dehnTwistAInv_eq_torusBubbleBack h.1] at hl
  rw [show torusBubble D.epsilonDagger D.epsilon D.dehnTwistII =
    StandardHandle.dehnTwistAInv D from rfl] at hr
  rw [← aut_inv_hom, joinTube, ← map_inv, joinHom, betweenHom_hom, aut_inv_hom, segmentTwist_inv]
  refine (Eq.trans ?_ (hl.trans hr.symm)).trans ?_ <;> dsimp only [torus] <;> bicategory

end Position

open Position

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsModular)

/-- **Removals at neighbouring places** differ by inverse twists of the two tori and of the tube
between them. -/
theorem removeAt_succ : ∀ {g i : ℕ}, i ≤ g →
    (torusAt D (g + 2) (i + 1) (loopTwist h)).inv ≫
        (joinAt D (g + 2) (i + 1) (joinTube D h.1)).inv ≫ removeAt D (g + 1) i =
      (torusAt D (g + 2) (i + 2) (loopTwist h)).inv ≫
        (joinAt D (g + 2) (i + 1) (joinTube D h.1)).inv ≫ removeAt D (g + 1) (i + 1)
  | g, 0, _ => by
    simp only [← aut_inv_hom, ← map_inv]
    show StandardHandle.dehnTwistAInv D ▷ (torus D ≫ tower D g) ≫
        ((α_ (torus D) (torus D) (tower D g)).inv ≫ (joinTube D h.1).inv ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        (D.epsilon ▷ (torus D ≫ tower D g) ≫ (λ_ (torus D ≫ tower D g)).hom) =
      torus D ◁ (StandardHandle.dehnTwistAInv D ▷ tower D g) ≫
        ((α_ (torus D) (torus D) (tower D g)).inv ≫ (joinTube D h.1).inv ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        torus D ◁ (D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom)
    have e := remove_torus h
    generalize (joinTube D h.1).inv = J at e ⊢
    calc _ = 𝟙 _ ⊗≫ (StandardHandle.dehnTwistAInv D ▷ torus D ≫ J ≫ D.epsilon ▷ torus D ≫
          (λ_ (torus D)).hom) ▷ tower D g ⊗≫ 𝟙 (torus D ≫ tower D g) := by bicategory
      _ = _ := by rw [e]; bicategory
  | g + 1, i + 1, hi => by
    show torus D ◁ (torusAt D (g + 2) (i + 1) (loopTwist h)).inv ≫
        torus D ◁ (joinAt D (g + 2) (i + 1) (joinTube D h.1)).inv ≫
          torus D ◁ removeAt D (g + 1) i =
      torus D ◁ (torusAt D (g + 2) (i + 2) (loopTwist h)).inv ≫
        torus D ◁ (joinAt D (g + 2) (i + 1) (joinTube D h.1)).inv ≫
          torus D ◁ removeAt D (g + 1) (i + 1)
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, removeAt_succ (Nat.succ_le_succ_iff.1 hi),
      whiskerLeft_comp, whiskerLeft_comp]

/-- A removal one place further is the inverse of the word of twists by which neighbouring
insertions differ, followed by the removal before it. -/
theorem removeAt_succ_eq {g i : ℕ} (hi : i ≤ g) :
    removeAt D (g + 1) (i + 1) =
      ((joinAt D (g + 2) (i + 1) (joinTube D h.1))⁻¹ *
        (torusAt D (g + 2) (i + 2) (loopTwist h))⁻¹ *
          torusAt D (g + 2) (i + 1) (loopTwist h) *
            joinAt D (g + 2) (i + 1) (joinTube D h.1))⁻¹.hom ≫ removeAt D (g + 1) i := by
  simp only [mul_inv_rev, inv_inv, aut_mul_hom, aut_inv_hom, Category.assoc]
  rw [removeAt_succ h hi]
  erw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

end BordismPresentation.MappingClass
