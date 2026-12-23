/-
The position of an inserted handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PositionHandle
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ReopenedSegment
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearLeft
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SegmentSides
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The position of an inserted handle

The handle between two segment twists is the segment twist of their bubble.  In a modular object
two opposite segment twists have the segment cut open and joined again between them, so the loop
of a torus is invertible and a handle inserted after a torus is one inserted before it, followed
by twists of the two tori and of the tube between them.

## Main definitions

* `BordismPresentation.MappingClass.Position.loopTwist`: the twist `A` as an automorphism of the
  torus.

## Main results

* `Position.hole_segment`, `Position.handleBetween_segment`: handles between segment twists.
* `Position.insert_torus`: **the position of an inserted handle**.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass.Position

open Planar

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b b₁ b₂ : B} {m : b ⟶ a} {d : a ⟶ b}
  (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)

/-- A rotated cell between the holes next to `m` is the cell between the holes next to `d`,
bent. -/
theorem hole_rotate (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv) (X : m ≫ d ⟶ m ≫ d) :
    𝟙 m ⊗≫ m ◁ εd ⊗≫ rotate εd ηd η ε X ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m =
      𝟙 m ⊗≫ m ◁ εd ⊗≫ m ◁ (𝟙 d ⊗≫ εd ▷ d ⊗≫ d ◁ X ⊗≫ ε ▷ d ⊗≫ 𝟙 d) ▷ m ⊗≫ ηd ▷ m ⊗≫
        𝟙 m := by
  simp only [rotate]
  calc _ = 𝟙 m ⊗≫ m ◁ εd ⊗≫ (m ≫ d) ◁ η ▷ m ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ (d ≫ m) ⊗≫
        (m ≫ d) ◁ X ▷ (m ≫ d ≫ m) ⊗≫ m ◁ ε ▷ (d ≫ m ≫ d ≫ m) ⊗≫
          (ηd ▷ (m ≫ d ≫ m) ≫ 𝟙 b ◁ (m ◁ ε)) ⊗≫ 𝟙 m := by bicategory
    _ = 𝟙 m ⊗≫ m ◁ εd ⊗≫ (m ≫ d) ◁ η ▷ m ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ (d ≫ m) ⊗≫
        (m ≫ d) ◁ X ▷ (m ≫ d ≫ m) ⊗≫
          m ◁ (ε ▷ (d ≫ m ≫ d ≫ m) ≫ 𝟙 a ◁ (d ◁ (m ◁ ε))) ⊗≫ ηd ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 m ⊗≫ m ◁ εd ⊗≫ (m ≫ d) ◁ η ▷ m ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ (d ≫ m) ⊗≫
        (m ≫ d) ◁ (X ▷ (m ≫ d ≫ m) ≫ (m ≫ d) ◁ (m ◁ ε)) ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 m ⊗≫ m ◁ εd ⊗≫ (m ≫ d) ◁ η ▷ m ⊗≫
        (m ≫ d) ◁ (m ◁ (εd ▷ (d ≫ m) ≫ (d ≫ m) ◁ ε)) ⊗≫ (m ≫ d) ◁ X ▷ m ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 m ⊗≫ m ◁ εd ⊗≫ (m ≫ d) ◁ leftZigzag η ε ⊗≫
        (m ≫ d ≫ m) ◁ εd ⊗≫ (m ≫ d) ◁ X ▷ m ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = 𝟙 m ⊗≫ m ◁ (εd ▷ 𝟙 a ≫ (d ≫ m) ◁ εd) ⊗≫ (m ≫ d) ◁ X ▷ m ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m ⊗≫ 𝟙 m := by
        rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The bubble of a rotated cell is the bubble of the cell opened on the other side. -/
theorem torusBubble_rotate (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (hd' : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv) (X : m ≫ d ⟶ m ≫ d) :
    torusBubble εd ε (rotate εd ηd η ε X) = torusBubbleBack εd ε X := by
  simp only [torusBubble, torusBubbleBack, rotate]
  calc _ = 𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ ((m ≫ d) ◁ η ▷ m ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ (d ≫ m) ⊗≫
        (m ≫ d) ◁ X ▷ (m ≫ d ≫ m) ⊗≫ m ◁ ε ▷ (d ≫ m ≫ d ≫ m) ⊗≫
          (ηd ▷ (m ≫ d ≫ m) ≫ 𝟙 b ◁ (m ◁ ε))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ ((m ≫ d) ◁ η ▷ m ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ (d ≫ m) ⊗≫
        (m ≫ d) ◁ X ▷ (m ≫ d ≫ m) ⊗≫
          m ◁ (ε ▷ (d ≫ m ≫ d ≫ m) ≫ 𝟙 a ◁ (d ◁ (m ◁ ε))) ⊗≫ ηd ▷ m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ ((m ≫ d) ◁ η ▷ m ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ (d ≫ m) ⊗≫
        (m ≫ d) ◁ (X ▷ (m ≫ d ≫ m) ≫ (m ≫ d) ◁ (m ◁ ε)) ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ ((m ≫ d) ◁ η ▷ m ⊗≫
        (m ≫ d) ◁ (m ◁ (εd ▷ (d ≫ m) ≫ (d ≫ m) ◁ ε)) ⊗≫ (m ≫ d) ◁ X ▷ m ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ ((m ≫ d) ◁ leftZigzag η ε ⊗≫
        (m ≫ d ≫ m) ◁ εd ⊗≫ (m ≫ d) ◁ X ▷ m ⊗≫
          m ◁ ε ▷ (d ≫ m) ⊗≫ ηd ▷ m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ (εd ▷ (d ≫ m) ≫ (d ≫ m) ◁ (𝟙 (d ≫ m) ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ X ▷ m ⊗≫
        ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m))) ⊗≫ d ◁ ηd ▷ m ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (d ≫ m) ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ X ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m)) ⊗≫
        leftZigzag εd ηd ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [hd']; bicategory

/-- A cell of `d` whose bend is a loop before `m` is the loop after `d`. -/
theorem eq_outLoop_of_bend (hd' : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv) (Z : d ⟶ d)
    (P : 𝟙 b ⟶ 𝟙 b) (e : 𝟙 m ⊗≫ m ◁ εd ⊗≫ m ◁ Z ▷ m ⊗≫ ηd ▷ m ⊗≫ 𝟙 m = inLoop P m) :
    Z = outLoop d P := by
  have e' : 𝟙 d ⊗≫ εd ▷ d ⊗≫ d ◁ (𝟙 m ⊗≫ m ◁ εd ⊗≫ m ◁ Z ▷ m ⊗≫ ηd ▷ m ⊗≫ 𝟙 m) ▷ d ⊗≫
      d ◁ ηd ⊗≫ 𝟙 d = Z := by
    calc _ = 𝟙 d ⊗≫ (εd ▷ 𝟙 a ≫ (d ≫ m) ◁ εd) ▷ d ⊗≫ (d ≫ m) ◁ Z ▷ (m ≫ d) ⊗≫
          d ◁ (ηd ▷ (m ≫ d) ≫ 𝟙 b ◁ ηd) ⊗≫ 𝟙 d := by bicategory
      _ = 𝟙 d ⊗≫ εd ▷ d ⊗≫ εd ▷ (d ≫ m ≫ d) ⊗≫ (d ≫ m) ◁ (Z ▷ (m ≫ d) ≫ d ◁ ηd) ⊗≫
          d ◁ ηd ⊗≫ 𝟙 d := by
          rw [← whisker_exchange, ← whisker_exchange]; bicategory
      _ = 𝟙 d ⊗≫ εd ▷ d ⊗≫ (εd ▷ (d ≫ m ≫ d) ≫ (d ≫ m) ◁ (d ◁ ηd)) ⊗≫
          (d ≫ m) ◁ Z ⊗≫ d ◁ ηd ⊗≫ 𝟙 d := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 d ⊗≫ leftZigzag εd ηd ⊗≫ (εd ▷ d ≫ (d ≫ m) ◁ Z) ⊗≫ d ◁ ηd ⊗≫ 𝟙 d := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = 𝟙 d ⊗≫ leftZigzag εd ηd ⊗≫ Z ⊗≫ leftZigzag εd ηd ⊗≫ 𝟙 d := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [hd']; bicategory
  rw [← e', e]
  calc _ = 𝟙 d ⊗≫ εd ▷ d ⊗≫ d ◁ (inLoop P (m ≫ d) ≫ ηd) ⊗≫ 𝟙 d := by
        simp only [inLoop]; bicategory
    _ = 𝟙 d ⊗≫ leftZigzag εd ηd ⊗≫ outLoop d P ⊗≫ 𝟙 d := by
        rw [inLoop_natural, ← outLoop_one]; simp only [leftZigzag, outLoop]; bicategory
    _ = _ := by rw [hd']; bicategory

/-- A handle between a loop in seams and a cell which slides past the associator is the loop of
the bubble in the seams. -/
theorem handleBetween_seam (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv) {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂}
    {n : b₂ ⟶ b} (u : 𝟙 b ⟶ d₁ ≫ m₁) (c : d₁ ≫ m₁ ⟶ 𝟙 b) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)
    (e : 𝟙 b₁ ⟶ 𝟙 b₁) {X : m ≫ d ⟶ m ≫ d} {X' : m₁ ≫ d₁ ⟶ m₁ ≫ d₁}
    (hX : 𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d) =
      𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ openSeam ηd u α.hom ⊗≫ X' ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ closeSeam η c α.inv ⊗≫ 𝟙 (m₁ ≫ m ≫ d)) :
    handleBetween εd ε (openSeam ηd u α.hom ≫ d₁ ◁ inLoop e (a₀ ≫ n) ≫ closeSeam η c α.inv) X =
      openSeam ηd u α.hom ≫
        (𝟙 d₁ ⊗≫ u ▷ d₁ ⊗≫ d₁ ◁ (inLoop e (m₁ ≫ d₁) ≫ X') ⊗≫ c ▷ d₁ ⊗≫ 𝟙 d₁) ▷ (a₀ ≫ n) ≫
          closeSeam η c α.inv := by
  have ho := openSeam_whiskerRight εd ηd hd u α.hom
  have hc := closeSeam_whiskerRight η ε h c α.inv
  generalize openSeam ηd u α.hom = FI at ho hX
  generalize closeSeam η c α.inv = F at hc hX
  simp only [handleBetween]
  calc _ = 𝟙 _ ⊗≫ (𝟙 m ⊗≫ m ◁ εd ⊗≫ FI ▷ m ⊗≫ 𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m)) ▷ d ⊗≫
        d₁ ◁ inLoop e (a₀ ≫ n) ▷ (m ≫ d) ⊗≫ (F ▷ (m ≫ d) ≫ (m ≫ d) ◁ X) ⊗≫
          m ◁ ε ▷ d ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 m ⊗≫ u ▷ m ⊗≫ d₁ ◁ α.hom ⊗≫ 𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m)) ▷ d ⊗≫
        d₁ ◁ inLoop e (a₀ ≫ n) ▷ (m ≫ d) ⊗≫ (d₁ ≫ a₀ ≫ n) ◁ X ⊗≫
          (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ F ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ▷ d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ho]; bicategory
    _ = 𝟙 _ ⊗≫ u ▷ (m ≫ d) ⊗≫ d₁ ◁ (α.hom ≫ inLoop e (a₀ ≫ n ≫ m)) ▷ d ⊗≫
        d₁ ◁ (𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X ⊗≫ α.inv ▷ d ⊗≫
          𝟙 (m₁ ≫ m ≫ d)) ⊗≫ c ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [hc]; simp only [inLoop]; bicategory
    _ = 𝟙 _ ⊗≫ u ▷ (m ≫ d) ⊗≫ d₁ ◁ (inLoop e (m₁ ≫ m) ≫ α.hom ≫ α.inv) ▷ d ⊗≫
        d₁ ◁ (m₁ ◁ FI ⊗≫ X' ▷ (a₀ ≫ n) ⊗≫ m₁ ◁ F) ⊗≫ c ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [hX, ← inLoop_natural e α.hom]; bicategory
    _ = 𝟙 _ ⊗≫ u ▷ (m ≫ d) ⊗≫ d₁ ◁ (inLoop e m₁ ▷ (m ≫ d) ≫ m₁ ◁ FI) ⊗≫
        d₁ ◁ X' ▷ (a₀ ≫ n) ⊗≫ ((d₁ ≫ m₁) ◁ F ≫ c ▷ (m ≫ d)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, Category.comp_id]; simp only [inLoop]; bicategory
    _ = 𝟙 _ ⊗≫ (u ▷ (m ≫ d) ≫ (d₁ ≫ m₁) ◁ FI) ⊗≫
        d₁ ◁ (inLoop e (m₁ ≫ d₁) ≫ X') ▷ (a₀ ≫ n) ⊗≫ c ▷ (d₁ ≫ a₀ ≫ n) ⊗≫ F ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange c F]; simp only [inLoop]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A 2-cell between two holes next to `d`, under a pseudofunctor. -/
theorem map₂_hole {C : Type*} [Bicategory C] (P : B ⥤ᵖ C) (p : 𝟙 a ⟶ d ≫ m)
    (W : m ≫ d ⟶ m ≫ d) (q : d ≫ m ⟶ 𝟙 a) :
    P.map₂ (𝟙 d ⊗≫ p ▷ d ⊗≫ d ◁ W ⊗≫ q ▷ d ⊗≫ 𝟙 d) =
      𝟙 (P.map d) ⊗≫ ((P.mapId a).inv ≫ P.map₂ p ≫ (P.mapComp d m).hom) ▷ P.map d ⊗≫
        P.map d ◁ ((P.mapComp m d).inv ≫ P.map₂ W ≫ (P.mapComp m d).hom) ⊗≫
          ((P.mapComp d m).inv ≫ P.map₂ q ≫ (P.mapId a).hom) ▷ P.map d ⊗≫ 𝟙 (P.map d) := by
  have hl : P.map₂ (λ_ d).inv =
      (λ_ (P.map d)).inv ≫ (P.mapId a).inv ▷ P.map d ≫ (P.mapComp (𝟙 a) d).inv := by
    rw [← cancel_epi (P.map₂ (λ_ d).hom), ← P.map₂_comp, Iso.hom_inv_id, P.map₂_id,
      Pseudofunctor.map₂_left_unitor]
    simp
  have hα : P.map₂ (α_ d m d).inv = (P.mapComp d (m ≫ d)).hom ≫
      P.map d ◁ (P.mapComp m d).hom ≫ (α_ _ _ _).inv ≫ (P.mapComp d m).inv ▷ P.map d ≫
        (P.mapComp (d ≫ m) d).inv := by
    rw [← cancel_epi (P.map₂ (α_ d m d).hom), ← P.map₂_comp, Iso.hom_inv_id, P.map₂_id,
      Pseudofunctor.map₂_associator]
    simp
  simp [bicategoricalComp, hl, hα]

end Plain

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- A segment loop with a loop on the first input, between the holes next to `Δ`, is the bubble
of the two on the first factor. -/
theorem hole_segment (hR : D.RigidityLaw) (hB : D.BiadjointLaw) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    𝟙 D.comul ⊗≫ D.epsilonDagger ▷ D.comul ⊗≫
      D.comul ◁ (inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) (D.mul ≫ D.comul) ≫
        segmentLoopLeft D y) ⊗≫ D.epsilon ▷ D.comul ⊗≫ 𝟙 D.comul =
      outLoop D.comul (pairLoop N.monoidal.toTensorAssociator (D.bubble x y) (𝟙 _)) := by
  obtain ⟨⟨hm, hm'⟩, -, ⟨hd', hd⟩, -, -⟩ := hB
  refine eq_outLoop_of_bend D.epsilonDagger D.etaDagger hd' _ _ ?_
  rw [← hole_rotate D.epsilonDagger D.etaDagger D.eta D.epsilon hm]
  have hL : inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) (D.mul ≫ D.comul) ≫
      segmentLoopLeft D y = D.frobeniusatorLeftInv ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
        inLoop (pairLoop N.monoidal.toTensorAssociator x
          (pairLoop N.monoidal.toTensorAssociator y (𝟙 (𝟙 D.obj))))
          (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
          D.frobeniusatorLeft := by
    simp only [segmentLoopLeft]
    rw [inLoop_natural_assoc, inLoop_comp₁, ← outLoop_tensor_first, outLoop_whiskerRight,
      ← whiskerLeft_comp_assoc, ← inLoop_comp, ← pairLoop_comp]
    simp
  rw [hL, frobeniusatorLeftInv_eq_openSeam, frobeniusatorLeft_eq_closeSeam]
  rw [rotate_segment D.epsilonDagger D.etaDagger D.eta D.epsilon hd hm'
    (N.monoidal.rightTensorUnit D.epsilonDagger D.obj)
    (N.monoidal.rightTensorCounit D.epsilon D.obj) (N.monoidal.rightTensorUnit D.eta D.obj)
    (rightTensorAdjunction _ ⟨D.eta, D.epsilon, hm, hm'⟩ _).left_triangle _ _ D.assoc
    (Pseudomonoid.assocInv D.mul D.assoc)
    (N.monoidal.assocCounitIso D.obj D.obj D.obj) ?_ ?_ ?_ (inLoop_assocApp _ x y (𝟙 _)),
    paste_middle D.epsilonDagger D.etaDagger D.eta D.epsilon hd hm,
    ← rightTensor_hole_pairLoop]
  · simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  · rw [← frobeniusatorRightInv_eq_openSeam, ← frobeniusatorRight_eq_closeSeam]
    exact hR.2.1
  · rw [← frobeniusatorLeftInv_eq_openSeam, ← frobeniusatorLeft_eq_closeSeam]
    exact hR.1.2

/-- **The handle between two segment loops** is the segment loop of their bubble. -/
theorem handleBetween_segment (h : D.IsRibbon) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    handleBetween D.epsilonDagger D.epsilon (segmentLoopLeft D x) (segmentLoopLeft D y) =
      segmentLoopLeft D (D.bubble x y) := by
  have hY : IsLinearLeft D (segmentLoopLeft D y) := by
    have e := isLinearLeft_middleCircle h y
    rwa [middleCircle_eq] at e
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  obtain ⟨⟨hm, -⟩, -, ⟨-, hd⟩, -, -⟩ := id hB
  unfold IsLinearLeft at hY
  rw [frobeniusatorLeftInv_eq_openSeam, frobeniusatorLeft_eq_closeSeam] at hY
  have e := handleBetween_seam D.epsilonDagger D.etaDagger D.eta D.epsilon hd hm _ _
    (Pseudomonoid.assocInv D.mul D.assoc)
    (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
      (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj)))) hY
  rw [← frobeniusatorLeftInv_eq_openSeam, ← frobeniusatorLeft_eq_closeSeam] at e
  refine e.trans ?_
  show _ ≫ _ ≫ _ = D.frobeniusatorLeftInv ≫ _ ≫ D.frobeniusatorLeft
  congr 2
  have hh := congrArg (fun t => tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) t)
    (hole_segment D hR hB x y)
  beta_reduce at hh
  rw [← outLoop_whiskerRight, ← tensorMap₂_outLoop_right, ← hh]
  congr 1
  refine Eq.trans ?_ (map₂_hole (leftTensor D) D.epsilonDagger
    (inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) (D.mul ≫ D.comul) ≫
      segmentLoopLeft D y) D.epsilon).symm
  have hu : ((leftTensor D).mapId D.obj).inv ≫ (leftTensor D).map₂ D.epsilonDagger ≫
      ((leftTensor D).mapComp D.comul D.mul).hom =
        N.monoidal.leftTensorUnit D.obj D.epsilonDagger := by
    rw [leftTensor_mapComp]
    change ((N.monoidal.tensor.mapId (D.obj, D.obj)).inv ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 D.obj))) ≫ _ = _
    rw [tensorMap₂_id]
    simp [TensorAssociator.leftTensorUnit]
    rfl
  have hc : ((leftTensor D).mapComp D.comul D.mul).inv ≫ (leftTensor D).map₂ D.epsilon ≫
      ((leftTensor D).mapId D.obj).hom = N.monoidal.leftTensorCounit D.obj D.epsilon :=
    leftTensor_mapCounit D D.epsilon
  rw [hu, hc, leftTensor_mapComp, inLoop_natural_assoc, ← tensorMap₂_inLoop_right]
  have hW : (leftTensor D).map₂
      (inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) (D.mul ≫ D.comul) ≫
        segmentLoopLeft D y) =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
          (inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) (D.mul ≫ D.comul)) ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (segmentLoopLeft D y) :=
    (leftTensor D).map₂_comp _ _
  erw [hW, Category.assoc (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) _)]
  rfl

/-- The inverse of II is the loop `θ⁻¹` on the middle circle. -/
theorem dehnTwistIIInv_eq : D.dehnTwistIIInv = segmentLoopLeft D D.twist.inv := by
  rw [segmentLoopLeft, ← middleCircle_eq]
  rfl

variable {D}

/-- Two opposite segment twists have the segment cut open and joined again between them. -/
theorem handleBetween_twist (h : D.IsModular) :
    handleBetween D.epsilonDagger D.epsilon D.dehnTwistII D.dehnTwistIIInv =
        D.etaDagger ≫ D.eta ∧
      handleBetween D.epsilonDagger D.epsilon D.dehnTwistIIInv D.dehnTwistII =
        D.etaDagger ≫ D.eta := by
  rw [dehnTwistII_eq, dehnTwistIIInv_eq, handleBetween_segment D h.1, handleBetween_segment D h.1,
    h.2.1, h.2.2, ← segment_reopen D h.1, middleCircle_eq]
  exact ⟨rfl, rfl⟩

/-- `A` is the bubble of the inverse of II. -/
theorem dehnTwistA_eq_torusBubble :
    D.dehnTwistA = torusBubble D.epsilonDagger D.epsilon D.dehnTwistIIInv := by
  rw [dehnTwistA_eq_torusLoop, torusLoop_eq]
  rfl

/-- **`A` opened on the other side.** -/
theorem dehnTwistA_eq_torusBubbleBack (h : D.IsRibbon) :
    D.dehnTwistA = torusBubbleBack D.epsilonDagger D.epsilon D.dehnTwistIIInv := by
  have e := (segmentLoopLeft_eq_right h).2
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  rw [← torusBubble_rotate D.epsilonDagger D.etaDagger D.eta D.epsilon hB.1.1 hB.2.2.1.1,
    dehnTwistA_eq_torusBubble, dehnTwistIIInv_eq, rotate_segmentLoopLeft D hR hB, ← e]

/-- The twist `A` of a modular object as an automorphism of the torus; its inverse is the loop of
II. -/
def loopTwist (h : D.IsModular) : Aut (torus D) where
  hom := D.dehnTwistA
  inv := StandardHandle.dehnTwistAInv D
  hom_inv_id := by
    rw [dehnTwistA_eq_torusBubble]
    exact bubble_inverse D.epsilonDagger D.etaDagger D.epsilon
      (biadjointLaw_of_isRibbon h.1).2.2.1.1
      (handleBetween_twist h).1 (by
        have hm := (biadjointLaw_of_isRibbon h.1).1.1
        calc _ = 𝟙 D.mul ⊗≫ leftZigzag D.eta D.epsilon ⊗≫ 𝟙 D.mul := by
              simp only [leftZigzag]; bicategory
          _ = _ := by rw [hm]; bicategory)
  inv_hom_id := by
    rw [dehnTwistA_eq_torusBubble]
    exact bubble_inverse D.epsilonDagger D.etaDagger D.epsilon
      (biadjointLaw_of_isRibbon h.1).2.2.1.1
      (handleBetween_twist h).2 (by
        have hm := (biadjointLaw_of_isRibbon h.1).1.1
        calc _ = 𝟙 D.mul ⊗≫ leftZigzag D.eta D.epsilon ⊗≫ 𝟙 D.mul := by
              simp only [leftZigzag]; bicategory
          _ = _ := by rw [hm]; bicategory)

@[simp]
theorem loopTwist_hom (h : D.IsModular) : (loopTwist h).hom = D.dehnTwistA :=
  rfl

@[simp]
theorem loopTwist_inv (h : D.IsModular) : (loopTwist h).inv = StandardHandle.dehnTwistAInv D :=
  rfl

/-- **A torus inserted after a torus** and twisted at the tube between the two and along its loop
is one inserted before it, twisted at that tube and along its loop. -/
theorem insert_torus (h : D.IsModular) :
    (ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger ≫ (joinTube D h.1).hom ≫
        torus D ◁ D.dehnTwistA =
      (λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D ≫ (joinTube D h.1).hom ≫
        D.dehnTwistA ▷ torus D := by
  obtain ⟨h₁, h₂⟩ := handleBetween_twist h
  have hB := biadjointLaw_of_isRibbon h.1
  have hl := insert_left D.epsilonDagger D.etaDagger D.epsilon hB.2.2.1.1 h₂
  have hr := insert_right D.epsilonDagger D.etaDagger D.epsilon hB.2.2.1.2 h₁
  rw [← dehnTwistA_eq_torusBubble] at hl
  rw [← dehnTwistA_eq_torusBubbleBack h.1] at hr
  rw [joinTube, joinHom, betweenHom_hom, segmentTwist_hom]
  refine (Eq.trans ?_ (hr.trans hl.symm)).trans ?_ <;> dsimp only [torus] <;> bicategory

end BordismPresentation.MappingClass.Position
