/-
Holes opened and closed next to the pastings which define Frobeniusators.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Loops

/-!
# Holes next to Frobeniusators

Let `d` and `m` be adjoint to each other in both directions, let `n₁`, `n₂` be two 1-cells with
adjoints `d₁`, `d₂`, and let `a : n₂ ≫ m ≅ n₁ ≫ m`.  The two pastings `d₁ ≫ n₂ ⟶ m ≫ d` and
`d₂ ≫ n₁ ⟶ m ≫ d` are Frobeniusators.  A hole next to the input of `m` is absorbed by `a`, a
hole next to `d` by the bend of `a`, a comparison `d ≫ d₂ ⟶ d ≫ d₁`.  When the Frobeniusators
are invertible, a segment twist between two holes next to `d` is a hole of the other side.

## Main results

* `Position.open_hole`, `Position.close_hole`: a hole next to `m`.
* `Position.open_bend`, `Position.bend_close`: a hole next to `d`.
* `Position.cut_bend`: a segment twist between the two holes next to `d`.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass.Position

open Planar

variable {B : Type u} [Bicategory.{w, v} B] {x y z : B} {m : y ⟶ x} {d : x ⟶ y}

/-- The pasting of a unit, a comparison of multiplications and a counit. -/
def closePaste (η : 𝟙 y ⟶ m ≫ d) {d₁ : y ⟶ z} {n n' : z ⟶ y} (c : d₁ ≫ n ⟶ 𝟙 y)
    (a : n' ≫ m ⟶ n ≫ m) : d₁ ≫ n' ⟶ m ≫ d :=
  𝟙 _ ⊗≫ (d₁ ≫ n') ◁ η ⊗≫ d₁ ◁ a ▷ d ⊗≫ c ▷ (m ≫ d) ⊗≫ 𝟙 _

/-- The pasting in the other direction. -/
def openPaste (ηd : m ≫ d ⟶ 𝟙 y) {d₁ : y ⟶ z} {n n' : z ⟶ y} (u : 𝟙 y ⟶ d₁ ≫ n)
    (a : n ≫ m ⟶ n' ≫ m) : m ≫ d ⟶ d₁ ≫ n' :=
  𝟙 _ ⊗≫ u ▷ (m ≫ d) ⊗≫ d₁ ◁ a ▷ d ⊗≫ (d₁ ≫ n') ◁ ηd ⊗≫ 𝟙 _

section Hole

variable {d₁ : y ⟶ z} {n n' : z ⟶ y}

/-- A hole opened after `m`, next to an opening pasting. -/
theorem open_hole (εd : 𝟙 x ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 y)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv) (u : 𝟙 y ⟶ d₁ ≫ n)
    (a : n ≫ m ⟶ n' ≫ m) :
    𝟙 m ⊗≫ m ◁ εd ⊗≫ openPaste ηd u a ▷ m ⊗≫ 𝟙 ((d₁ ≫ n') ≫ m) =
      𝟙 m ⊗≫ u ▷ m ⊗≫ d₁ ◁ a ⊗≫ 𝟙 ((d₁ ≫ n') ≫ m) := by
  simp only [openPaste]
  calc _ = 𝟙 m ⊗≫ (𝟙 y ◁ (m ◁ εd) ≫ u ▷ (m ≫ d ≫ m)) ⊗≫ d₁ ◁ a ▷ (d ≫ m) ⊗≫
        (d₁ ≫ n') ◁ ηd ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 m ⊗≫ u ▷ m ⊗≫ d₁ ◁ ((n ≫ m) ◁ εd ≫ a ▷ (d ≫ m)) ⊗≫
        (d₁ ≫ n') ◁ ηd ▷ m ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 m ⊗≫ u ▷ m ⊗≫ d₁ ◁ a ⊗≫ (d₁ ≫ n') ◁ rightZigzag εd ηd ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = _ := by rw [hd]; bicategory

/-- A hole closed after `m`, next to a closing pasting. -/
theorem close_hole (η : 𝟙 y ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 x)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv) (c : d₁ ≫ n ⟶ 𝟙 y)
    (a : n' ≫ m ⟶ n ≫ m) :
    𝟙 ((d₁ ≫ n') ≫ m) ⊗≫ closePaste η c a ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m =
      𝟙 ((d₁ ≫ n') ≫ m) ⊗≫ d₁ ◁ a ⊗≫ c ▷ m ⊗≫ 𝟙 m := by
  simp only [closePaste]
  calc _ = 𝟙 _ ⊗≫ (d₁ ≫ n') ◁ η ▷ m ⊗≫ d₁ ◁ a ▷ (d ≫ m) ⊗≫
        (c ▷ (m ≫ d ≫ m) ≫ 𝟙 y ◁ (m ◁ ε)) ⊗≫ 𝟙 m := by bicategory
    _ = 𝟙 _ ⊗≫ (d₁ ≫ n') ◁ η ▷ m ⊗≫
        d₁ ◁ (a ▷ (d ≫ m) ≫ (n ≫ m) ◁ ε) ⊗≫ c ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (d₁ ≫ n') ◁ leftZigzag η ε ⊗≫ d₁ ◁ a ⊗≫ c ▷ m ⊗≫ 𝟙 m := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [h]; bicategory

end Hole

section Bend

variable {d₁ d₂ : y ⟶ z} {n₁ n₂ : z ⟶ y} (η : 𝟙 y ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 x)
  (η₁ : 𝟙 z ⟶ n₁ ≫ d₁) (c₁ : d₁ ≫ n₁ ⟶ 𝟙 y) (c₂ : d₂ ≫ n₂ ⟶ 𝟙 y) (a : n₂ ≫ m ≅ n₁ ≫ m)

/-- The comparison of `d ≫ d₂` and `d ≫ d₁` bent from a comparison of multiplications. -/
def bend : d ≫ d₂ ⟶ d ≫ d₁ :=
  𝟙 _ ⊗≫ (d ≫ d₂) ◁ η₁ ⊗≫ d ◁ closePaste η c₂ a.inv ▷ d₁ ⊗≫ ε ▷ (d ≫ d₁) ⊗≫ 𝟙 _

/-- A bend followed by the closing pasting of the other side. -/
theorem bend_paste (h₁ : leftZigzag η₁ c₁ = (λ_ n₁).hom ≫ (ρ_ n₁).inv) :
    𝟙 (d ≫ d₂ ≫ n₂) ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫ d ◁ closePaste η c₁ a.hom ⊗≫
        𝟙 (d ≫ m ≫ d) =
      𝟙 _ ⊗≫ d ◁ ((d₂ ≫ n₂) ◁ η ⊗≫ d₂ ◁ a.hom ▷ d ⊗≫
        closePaste η c₂ a.inv ▷ (m ≫ d)) ⊗≫ ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
  simp only [bend]
  generalize closePaste η c₂ a.inv = P
  simp only [closePaste]
  calc _ = 𝟙 _ ⊗≫ (d ≫ d₂) ◁ η₁ ▷ n₂ ⊗≫ d ◁ P ▷ (d₁ ≫ n₂) ⊗≫
        (ε ▷ (d ≫ d₁ ≫ n₂) ≫ 𝟙 x ◁ (d ◁ (𝟙 _ ⊗≫ (d₁ ≫ n₂) ◁ η ⊗≫ d₁ ◁ a.hom ▷ d ⊗≫
          c₁ ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d)))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ d₂) ◁ η₁ ▷ n₂ ⊗≫ d ◁ (P ▷ (d₁ ≫ n₂) ≫
        (m ≫ d) ◁ (𝟙 _ ⊗≫ (d₁ ≫ n₂) ◁ η ⊗≫ d₁ ◁ a.hom ▷ d ⊗≫
          c₁ ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d))) ⊗≫ ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ d₂) ◁ (η₁ ▷ (n₂ ≫ 𝟙 y) ≫ (n₁ ≫ d₁) ◁ (n₂ ◁ η ⊗≫ a.hom ▷ d)) ⊗≫
        (d ≫ d₂ ≫ n₁) ◁ c₁ ▷ (m ≫ d) ⊗≫ d ◁ P ▷ (m ≫ d) ⊗≫ ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ d ◁ (d₂ ◁ (n₂ ◁ η ⊗≫ a.hom ▷ d)) ⊗≫
        (d ≫ d₂) ◁ leftZigzag η₁ c₁ ▷ (m ≫ d) ⊗≫ d ◁ P ▷ (m ≫ d) ⊗≫
          ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [h₁]; bicategory

/-- A bend followed by the closing of a hole before `d` is the closing of a hole after it. -/
theorem bend_close (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (h₁ : leftZigzag η₁ c₁ = (λ_ n₁).hom ≫ (ρ_ n₁).inv) :
    𝟙 (d ≫ d₂ ≫ n₂) ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫ d ◁ closePaste η c₁ a.hom ⊗≫
        ε ▷ d ⊗≫ 𝟙 d =
      𝟙 _ ⊗≫ d ◁ c₂ ⊗≫ 𝟙 d := by
  calc _ = (𝟙 (d ≫ d₂ ≫ n₂) ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫ d ◁ closePaste η c₁ a.hom ⊗≫
        𝟙 (d ≫ m ≫ d)) ⊗≫ ε ▷ d ⊗≫ 𝟙 d := by bicategory
    _ = 𝟙 _ ⊗≫ d ◁ ((d₂ ≫ n₂) ◁ η ⊗≫ d₂ ◁ a.hom ▷ d ⊗≫
          closePaste η c₂ a.inv ▷ (m ≫ d)) ⊗≫
            (ε ▷ ((d ≫ m) ≫ d) ≫ 𝟙 x ◁ (ε ▷ d)) ⊗≫ 𝟙 d := by
        rw [bend_paste η ε η₁ c₁ c₂ a h₁]; bicategory
    _ = 𝟙 _ ⊗≫ d ◁ ((d₂ ≫ n₂) ◁ η ⊗≫ d₂ ◁ a.hom ▷ d ⊗≫
          (𝟙 ((d₂ ≫ n₁) ≫ m) ⊗≫ closePaste η c₂ a.inv ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ▷ d) ⊗≫
            ε ▷ d ⊗≫ 𝟙 d := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ d ◁ ((d₂ ≫ n₂) ◁ η ⊗≫ d₂ ◁ (a.hom ≫ a.inv) ▷ d ⊗≫ c₂ ▷ (m ≫ d)) ⊗≫
            ε ▷ d ⊗≫ 𝟙 d := by
        rw [close_hole η ε h c₂ a.inv]; bicategory
    _ = 𝟙 _ ⊗≫ d ◁ ((d₂ ≫ n₂) ◁ η ≫ c₂ ▷ (m ≫ d)) ⊗≫ ε ▷ d ⊗≫ 𝟙 d := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ d ◁ c₂ ⊗≫ rightZigzag η ε ⊗≫ 𝟙 d := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = _ := by rw [h']; bicategory

/-- A hole opened before `d` and an opening pasting are a hole opened after `d` and a bend. -/
theorem open_bend (εd : 𝟙 x ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 y)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (h₁ : leftZigzag η₁ c₁ = (λ_ n₁).hom ≫ (ρ_ n₁).inv)
    (u₁ : 𝟙 y ⟶ d₁ ≫ n₁) (u₂ : 𝟙 y ⟶ d₂ ≫ n₂)
    (hF₁ : closePaste η c₁ a.hom ≫ openPaste ηd u₁ a.inv = 𝟙 _)
    (hF₂ : openPaste ηd u₂ a.hom ≫ closePaste η c₂ a.inv = 𝟙 _) :
    𝟙 d ⊗≫ εd ▷ d ⊗≫ d ◁ openPaste ηd u₁ a.inv ⊗≫ 𝟙 (d ≫ d₁ ≫ n₂) =
      𝟙 d ⊗≫ d ◁ u₂ ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫ 𝟙 (d ≫ d₁ ≫ n₂) := by
  have key : 𝟙 d ⊗≫ d ◁ u₂ ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫ d ◁ closePaste η c₁ a.hom ⊗≫
      𝟙 (d ≫ m ≫ d) = 𝟙 d ⊗≫ εd ▷ d ⊗≫ 𝟙 (d ≫ m ≫ d) := by
    calc _ = 𝟙 d ⊗≫ d ◁ u₂ ⊗≫ (𝟙 (d ≫ d₂ ≫ n₂) ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫
          d ◁ closePaste η c₁ a.hom ⊗≫ 𝟙 (d ≫ m ≫ d)) := by bicategory
      _ = 𝟙 d ⊗≫ d ◁ (u₂ ▷ 𝟙 y ≫ (d₂ ≫ n₂) ◁ η) ⊗≫
          d ◁ (d₂ ◁ a.hom ▷ d ⊗≫ closePaste η c₂ a.inv ▷ (m ≫ d)) ⊗≫
            ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
          rw [bend_paste η ε η₁ c₁ c₂ a h₁]; bicategory
      _ = 𝟙 d ⊗≫ d ◁ η ⊗≫
          d ◁ ((𝟙 m ⊗≫ u₂ ▷ m ⊗≫ d₂ ◁ a.hom ⊗≫ 𝟙 ((d₂ ≫ n₁) ≫ m)) ▷ d ⊗≫
            closePaste η c₂ a.inv ▷ (m ≫ d)) ⊗≫ ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 d ⊗≫ d ◁ η ⊗≫ (d ≫ m) ◁ εd ▷ d ⊗≫
          d ◁ (openPaste ηd u₂ a.hom ≫ closePaste η c₂ a.inv) ▷ (m ≫ d) ⊗≫
            ε ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
          rw [← open_hole εd ηd hd u₂ a.hom]; bicategory
      _ = 𝟙 d ⊗≫ d ◁ η ⊗≫ ((d ≫ m) ◁ (εd ▷ d) ≫ ε ▷ ((d ≫ m) ≫ d)) ⊗≫ 𝟙 _ := by
          rw [hF₂]; bicategory
      _ = 𝟙 d ⊗≫ rightZigzag η ε ⊗≫ εd ▷ d ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = _ := by rw [h']; bicategory
  calc _ = (𝟙 d ⊗≫ εd ▷ d ⊗≫ 𝟙 (d ≫ m ≫ d)) ⊗≫ d ◁ openPaste ηd u₁ a.inv ⊗≫
        𝟙 (d ≫ d₁ ≫ n₂) := by bicategory
    _ = 𝟙 d ⊗≫ d ◁ u₂ ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫
        d ◁ (closePaste η c₁ a.hom ≫ openPaste ηd u₁ a.inv) ⊗≫ 𝟙 (d ≫ d₁ ≫ n₂) := by
        rw [← key]; bicategory
    _ = _ := by rw [hF₁]; bicategory

/-- **A segment twist between the two holes next to `d`** is a hole of the other side with the
loop in it. -/
theorem cut_bend (εd : 𝟙 x ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 y)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (h₁ : leftZigzag η₁ c₁ = (λ_ n₁).hom ≫ (ρ_ n₁).inv)
    (u₁ : 𝟙 y ⟶ d₁ ≫ n₁) (u₂ : 𝟙 y ⟶ d₂ ≫ n₂)
    (hF₁ : closePaste η c₁ a.hom ≫ openPaste ηd u₁ a.inv = 𝟙 _)
    (hF₂ : openPaste ηd u₂ a.hom ≫ closePaste η c₂ a.inv = 𝟙 _) (L : 𝟙 z ⟶ 𝟙 z) :
    𝟙 d ⊗≫ εd ▷ d ⊗≫ d ◁ (openPaste ηd u₁ a.inv ≫ d₁ ◁ inLoop L n₂ ≫
        closePaste η c₁ a.hom) ⊗≫ ε ▷ d ⊗≫ 𝟙 d =
      𝟙 d ⊗≫ d ◁ (u₂ ≫ d₂ ◁ inLoop L n₂ ≫ c₂) ⊗≫ 𝟙 d := by
  calc _ = (𝟙 d ⊗≫ εd ▷ d ⊗≫ d ◁ openPaste ηd u₁ a.inv ⊗≫ 𝟙 (d ≫ d₁ ≫ n₂)) ⊗≫
        (d ≫ d₁) ◁ inLoop L n₂ ⊗≫ d ◁ closePaste η c₁ a.hom ⊗≫ ε ▷ d ⊗≫ 𝟙 d := by bicategory
    _ = 𝟙 d ⊗≫ d ◁ u₂ ⊗≫ (bend η ε η₁ c₂ a ▷ n₂ ≫ (d ≫ d₁) ◁ inLoop L n₂) ⊗≫
        d ◁ closePaste η c₁ a.hom ⊗≫ ε ▷ d ⊗≫ 𝟙 d := by
        rw [open_bend η ε η₁ c₁ c₂ a εd ηd hd h' h₁ u₁ u₂ hF₁ hF₂]; bicategory
    _ = 𝟙 d ⊗≫ d ◁ u₂ ⊗≫ (d ≫ d₂) ◁ inLoop L n₂ ⊗≫
        (𝟙 (d ≫ d₂ ≫ n₂) ⊗≫ bend η ε η₁ c₂ a ▷ n₂ ⊗≫ d ◁ closePaste η c₁ a.hom ⊗≫
          ε ▷ d ⊗≫ 𝟙 d) := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [bend_close η ε η₁ c₁ c₂ a h h' h₁]; bicategory

end Bend

end BordismPresentation.MappingClass.Position
