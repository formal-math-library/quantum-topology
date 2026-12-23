/-
Pairs of arcs linked through an endomorphism, and the composite of two pairs as a loop.
-/
import Canon.Lemmas.Pivotal.Braided

/-!
# Two arcs linked through an endomorphism

For a cap `e : X ⊗ X' ⟶ 𝟙`, a cup `n : 𝟙 ⟶ Y ⊗ Y'` and `h : X ⊗ Y ⟶ X ⊗ Y` in a braided
monoidal category, `BordismPresentation.linkedArcs e n h : X ⊗ X' ⟶ Y ⊗ Y'` is the cup placed
inside the cap, with `h` on the strands `X`, `Y` before they are pulled apart.  For `h` the double
braiding it is a pair of arcs with linking number one.

* `BordismPresentation.linkedArcs_eq_bend`: the cup pulled to the right of the cap.
* `BordismPresentation.linkedArcs_monodromy_comp`: two pairs of linked arcs, composed, are the
  outer arcs linked through the loop of the middle colour around them.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open Pivotal (monodromy)

universe v u

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable {X X' Y Y' Z Z' : C}

/-- The cap `e` and the cup `n`, linked through `h`. -/
def linkedArcs (e : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') (h : X ⊗ Y ⟶ X ⊗ Y) :
    X ⊗ X' ⟶ Y ⊗ Y' :=
  X ◁ ((λ_ X').inv ≫ n ▷ X' ≫ (α_ Y Y' X').hom) ≫ (α_ X Y (Y' ⊗ X')).inv ≫
    ((h ≫ (β_ Y X).inv) ⊗ₘ (β_ Y' X').hom) ≫ (α_ Y X (X' ⊗ Y')).hom ≫
      Y ◁ ((α_ X X' Y').inv ≫ e ▷ Y' ≫ (λ_ Y').hom)

/-- A loop with cup `n` and cap `e` of colour `Y` around the strand `V`. -/
def arcLoop (n : 𝟙_ C ⟶ Y ⊗ Y') (e : Y ⊗ Y' ⟶ 𝟙_ C) (V : C) : V ⟶ V :=
  (ρ_ V).inv ≫ V ◁ n ≫ (α_ V Y Y').inv ≫ monodromy V Y ▷ Y' ≫ (α_ V Y Y').hom ≫ V ◁ e ≫
    (ρ_ V).hom

/-- Such loops are natural in the strand. -/
theorem arcLoop_naturality (n : 𝟙_ C ⟶ Y ⊗ Y') (e : Y ⊗ Y' ⟶ 𝟙_ C) {V W : C} (g : V ⟶ W) :
    g ≫ arcLoop n e W = arcLoop n e V ≫ g := by
  dsimp only [arcLoop]
  calc
    _ = 𝟙 _ ⊗≫ (g ▷ 𝟙_ C ≫ W ◁ n) ⊗≫ monodromy W Y ▷ Y' ⊗≫ W ◁ e ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ V ◁ n ⊗≫ (g ▷ Y ≫ monodromy W Y) ▷ Y' ⊗≫ W ◁ e ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ n ⊗≫ monodromy V Y ▷ Y' ⊗≫ (g ▷ (Y ⊗ Y') ≫ W ◁ e) ⊗≫ 𝟙 _ := by
      rw [Pivotal.monodromy_naturality_left]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A cup pushed past a strand on its right. -/
theorem cup_whiskerRight_comp_braiding (n : 𝟙_ C ⟶ Y ⊗ Y') (V : C) :
    (λ_ V).inv ≫ n ▷ V ≫ (α_ Y Y' V).hom ≫ Y ◁ (β_ Y' V).hom =
      (ρ_ V).inv ≫ V ◁ n ≫ (α_ V Y Y').inv ≫ (β_ Y V).inv ▷ Y' ≫ (α_ Y V Y').hom := by
  have h := braiding_naturality_left n V
  rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
  rw [← cancel_mono ((α_ Y V Y').inv ≫ (β_ Y V).hom ▷ Y' ≫ (α_ V Y Y').hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, h]
  simp

/-- A cap pushed past a strand on its left, over the first leg. -/
theorem whiskerLeft_braiding_inv_comp_cap (e : Y ⊗ Y' ⟶ 𝟙_ C) (V : C) :
    Y ◁ (β_ Y' V).inv ≫ (α_ Y Y' V).inv ≫ e ▷ V ≫ (λ_ V).hom =
      (α_ Y V Y').inv ≫ (β_ Y V).hom ▷ Y' ≫ (α_ V Y Y').hom ≫ V ◁ e ≫ (ρ_ V).hom := by
  have h : e ▷ V ≫ (λ_ V).hom = (β_ (Y ⊗ Y') V).hom ≫ V ◁ e ≫ (ρ_ V).hom := by
    rw [← braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp
  rw [h, braiding_tensor_left_hom]
  simp

/-- A cap pushed past a strand on its left, under the second leg. -/
theorem whiskerLeft_braiding_hom_comp_cap (e : X ⊗ X' ⟶ 𝟙_ C) (V : C) :
    X ◁ (β_ V X').hom ≫ (α_ X X' V).inv ≫ e ▷ V ≫ (λ_ V).hom =
      (α_ X V X').inv ≫ (β_ V X).inv ▷ X' ≫ (α_ V X X').hom ≫ V ◁ e ≫ (ρ_ V).hom := by
  have h1 : V ◁ e ≫ (ρ_ V).hom = (β_ V (X ⊗ X')).hom ≫ e ▷ V ≫ (λ_ V).hom := by
    rw [← braiding_leftUnitor, braiding_naturality_right_assoc]
  rw [h1, braiding_tensor_right_hom]
  simp

/-- The double braiding of a tensor product with a strand. -/
theorem monodromy_tensor_left (V X Y : C) :
    monodromy (V ⊗ X) Y = (α_ V X Y).hom ≫ V ◁ (β_ X Y).hom ≫ (α_ V Y X).inv ≫
      monodromy V Y ▷ X ≫ (α_ V Y X).hom ≫ V ◁ (β_ Y X).hom ≫ (α_ V X Y).inv := by
  simp [monodromy, braiding_tensor_left_hom, braiding_tensor_right_hom]

/-- Linked arcs with the cup pulled to the right of the cap. -/
theorem linkedArcs_eq_bend (e : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y') (h : X ⊗ Y ⟶ X ⊗ Y) :
    linkedArcs e n h = (ρ_ (X ⊗ X')).inv ≫ (X ⊗ X') ◁ n ≫ (α_ (X ⊗ X') Y Y').inv ≫
      ((β_ Y (X ⊗ X')).inv ≫ (α_ Y X X').inv ≫
        ((β_ Y X).hom ≫ h ≫ (β_ Y X).inv) ▷ X' ≫ (α_ Y X X').hom ≫ Y ◁ e ≫
          (ρ_ Y).hom) ▷ Y' := by
  dsimp only [linkedArcs]
  rw [tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((λ_ X').inv ≫ n ▷ X' ≫ (α_ Y Y' X').hom ≫ Y ◁ (β_ Y' X').hom) ⊗≫
          (h ≫ (β_ Y X).inv) ▷ (X' ⊗ Y') ⊗≫ Y ◁ e ▷ Y' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X') ◁ n ⊗≫ ((X ◁ (β_ Y X').inv) ⊗≫ (h ≫ (β_ Y X).inv) ▷ X' ⊗≫
          Y ◁ e) ▷ Y' ⊗≫ 𝟙 _ := by
      rw [cup_whiskerRight_comp_braiding]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X') ◁ n ⊗≫ ((X ◁ (β_ Y X').inv) ⊗≫
          ((β_ Y X).inv ≫ (β_ Y X).hom ≫ h ≫ (β_ Y X).inv) ▷ X' ⊗≫
          Y ◁ e) ▷ Y' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [braiding_tensor_right_inv]; monoidal

/-- Linked arcs followed by a second cap are a loop around the two strands. -/
theorem whiskerLeft_linkedArcs_monodromy_comp (eX : X ⊗ X' ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ Y')
    (eY : Y ⊗ Y' ⟶ 𝟙_ C) (V : C) :
    V ◁ linkedArcs eX n (monodromy X Y) ≫ (α_ V Y Y').inv ≫ monodromy V Y ▷ Y' ≫
        (α_ V Y Y').hom ≫ V ◁ eY ≫ (ρ_ V).hom =
      (α_ V X X').inv ≫ arcLoop n eY (V ⊗ X) ▷ X' ≫ (α_ V X X').hom ≫ V ◁ eX ≫ (ρ_ V).hom := by
  have hm : monodromy X Y ≫ (β_ Y X).inv = (β_ X Y).hom := by simp [monodromy]
  dsimp only [linkedArcs, arcLoop]
  rw [hm, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (V ⊗ X) ◁ n ▷ X' ⊗≫ V ◁ (β_ X Y).hom ▷ (Y' ⊗ X') ⊗≫
          (V ⊗ Y) ◁ (X ◁ (β_ Y' X').hom ≫ (α_ X X' Y').inv ≫ eX ▷ Y' ≫ (λ_ Y').hom) ⊗≫
            monodromy V Y ▷ Y' ⊗≫ V ◁ eY ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ X) ◁ n ▷ X' ⊗≫ V ◁ (β_ X Y).hom ▷ (Y' ⊗ X') ⊗≫
          ((V ⊗ Y) ◁ ((β_ Y' X).inv ▷ X' ⊗≫ Y' ◁ eX ⊗≫ 𝟙 Y') ≫
            monodromy V Y ▷ Y') ⊗≫ V ◁ eY ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_braiding_hom_comp_cap]; monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ X) ◁ n ▷ X' ⊗≫ V ◁ (β_ X Y).hom ▷ (Y' ⊗ X') ⊗≫
          monodromy V Y ▷ (X ⊗ Y' ⊗ X') ⊗≫ V ◁ Y ◁ (β_ Y' X).inv ▷ X' ⊗≫
            V ◁ ((Y ⊗ Y') ◁ eX ≫ eY ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ X) ◁ n ▷ X' ⊗≫ V ◁ (β_ X Y).hom ▷ (Y' ⊗ X') ⊗≫
          monodromy V Y ▷ (X ⊗ Y' ⊗ X') ⊗≫
            V ◁ (Y ◁ (β_ Y' X).inv ≫ (α_ Y Y' X).inv ≫ eY ▷ X ≫ (λ_ X).hom) ▷ X' ⊗≫
              V ◁ eX ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((V ⊗ X) ◁ n ⊗≫ ((α_ V X Y).hom ≫ V ◁ (β_ X Y).hom ≫ (α_ V Y X).inv ≫
          monodromy V Y ▷ X ≫ (α_ V Y X).hom ≫ V ◁ (β_ Y X).hom ≫ (α_ V X Y).inv) ▷ Y' ⊗≫
            (V ⊗ X) ◁ eY) ▷ X' ⊗≫ V ◁ eX ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_braiding_inv_comp_cap]; monoidal
    _ = _ := by rw [← monodromy_tensor_left]; monoidal

/-- **Two pairs of linked arcs.**  The composite is the outer cap and cup, linked through the
loop of the middle colour around their two strands. -/
theorem linkedArcs_monodromy_comp (eX : X ⊗ X' ⟶ 𝟙_ C) (nY : 𝟙_ C ⟶ Y ⊗ Y')
    (eY : Y ⊗ Y' ⟶ 𝟙_ C) (nZ : 𝟙_ C ⟶ Z ⊗ Z') :
    linkedArcs eX nY (monodromy X Y) ≫ linkedArcs eY nZ (monodromy Y Z) =
      linkedArcs eX nZ (arcLoop nY eY (X ⊗ Z)) := by
  rw [linkedArcs_eq_bend eY nZ, linkedArcs_eq_bend eX nZ]
  have hm : (β_ Z Y).hom ≫ monodromy Y Z ≫ (β_ Z Y).inv = monodromy Z Y := by
    simp [monodromy]
  have hl : (β_ Z X).hom ≫ arcLoop nY eY (X ⊗ Z) ≫ (β_ Z X).inv = arcLoop nY eY (Z ⊗ X) := by
    rw [← Category.assoc, arcLoop_naturality]; simp
  rw [hm, hl]
  calc
    _ = 𝟙 _ ⊗≫ (linkedArcs eX nY (monodromy X Y) ▷ 𝟙_ C ≫ (Y ⊗ Y') ◁ nZ) ⊗≫
          ((β_ Z (Y ⊗ Y')).inv ≫ (α_ Z Y Y').inv ≫ monodromy Z Y ▷ Y' ≫ (α_ Z Y Y').hom ≫
            Z ◁ eY ≫ (ρ_ Z).hom) ▷ Z' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X') ◁ nZ ⊗≫
          ((linkedArcs eX nY (monodromy X Y) ▷ Z ≫ (β_ Z (Y ⊗ Y')).inv) ≫ (α_ Z Y Y').inv ≫
            monodromy Z Y ▷ Y' ≫ (α_ Z Y Y').hom ≫ Z ◁ eY ≫ (ρ_ Z).hom) ▷ Z' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X') ◁ nZ ⊗≫
          (((β_ Z (X ⊗ X')).inv ≫ Z ◁ linkedArcs eX nY (monodromy X Y)) ≫ (α_ Z Y Y').inv ≫
            monodromy Z Y ▷ Y' ≫ (α_ Z Y Y').hom ≫ Z ◁ eY ≫ (ρ_ Z).hom) ▷ Z' ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_left]
    _ = _ := by
      rw [Category.assoc, whiskerLeft_linkedArcs_monodromy_comp]; monoidal

end BordismPresentation
