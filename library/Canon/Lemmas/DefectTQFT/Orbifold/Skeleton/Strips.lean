/-
Strands beside a line on which an algebra acts.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction

/-!
# Strands beside a line

Strands run beside a line `M` on which an algebra `A` acts from their side.  A piece of a plane
network on this side turns the strands `w` into the strands `w'`.  It is given by one morphism
`w ⟶ A ⊗ w'`, the same for all lines: first this morphism, then the action.

## Main definitions

* `DefectTQFT.stripRight r s`, `DefectTQFT.stripLeft l s`: the piece on the right and on the left.

## Main results

* `DefectTQFT.stripRight_natural`, `DefectTQFT.stripLeft_natural`: linear maps of the line.
* `DefectTQFT.stripRight_actFirstRight`: strands that pass another line.
* `DefectTQFT.stripRight_linear`, `DefectTQFT.stripRight_linear_left`: a piece is linear for the
  other actions on the line.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N w w' w'' : C}

/-- The piece of a network on the right of a line that the morphism `s` gives. -/
def stripRight (r : M ⊗ A ⟶ M) (s : w ⟶ A ⊗ w') : M ⊗ w ⟶ M ⊗ w' :=
  M ◁ s ≫ (α_ M A w').inv ≫ r ▷ w'

/-- The piece of a network on the left of a line that the morphism `s` gives. -/
def stripLeft (l : A ⊗ M ⟶ M) (s : w ⟶ w' ⊗ A) : w ⊗ M ⟶ w' ⊗ M :=
  s ▷ M ≫ (α_ w' A M).hom ≫ w' ◁ l

/-- A piece on the right is natural in maps that are linear on this side. -/
@[reassoc]
theorem stripRight_natural {r : M ⊗ A ⟶ M} {r' : N ⊗ A ⟶ N} {f : M ⟶ N}
    (hf : r ≫ f = f ▷ A ≫ r') (s : w ⟶ A ⊗ w') :
    stripRight r s ≫ f ▷ w' = f ▷ w ≫ stripRight r' s := by
  simp only [stripRight, Category.assoc]
  rw [← comp_whiskerRight, hf, comp_whiskerRight, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- A piece on the left is natural in maps that are linear on this side. -/
@[reassoc]
theorem stripLeft_natural {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N} {f : M ⟶ N}
    (hf : l ≫ f = A ◁ f ≫ l') (s : w ⟶ w' ⊗ A) :
    stripLeft l s ≫ w' ◁ f = w ◁ f ≫ stripLeft l' s := by
  simp only [stripLeft, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, hf, MonoidalCategory.whiskerLeft_comp,
    whisker_exchange_assoc, associator_naturality_right_assoc]

/-- Two pieces on the right, one above the other. -/
@[reassoc]
theorem stripRight_comp [MonObj A] {r : M ⊗ A ⟶ M}
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (s : w ⟶ A ⊗ w') (t : w' ⟶ A ⊗ w'') :
    stripRight r s ≫ stripRight r t =
      stripRight r (s ≫ A ◁ t ≫ (α_ A A w'').inv ≫ μ[A] ▷ w'') := by
  simp only [stripRight]
  calc
    _ = M ◁ s ⊗≫ (r ▷ w' ≫ M ◁ t) ⊗≫ r ▷ w'' := by monoidal
    _ = M ◁ s ⊗≫ M ◁ A ◁ t ⊗≫ ((α_ M A A).inv ≫ r ▷ A ≫ r) ▷ w'' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← mul_r]; monoidal

/-- A piece on the right of the second of two lines. -/
theorem stripRight_actSecondRight (r : N ⊗ A ⟶ N) (M : C) (s : w ⟶ A ⊗ w') :
    stripRight (actSecondRight r M) s =
      (α_ M N w).hom ≫ M ◁ stripRight r s ≫ (α_ M N w').inv := by
  simp only [stripRight, actSecondRight]
  monoidal

/-- A piece on the left of the first of two lines. -/
theorem stripLeft_actFirstLeft (l : A ⊗ M ⟶ M) (N : C) (s : w ⟶ w' ⊗ A) :
    stripLeft (actFirstLeft l N) s =
      (α_ w M N).inv ≫ stripLeft l s ▷ N ≫ (α_ w' M N).hom := by
  simp only [stripLeft, actFirstLeft]
  monoidal

/-- A piece on the right of the first of two lines, with strands that pass the second line. -/
theorem stripRight_actFirstRight [BraidedCategory C] (ov : Bool) (r : M ⊗ A ⟶ M) (N : C)
    (s : w ⟶ A ⊗ w') :
    stripRight (actFirstRight ov r N) s = (α_ M N w).hom ≫ M ◁ (crossLeftwards ov w N).hom ≫
      (α_ M w N).inv ≫ stripRight r s ▷ N ≫ (α_ M w' N).hom ≫
        M ◁ (crossLeftwards ov w' N).inv ≫ (α_ M N w').inv := by
  have h := crossLeftwards_naturality ov s N
  rw [crossLeftwards_tensor] at h
  simp only [stripRight, actFirstRight]
  symm
  calc
    _ = 𝟙 ((M ⊗ N) ⊗ w) ⊗≫ M ◁ ((crossLeftwards ov w N).hom ≫ s ▷ N) ⊗≫ r ▷ (w' ⊗ N) ⊗≫
        M ◁ (crossLeftwards ov w' N).inv ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 ((M ⊗ N) ⊗ w) ⊗≫ M ◁ N ◁ s ⊗≫ M ◁ (crossLeftwards ov A N).hom ▷ w' ⊗≫
        ((M ⊗ A) ◁ (crossLeftwards ov w' N).hom ≫ r ▷ (w' ⊗ N)) ⊗≫
        M ◁ (crossLeftwards ov w' N).inv ⊗≫ 𝟙 _ := by rw [← h]; monoidal
    _ = 𝟙 ((M ⊗ N) ⊗ w) ⊗≫ M ◁ N ◁ s ⊗≫ M ◁ (crossLeftwards ov A N).hom ▷ w' ⊗≫
        r ▷ (N ⊗ w') ⊗≫ M ◁ ((crossLeftwards ov w' N).hom ≫ (crossLeftwards ov w' N).inv) ⊗≫
          𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- A piece on the right of a line is linear for an action whose algebra passes the strands. -/
theorem stripRight_linear [BraidedCategory C] (ov : Bool) {B : C} {r : M ⊗ A ⟶ M} {r' : M ⊗ B ⟶ M}
    (h : r ▷ B ≫ r' = actFirstRight ov r' A ≫ r) (s : w ⟶ A ⊗ w') :
    stripRight r s ▷ B ≫ actFirstRight ov r' w' = actFirstRight ov r' w ≫ stripRight r s := by
  have hn {V V' : C} (g : V ⟶ V') :
      g ▷ B ≫ (crossLeftwards ov B V').hom = (crossLeftwards ov B V).hom ≫ B ◁ g := by
    cases ov <;> simp [crossLeftwards]
  have hs := hn s
  have ht : (crossLeftwards ov B (A ⊗ w')).hom = (α_ A w' B).hom ≫
      A ◁ (crossLeftwards ov B w').hom ≫ (α_ A B w').inv ≫ (crossLeftwards ov B A).hom ▷ w' ≫
        (α_ B A w').hom := by
    cases ov <;> simp [crossLeftwards]
  rw [ht] at hs
  simp only [actFirstRight] at h ⊢
  unfold stripRight
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (s ▷ B) ⊗≫ (r ▷ (w' ⊗ B) ≫ M ◁ (crossLeftwards ov B w').hom) ⊗≫ r' ▷ w' := by
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (s ▷ B) ⊗≫ M ◁ A ◁ (crossLeftwards ov B w').hom ⊗≫ (r ▷ B ≫ r') ▷ w' := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (s ▷ B ≫ (α_ A w' B).hom ≫
      A ◁ (crossLeftwards ov B w').hom ≫ (α_ A B w').inv ≫ (crossLeftwards ov B A).hom ▷ w' ≫
        (α_ B A w').hom) ⊗≫ r' ▷ (A ⊗ w') ⊗≫ r ▷ w' := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (crossLeftwards ov B w).hom ⊗≫ ((M ⊗ B) ◁ s ≫ r' ▷ (A ⊗ w')) ⊗≫ r ▷ w' := by
      rw [hs]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A piece on the right of a line is linear for an action from the left. -/
theorem stripRight_linear_left {B : C} {r : M ⊗ A ⟶ M} {l : B ⊗ M ⟶ M}
    (h : l ▷ A ≫ r = (α_ B M A).hom ≫ B ◁ r ≫ l) (s : w ⟶ A ⊗ w') :
    B ◁ stripRight r s ≫ actFirstLeft l w' = actFirstLeft l w ≫ stripRight r s := by
  simp only [actFirstLeft, stripRight]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (l ▷ w ≫ M ◁ s) ⊗≫ r ▷ w' := by monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ M) ◁ s ⊗≫ (l ▷ A ≫ r) ▷ w' := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

end DefectTQFT
