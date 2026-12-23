/-
Twists in a row of tori with disjoint supports commute.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements

/-!
# Interchange in a row of tori

Automorphisms placed on different parts of a row of tori commute.  A torus is cut open at the
circles of `A ⊗ A` between its copants and its pants, so that the twists of the tubes commute
also with the twists of the segments `m ≫ Δ` on both sides.

## Main results

* `MappingClass.commute_torusAt_neckAt`, `commute_torusAt_joinAt`, `commute_neckAt_joinAt`,
  `commute_joinAt_joinAt`: parts which do not meet.
* `MappingClass.commute_insert_join`, `commute_insert_join'`, `commute_join_join`: neighbours.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

section Whisker

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B}

/-- Whiskering twice is whiskering by the composite. -/
theorem carryHom_beforeHom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (z : Aut h) :
    carryHom (α_ f g h) (beforeHom (f ≫ g) h z) = beforeHom f (g ≫ h) (beforeHom g h z) :=
  Iso.ext (by
    show (α_ f g h).inv ≫ (f ≫ g) ◁ z.hom ≫ (α_ f g h).hom = f ◁ g ◁ z.hom
    simp)

/-- An automorphism of the first two of three 1-cells commutes with one of the third. -/
theorem commute_carry_before_before (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (y : Aut (f ≫ g))
    (z : Aut h) : Commute (carryHom (α_ f g h) (afterHom (f ≫ g) h y))
      (beforeHom f (g ≫ h) (beforeHom g h z)) := by
  rw [← carryHom_beforeHom]
  exact (commute_afterHom_beforeHom (f ≫ g) h y z).map _

end Whisker

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A torus and a neck. -/
theorem commute_torusAt_neckAt (x : Aut (torus D)) (y : Aut (𝟙 D.obj)) :
    ∀ g i j : ℕ, Commute (torusAt D g i x) (neckAt D g j y)
  | _, _, 0 => (commute_neckAt_zero _ _ _ _).symm
  | 0, _, _ + 1 => Commute.one_right _
  | _ + 1, 0, _ + 1 => Commute.one_left _
  | g + 1, 1, _ + 1 => commute_afterHom_beforeHom (torus D) (tower D g) _ _
  | g + 1, i + 2, j + 1 =>
    (commute_torusAt_neckAt x y g (i + 1) j).map (beforeHom (torus D) (tower D g))

/-- A torus and two neighbouring tori not containing it. -/
theorem commute_torusAt_joinAt (x : Aut (torus D)) (y : Aut (torus D ≫ torus D)) :
    ∀ g i j : ℕ, i ≠ j → i ≠ j + 1 → Commute (torusAt D g i x) (joinAt D g j y)
  | 0, _, _, _, _ => Commute.one_left _
  | _ + 1, 0, _, _, _ => Commute.one_left _
  | _ + 1, _ + 1, 0, _, _ => Commute.one_right _
  | g + 1, 1, j + 2, _, _ => commute_afterHom_beforeHom (torus D) (tower D g) _ _
  | g + 1, i + 2, j + 2, h, h' =>
    (commute_torusAt_joinAt x y g (i + 1) (j + 1) (by omega) (by omega)).map
      (beforeHom (torus D) (tower D g))
  | _ + 1, 1, 1, h, _ => absurd rfl h
  | _ + 1, 2, 1, _, h => absurd rfl h
  | 1, _ + 3, 1, _, _ => Commute.one_right _
  | g + 2, i + 3, 1, _, _ =>
    (commute_carry_before_before (torus D) (torus D) (tower D g) y (torusAt D g (i + 1) x)).symm

/-- A neck and two neighbouring tori which it does not separate. -/
theorem commute_neckAt_joinAt (x : Aut (𝟙 D.obj)) (y : Aut (torus D ≫ torus D)) :
    ∀ g i j : ℕ, i ≠ j → Commute (neckAt D g i x) (joinAt D g j y)
  | _, 0, _, _ => commute_neckAt_zero _ _ _ _
  | 0, _ + 1, _, _ => Commute.one_left _
  | _ + 1, _ + 1, 0, _ => Commute.one_right _
  | g + 1, i + 1, j + 2, h =>
    (commute_neckAt_joinAt x y g i (j + 1) (by omega)).map (beforeHom (torus D) (tower D g))
  | _ + 1, 1, 1, h => absurd rfl h
  | 1, _ + 2, 1, _ => Commute.one_right _
  | g + 2, i + 2, 1, _ =>
    (commute_carry_before_before (torus D) (torus D) (tower D g) y (neckAt D g i x)).symm

/-- Two pairs of neighbouring tori without a common torus. -/
theorem commute_joinAt_joinAt (x y : Aut (torus D ≫ torus D)) :
    ∀ g i j : ℕ, i + 1 < j → Commute (joinAt D g i x) (joinAt D g j y)
  | 0, _, _, _ => Commute.one_left _
  | _ + 1, 0, _, _ => Commute.one_left _
  | _ + 1, _ + 1, 0, h => absurd h (by omega)
  | _ + 1, _ + 1, 1, h => absurd h (by omega)
  | g + 1, i + 2, j + 2, h =>
    (commute_joinAt_joinAt x y g (i + 1) (j + 1) (by omega)).map
      (beforeHom (torus D) (tower D g))
  | _ + 1, 1, 2, h => absurd h (by omega)
  | 1, 1, _ + 3, _ => Commute.one_left _
  | g + 2, 1, j + 3, _ =>
    commute_carry_before_before (torus D) (torus D) (tower D g) x (joinAt D g (j + 1) y)

/-- The circles of a torus and the segment after it. -/
theorem commute_insert_join (x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)))
    (Y : Aut (D.mul ≫ D.comul)) :
    ∀ g i : ℕ, Commute (torusAt D g i (insertHom D.comul D.mul x))
      (joinAt D g i (joinHom D Y))
  | 0, _ => Commute.one_left _
  | _ + 1, 0 => Commute.one_left _
  | 1, 1 => Commute.one_right _
  | g + 1, i + 2 => (commute_insert_join x Y g (i + 1)).map (beforeHom (torus D) (tower D g))
  | g + 2, 1 => by
    refine Iso.ext ?_
    show ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Y.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        (D.comul ◁ ((λ_ D.mul).inv ≫ x.hom ▷ D.mul ≫ (λ_ D.mul).hom)) ▷
          (torus D ≫ tower D g) =
      (D.comul ◁ ((λ_ D.mul).inv ≫ x.hom ▷ D.mul ≫ (λ_ D.mul).hom)) ▷
          (torus D ≫ tower D g) ≫
        ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Y.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom)
    generalize Y.hom = Y'
    generalize x.hom = x'
    calc _ = 𝟙 _ ⊗≫
          D.comul ◁ ((𝟙 _ ◁ Y' ≫ x' ▷ (D.mul ≫ D.comul)) ▷ (D.mul ≫ tower D g)) ⊗≫
            𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory

/-- The circles of a torus and the segment before it. -/
theorem commute_insert_join' (x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)))
    (Y : Aut (D.mul ≫ D.comul)) :
    ∀ g i : ℕ, Commute (torusAt D g (i + 1) (insertHom D.comul D.mul x))
      (joinAt D g i (joinHom D Y))
  | 0, _ => Commute.one_left _
  | _ + 1, 0 => Commute.one_right _
  | 1, 1 => Commute.one_right _
  | g + 1, i + 2 => (commute_insert_join' x Y g (i + 1)).map (beforeHom (torus D) (tower D g))
  | g + 2, 1 => by
    refine Iso.ext ?_
    show ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Y.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        torus D ◁ ((D.comul ◁ ((λ_ D.mul).inv ≫ x.hom ▷ D.mul ≫ (λ_ D.mul).hom)) ▷
          tower D g) =
      torus D ◁ ((D.comul ◁ ((λ_ D.mul).inv ≫ x.hom ▷ D.mul ≫ (λ_ D.mul).hom)) ▷
          tower D g) ≫
        ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Y.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom)
    generalize Y.hom = Y'
    generalize x.hom = x'
    calc _ = 𝟙 _ ⊗≫
          D.comul ◁ ((Y' ▷ 𝟙 _ ≫ (D.mul ≫ D.comul) ◁ x') ▷ (D.mul ≫ tower D g)) ⊗≫
            𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

/-- Two neighbouring segments. -/
theorem commute_join_join (X Y : Aut (D.mul ≫ D.comul)) :
    ∀ g i : ℕ, Commute (joinAt D g i (joinHom D X)) (joinAt D g (i + 1) (joinHom D Y))
  | 0, _ => Commute.one_left _
  | _ + 1, 0 => Commute.one_left _
  | 1, 1 => Commute.one_left _
  | 2, 1 => by
    show Commute _ (beforeHom (torus D) (tower D 1) 1)
    rw [map_one]
    exact Commute.one_right _
  | g + 1, i + 2 => (commute_join_join X Y g (i + 1)).map (beforeHom (torus D) (tower D g))
  | g + 3, 1 => by
    refine Iso.ext ?_
    show torus D ◁ ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Y.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ X.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D (g + 1) ≫
          (α_ (torus D) (torus D) (tower D (g + 1))).hom) =
      ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ X.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D (g + 1) ≫
          (α_ (torus D) (torus D) (tower D (g + 1))).hom) ≫
        torus D ◁ ((α_ _ _ _).inv ≫ ((α_ D.comul D.mul (torus D)).hom ≫
        D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Y.hom ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ≫
          (α_ D.comul D.mul (torus D)).inv) ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom)
    generalize Y.hom = Y'
    generalize X.hom = X'
    simp only [tower]
    calc _ = 𝟙 _ ⊗≫
          D.comul ◁ (((D.mul ≫ D.comul) ◁ Y' ≫ X' ▷ (D.mul ≫ D.comul)) ▷
            (D.mul ≫ tower D g)) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory

end BordismPresentation.MappingClass
