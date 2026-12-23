/-
A crossing that slides past the vertex, with the line bent.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.CornerClose
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualTau

/-!
# A slide with crossed bent legs

A crossing that slides past the vertex where it is crossed by a braiding turns, when the right
legs are bent across each other, into a formula for the crossing with the line reversed.

## Main definitions

* `FieldTheoryResults.Orbifold.closeBetween`: bending two right legs across each other beside an object.

## Main results

* `FieldTheoryResults.Orbifold.slide_bend`, `FieldTheoryResults.Orbifold.slideBar_bend`: the two formulas.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (ov : Bool)

/-- The inverse crossing past a product. -/
theorem crossLeftwards_pair_inv (A X Y : C) :
    (crossLeftwards ov A (X ⊗ Y)).inv = (α_ A X Y).inv ≫ (crossLeftwards ov A X).inv ▷ Y ≫
      (α_ X A Y).hom ≫ X ◁ (crossLeftwards ov A Y).inv ≫ (α_ X Y A).inv := by
  cases ov <;> simp [crossLeftwards]

/-- The inverse crossing the other way on the other side is the crossing. -/
theorem crossLeftwards_not_inv (A V : C) :
    (crossLeftwards (!ov) A V).inv = (crossLeftwards ov V A).hom := by
  cases ov <;> simp [crossLeftwards]

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {X : C}

/-- Two lines beside `X` with the second input and output bent across each other. -/
def closeBetween (f : D.T ⊗ (X ⊗ D.T) ⟶ D.T ⊗ (X ⊗ D.T)) :
    D.T ⊗ (X ⊗ (D.Tᘁ : C)) ⟶ D.T ⊗ (X ⊗ (D.Tᘁ : C)) :=
  D.T ◁ (X ◁ ((λ_ _).inv ≫ η_ D.T (D.Tᘁ : C) ▷ (D.Tᘁ : C))) ⊗≫
    f ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
      (D.T ⊗ X) ◁ ((crossLeftwards ov D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C)) ⊗≫
        (D.T ⊗ (X ⊗ (D.Tᘁ : C))) ◁ evaluationTwisted θ D.T ≫ (ρ_ _).hom

/-- Crossings of the first line stay outside the bend. -/
theorem closeBetween_conj (a : D.T ⊗ X ⟶ X ⊗ D.T) (f : D.T ⊗ D.T ⟶ D.T ⊗ D.T)
    (b : X ⊗ D.T ⟶ D.T ⊗ X) :
    closeBetween ov D ((α_ D.T X D.T).inv ≫ a ▷ D.T ≫ (α_ X D.T D.T).hom ≫ X ◁ f ≫
        (α_ X D.T D.T).inv ≫ b ▷ D.T ≫ (α_ D.T X D.T).hom) =
      (α_ D.T X (D.Tᘁ : C)).inv ≫ a ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
        X ◁ crossClose ov θ f ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫ b ▷ (D.Tᘁ : C) ≫
          (α_ D.T X (D.Tᘁ : C)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ X) ◁ (η_ D.T (D.Tᘁ : C) ▷ (D.Tᘁ : C)) ≫
          a ▷ ((D.T ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C))) ⊗≫
        X ◁ f ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
        (b ▷ ((D.T ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C)) ≫
          (D.T ⊗ X) ◁ ((crossLeftwards ov D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C) ≫
            (α_ (D.Tᘁ : C) D.T (D.Tᘁ : C)).hom ≫ (D.Tᘁ : C) ◁ evaluationTwisted θ D.T)) ⊗≫
          𝟙 _ := by
      simp only [closeBetween]; monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange (f := b)]; simp only [crossClose]; monoidal

/-- A cup under a crossing is a cup beside the bent crossing. -/
theorem cup_bendCrossing (t : X ⊗ D.T ⟶ D.T ⊗ X) :
    (ρ_ X).inv ≫ X ◁ η_ D.T (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫
        (α_ D.T X (D.Tᘁ : C)).hom =
      (λ_ X).inv ≫ η_ D.T (D.Tᘁ : C) ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
        D.T ◁ D.bendCrossing t := by
  unfold bendCrossing
  symm
  calc
    _ = 𝟙 X ⊗≫ (η_ D.T (D.Tᘁ : C) ▷ (X ⊗ 𝟙_ C) ≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ (X ◁ η_ D.T (D.Tᘁ : C))) ⊗≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ t ▷ (D.Tᘁ : C) ⊗≫
          D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 X ⊗≫ X ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        (η_ D.T (D.Tᘁ : C) ▷ ((X ⊗ D.T) ⊗ (D.Tᘁ : C)) ≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ t ▷ (D.Tᘁ : C)) ⊗≫
          D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 X ⊗≫ X ◁ η_ D.T (D.Tᘁ : C) ⊗≫ t ▷ (D.Tᘁ : C) ⊗≫
        (η_ D.T (D.Tᘁ : C) ▷ D.T ≫ (α_ D.T (D.Tᘁ : C) D.T).hom ≫
          D.T ◁ ε_ D.T (D.Tᘁ : C)) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- A cap over a crossing back is a cap beside the bent crossing back. -/
theorem cap_bendCrossingBar (t' : D.T ⊗ X ⟶ X ⊗ D.T) :
    t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫ X ◁ evaluationTwisted θ D.T =
      (α_ D.T X (D.Tᘁ : C)).hom ≫ D.T ◁ D.bendCrossingBar t' ≫
        (α_ D.T (D.Tᘁ : C) X).inv ≫ evaluationTwisted θ D.T ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  unfold bendCrossingBar
  symm
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ t' ▷ (D.Tᘁ : C) ⊗≫
        ((D.T ⊗ (D.Tᘁ : C)) ◁ (X ◁ evaluationTwisted θ D.T) ≫
          evaluationTwisted θ D.T ▷ (X ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        ((D.T ⊗ (D.Tᘁ : C)) ◁ t' ▷ (D.Tᘁ : C) ≫
          evaluationTwisted θ D.T ▷ ((X ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫
        X ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ TensorCat.coevaluationTwisted θ D.T ≫ (α_ D.T (D.Tᘁ : C) D.T).inv ≫
          evaluationTwisted θ D.T ▷ D.T) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ t' ▷ (D.Tᘁ : C) ⊗≫
        X ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag D.isRibbon]; monoidal

/-- The bend beside a crossing and a braiding is the bent crossing beside the bend. -/
theorem closeBetween_crossing (t : X ⊗ D.T ⟶ D.T ⊗ X) (f : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    closeBetween ov D (D.T ◁ t ≫ (α_ D.T D.T X).inv ≫ f ▷ X ≫ (α_ D.T D.T X).hom ≫
        D.T ◁ (crossLeftwards ov D.T X).inv) =
      D.T ◁ (crossLeftwards ov (D.Tᘁ : C) X).hom ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫
        crossClose ov θ f ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫ D.T ◁ D.bendCrossing t := by
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ ((ρ_ X).inv ≫ X ◁ η_ D.T (D.Tᘁ : C) ≫
          (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫ (α_ D.T X (D.Tᘁ : C)).hom) ▷
            (D.Tᘁ : C) ⊗≫
        f ▷ (X ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
        D.T ◁ ((α_ D.T X (D.Tᘁ : C)).inv ≫
          (crossLeftwards ov D.T X).inv ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
          X ◁ (crossLeftwards ov D.T (D.Tᘁ : C)).inv ≫ (α_ X (D.Tᘁ : C) D.T).inv) ▷
            (D.Tᘁ : C) ⊗≫
        (D.T ⊗ (X ⊗ (D.Tᘁ : C))) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      simp only [closeBetween]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ X ▷ (D.Tᘁ : C) ⊗≫
        ((D.T ⊗ D.T) ◁ (D.bendCrossing t ▷ (D.Tᘁ : C)) ≫
          f ▷ ((X ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C))) ⊗≫
        D.T ◁ (crossLeftwards ov D.T (X ⊗ (D.Tᘁ : C))).inv ▷ (D.Tᘁ : C) ⊗≫
        (D.T ⊗ (X ⊗ (D.Tᘁ : C))) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [cup_bendCrossing, crossLeftwards_pair_inv]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ X ▷ (D.Tᘁ : C) ⊗≫
        f ▷ (((D.Tᘁ : C) ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
        D.T ◁ ((crossLeftwards ov D.T ((D.Tᘁ : C) ⊗ X)).inv ≫
          D.bendCrossing t ▷ D.T) ▷ (D.Tᘁ : C) ⊗≫
        (D.T ⊗ (X ⊗ (D.Tᘁ : C))) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← crossLeftwards_inv_natural_snd]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ X ▷ (D.Tᘁ : C) ⊗≫
        f ▷ (((D.Tᘁ : C) ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
        D.T ◁ (crossLeftwards ov D.T (D.Tᘁ : C)).inv ▷ X ▷ (D.Tᘁ : C) ⊗≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ ((crossLeftwards ov D.T X).inv ▷ (D.Tᘁ : C) ≫
          (α_ X D.T (D.Tᘁ : C)).hom ≫ X ◁ evaluationTwisted θ D.T) ⊗≫
        D.T ◁ D.bendCrossing t ⊗≫ 𝟙 _ := by
      have e : D.bendCrossing t ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
          (X ⊗ (D.Tᘁ : C)) ◁ evaluationTwisted θ D.T =
          ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ≫ D.bendCrossing t ▷ 𝟙_ C :=
        (whisker_exchange _ _).symm
      calc
        _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ X ▷ (D.Tᘁ : C) ⊗≫
            f ▷ (((D.Tᘁ : C) ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
            D.T ◁ (crossLeftwards ov D.T ((D.Tᘁ : C) ⊗ X)).inv ▷ (D.Tᘁ : C) ⊗≫
            D.T ◁ (D.bendCrossing t ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
              (X ⊗ (D.Tᘁ : C)) ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [e, crossLeftwards_pair_inv]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ X ▷ (D.Tᘁ : C) ⊗≫
        (f ▷ ((D.Tᘁ : C) ⊗ (X ⊗ (D.Tᘁ : C))) ≫
        (D.T ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ (crossLeftwards ov (D.Tᘁ : C) X).hom)) ⊗≫
        D.T ◁ ((crossLeftwards ov D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C) ≫
          (α_ (D.Tᘁ : C) D.T (D.Tᘁ : C)).hom ≫
            (D.Tᘁ : C) ◁ evaluationTwisted θ D.T) ▷ X ⊗≫
        D.T ◁ D.bendCrossing t ⊗≫ 𝟙 _ := by
      rw [cap_pass]
      calc
        _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ X ▷ (D.Tᘁ : C) ⊗≫
            f ▷ (((D.Tᘁ : C) ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
            D.T ◁ ((crossLeftwards ov D.T (D.Tᘁ : C)).inv ▷ (X ⊗ (D.Tᘁ : C)) ≫
              ((D.Tᘁ : C) ⊗ D.T) ◁ (crossLeftwards ov (D.Tᘁ : C) X).hom) ⊗≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ evaluationTwisted θ D.T ▷ X ⊗≫
            D.T ◁ D.bendCrossing t ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ (crossLeftwards ov (D.Tᘁ : C) X).hom) ⊗≫
        f ▷ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ X)) ⊗≫
        D.T ◁ ((crossLeftwards ov D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C) ≫
          (α_ (D.Tᘁ : C) D.T (D.Tᘁ : C)).hom ≫
            (D.Tᘁ : C) ◁ evaluationTwisted θ D.T) ▷ X ⊗≫
        D.T ◁ D.bendCrossing t ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := f)]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [crossClose]; monoidal

/-- The bend beside a braiding and a crossing back is the bend beside the bent crossing back. -/
theorem closeBetween_crossingBar (t' : D.T ⊗ X ⟶ X ⊗ D.T) (f : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    closeBetween (!ov) D (D.T ◁ (crossLeftwards ov D.T X).hom ≫ (α_ D.T D.T X).inv ≫ f ▷ X ≫
        (α_ D.T D.T X).hom ≫ D.T ◁ t') =
      D.T ◁ D.bendCrossingBar t' ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫ crossClose (!ov) θ f ▷ X ≫
        (α_ D.T (D.Tᘁ : C) X).hom ≫ D.T ◁ (crossLeftwards ov (D.Tᘁ : C) X).inv := by
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ ((X ◁ η_ D.T (D.Tᘁ : C)) ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫
          (crossLeftwards ov D.T X).hom ▷ (D.Tᘁ : C) ≫ (α_ D.T X (D.Tᘁ : C)).hom) ▷
            (D.Tᘁ : C) ⊗≫
        f ▷ (X ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
        D.T ◁ t' ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
        (D.T ⊗ X) ◁ ((crossLeftwards (!ov) D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C) ≫
          (α_ (D.Tᘁ : C) D.T (D.Tᘁ : C)).hom ≫
            (D.Tᘁ : C) ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      simp only [closeBetween]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ X) ▷ (D.Tᘁ : C) ⊗≫
        ((D.T ⊗ D.T) ◁ ((crossLeftwards ov (D.Tᘁ : C) X).inv ▷ (D.Tᘁ : C)) ≫
          f ▷ ((X ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C))) ⊗≫
        D.T ◁ (t' ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ≫
          (X ⊗ D.T) ◁ (crossLeftwards ov (D.Tᘁ : C) (D.Tᘁ : C)).inv) ⊗≫
        (D.T ⊗ X) ◁ evaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [cup_pass, cap_pass, crossLeftwards_not]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ X) ▷ (D.Tᘁ : C) ⊗≫
        f ▷ (((D.Tᘁ : C) ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
        (D.T ⊗ D.T) ◁ (crossLeftwards ov (D.Tᘁ : C) (X ⊗ (D.Tᘁ : C))).inv ⊗≫
        D.T ◁ (t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
          X ◁ evaluationTwisted θ D.T) ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := t'), whisker_exchange, crossLeftwards_pair_inv]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ X) ▷ (D.Tᘁ : C) ⊗≫
        f ▷ (((D.Tᘁ : C) ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
        (D.T ⊗ D.T) ◁ ((crossLeftwards ov (D.Tᘁ : C) (X ⊗ (D.Tᘁ : C))).inv ≫
          D.bendCrossingBar t' ▷ (D.Tᘁ : C)) ⊗≫
        D.T ◁ evaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [cap_bendCrossingBar]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ D.bendCrossingBar t') ⊗≫
        f ▷ (((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗ X) ⊗≫
        (D.T ⊗ D.T) ◁ (crossLeftwards ov (D.Tᘁ : C) (D.Tᘁ : C)).inv ▷ X ⊗≫
        D.T ◁ ((D.T ⊗ (D.Tᘁ : C)) ◁ (crossLeftwards ov (D.Tᘁ : C) X).inv ≫
          evaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C))) ⊗≫ 𝟙 _ := by
      rw [← crossLeftwards_inv_natural_snd, crossLeftwards_pair_inv]
      calc
        _ = 𝟙 _ ⊗≫ D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ X) ▷ (D.Tᘁ : C) ⊗≫
            (f ▷ ((D.Tᘁ : C) ⊗ (X ⊗ (D.Tᘁ : C))) ≫
              (D.T ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ D.bendCrossingBar t')) ⊗≫
            (D.T ⊗ D.T) ◁ (crossLeftwards ov (D.Tᘁ : C) (D.Tᘁ : C)).inv ▷ X ⊗≫
            D.T ◁ ((D.T ⊗ (D.Tᘁ : C)) ◁ (crossLeftwards ov (D.Tᘁ : C) X).inv ≫
              evaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C))) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange (f := f)]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ D.bendCrossingBar t' ⊗≫
        D.T ◁ (η_ D.T (D.Tᘁ : C) ▷ ((D.Tᘁ : C) ⊗ X)) ⊗≫
        (f ▷ (((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗ X) ≫
          (D.T ⊗ D.T) ◁ ((crossLeftwards ov (D.Tᘁ : C) (D.Tᘁ : C)).inv ▷ X)) ⊗≫
        D.T ◁ evaluationTwisted θ D.T ▷ ((D.Tᘁ : C) ⊗ X) ⊗≫
        D.T ◁ (crossLeftwards ov (D.Tᘁ : C) X).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := η_ D.T (D.Tᘁ : C)),
        whisker_exchange (f := evaluationTwisted θ D.T)]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, crossClose_eq, crossLeftwards_not]
      monoidal

variable {P : BimoduleStructure D.A D.A X} {i : Fin 2} {t : X ⊗ D.T ⟶ D.T ⊗ X}
  {t' : D.T ⊗ X ⟶ X ⊗ D.T}

/-- The contraction above a crossing on one line moves to the two lines. -/
theorem above_crossing_pass (h : D.IsCrossing P i t) :
    (α_ D.T X D.T).inv ≫ contraction (D.actAt i) P.actLeft ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ t =
      D.T ◁ t ≫ (α_ D.T D.T X).inv ≫ contraction (D.actAt i) D.bimodule.actLeft ▷ X ≫
        (α_ D.T D.T X).hom := by
  have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
    h.left.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  exact e.symm

/-- The contraction below a crossing on the second line moves to the two lines. -/
theorem below_crossing_pass (h : D.IsCrossing P i t) :
    X ◁ contraction (D.actAt i) D.bimodule.actLeft ≫ (α_ X D.T D.T).inv ≫ t ▷ D.T =
      (α_ X D.T D.T).inv ≫ t ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ contraction P.actRight D.bimodule.actLeft ≫ (α_ D.T X D.T).inv := by
  have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) h.right.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  rw [← cancel_epi (α_ X D.T D.T).hom, Iso.hom_inv_id_assoc, e]

/-- A slide, as one crossing between the two forms of another. -/
theorem slide_mixed (h : D.IsCrossing P i t) (st : t' ≫ t = contraction (D.actAt i) P.actLeft)
    (hS : dblCross t t ≫ vertexAt D i ▷ X =
      X ◁ vertexAt D i ≫ dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom) :
    D.T ◁ t ≫ (α_ D.T D.T X).inv ≫ vertexAt D i ▷ X ≫ (α_ D.T D.T X).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T X).inv =
      (α_ D.T X D.T).inv ≫ t' ▷ D.T ≫ (α_ X D.T D.T).hom ≫ X ◁ vertexAt D i ≫
        (α_ X D.T D.T).inv ≫ t ▷ D.T ≫ (α_ D.T X D.T).hom := by
  have e : (α_ X D.T D.T).inv ≫ t ▷ D.T ≫ (α_ D.T X D.T).hom =
      dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ (α_ D.T D.T X).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T X).inv := by simp [dblCross]
  rw [e, ← reassoc_of% hS]
  simp only [dblCross, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, st, reassoc_of% above_crossing_pass D h,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, contraction_vertexAt]

/-- The other slide, as a braiding between the two forms of a crossing. -/
theorem slideBar_mixed (h : D.IsCrossing P i t) (h' : D.IsCrossingBar P i t')
    (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft)
    (st : t' ≫ t = contraction (D.actAt i) P.actLeft)
    (hS' : dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
      X ◁ vertexAt D i.rev ≫ dblCross t t) :
    D.T ◁ (crossLeftwards (decide (i = 0)) D.T X).hom ≫ (α_ D.T D.T X).inv ≫
        vertexAt D i.rev ▷ X ≫ (α_ D.T D.T X).hom ≫ D.T ◁ t' =
      (α_ D.T X D.T).inv ≫ t' ▷ D.T ≫ (α_ X D.T D.T).hom ≫ X ◁ vertexAt D i.rev ≫
        (α_ X D.T D.T).inv ≫ t ▷ D.T ≫ (α_ D.T X D.T).hom := by
  have e : X ◁ vertexAt D i.rev ≫ (α_ X D.T D.T).inv ≫ t ▷ D.T ≫ (α_ D.T X D.T).hom =
      X ◁ vertexAt D i.rev ≫ dblCross t t ≫ (α_ D.T D.T X).hom ≫ D.T ◁ t' := by
    simp only [dblCross, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ts]
    conv_lhs => rw [← vertexAt_contraction D i, MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% below_crossing_pass D h]
    simp
  have pass : (α_ D.T X D.T).inv ≫ contraction (D.actAt i) P.actLeft ▷ D.T ≫
      (α_ D.T X D.T).hom ≫ D.T ◁ (crossLeftwards (decide (i = 0)) D.T X).hom ≫
      (α_ D.T D.T X).inv ≫ vertexAt D i.rev ▷ X =
      D.T ◁ (crossLeftwards (decide (i = 0)) D.T X).hom ≫ (α_ D.T D.T X).inv ≫
        vertexAt D i.rev ▷ X ≫ (α_ D.T D.T X).hom ≫
          D.T ◁ contraction (D.actAt i) P.actLeft ≫ (α_ D.T D.T X).inv := by
    have e := contraction_natural (g := 𝟙 X) (l := P.actLeft) (l' := P.actLeft)
      (vertexAt_right D i) (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, DefectTQFT.contraction_actFirstRight,
      Category.assoc] at e
    simp only [crossLeftwards_not, crossLeftwards_not_inv] at e
    rw [e]
    simp
  rw [e, ← reassoc_of% hS']
  simp only [dblCross, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, st, reassoc_of% pass, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, h'.above_comp]

/-- A slide with the legs bent: the bent crossing, conjugated. -/
theorem slide_bend (h : D.IsCrossing P i t) (st : t' ≫ t = contraction (D.actAt i) P.actLeft)
    (hS : dblCross t t ≫ vertexAt D i ▷ X =
      X ◁ vertexAt D i ≫ dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom) :
    D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫
        cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫ D.T ◁ D.bendCrossing t =
      (α_ D.T X (D.Tᘁ : C)).inv ≫ t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
        X ◁ cornerAt D i ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫
          (α_ D.T X (D.Tᘁ : C)).hom := by
  rw [cornerAt, ← closeBetween_crossing, ← closeBetween_conj, slide_mixed D h st hS]

/-- The other slide with the legs bent: the bent crossing back, conjugated. -/
theorem slideBar_bend (h : D.IsCrossing P i t) (h' : D.IsCrossingBar P i t')
    (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft)
    (st : t' ≫ t = contraction (D.actAt i) P.actLeft)
    (hS' : dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
      X ◁ vertexAt D i.rev ≫ dblCross t t) :
    D.T ◁ D.bendCrossingBar t' ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i.rev ▷ X ≫
        (α_ D.T (D.Tᘁ : C) X).hom ≫
          D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv =
      (α_ D.T X (D.Tᘁ : C)).inv ≫ t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
        X ◁ cornerAt D i.rev ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫
          (α_ D.T X (D.Tᘁ : C)).hom := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  rw [cornerAt, hd, ← closeBetween_crossingBar, ← closeBetween_conj,
    slideBar_mixed D h h' ts st hS']

end FieldTheoryResults.Orbifold

end
