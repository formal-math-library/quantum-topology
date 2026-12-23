/-
Lines that pass the turns of a move.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bends beside crossings

A strand that crosses both legs of a turn crosses none, and a bent vertex followed by the turn is
the vertex with a crossing.

## Main results

* `FieldTheoryResults.Orbifold.whiskerLeft_braiding_pair`, `whiskerLeft_braiding_inv_pair`: passing a turn.
* `FieldTheoryResults.Orbifold.coevaluation_crossedCup`: a bent vertex after a turn.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand that passes over both ends of a turn passes it. -/
theorem whiskerLeft_braiding_pair {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (V : C) :
    V ◁ c ≫ (α_ V X Y).inv ≫ (β_ V X).hom ▷ Y ≫ (α_ X V Y).hom ≫ X ◁ (β_ V Y).hom =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V ≫ (α_ X Y V).hom := by
  have h : V ◁ c ≫ (β_ V (X ⊗ Y)).hom = (β_ V (𝟙_ C)).hom ≫ c ▷ V :=
    BraidedCategory.braiding_naturality_right V c
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h' := congrArg (· ≫ (α_ X Y V).hom) h
  simpa using h'

/-- A strand that passes under both ends of a turn passes it. -/
theorem whiskerLeft_braiding_inv_pair {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (V : C) :
    V ◁ c ≫ (α_ V X Y).inv ≫ (β_ X V).inv ▷ Y ≫ (α_ X V Y).hom ≫ X ◁ (β_ Y V).inv =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V ≫ (α_ X Y V).hom := by
  have h : V ◁ c ≫ (β_ (X ⊗ Y) V).inv = (β_ (𝟙_ C) V).inv ≫ c ▷ V :=
    BraidedCategory.braiding_inv_naturality_right V c
  rw [braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at h
  have h' := congrArg (· ≫ (α_ X Y V).hom) h
  simpa using h'

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A vertex with its second input bent, after a turn of its second output. -/
theorem coevaluation_crossedCup (hθ : TensorCat.IsRibbon θ) {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    (ρ_ T).inv ≫ T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T (Tᘁ : C) T).inv ≫
        crossedCup θ f ▷ T ≫ (α_ T (Tᘁ : C) T).hom =
      (ρ_ T).inv ≫ T ◁ η_ T (Tᘁ : C) ≫ (α_ T T (Tᘁ : C)).inv ≫ f ▷ (Tᘁ : C) ≫
        (α_ T T (Tᘁ : C)).hom ≫ T ◁ (β_ T (Tᘁ : C)).hom := by
  let T' : C := (Tᘁ : C)
  let c := TensorCat.coevaluationTwisted θ T
  have hpass : T' ◁ c ≫ (α_ T' T' T).inv ≫ (β_ T' T').inv ▷ T ≫ (α_ T' T' T).hom =
      (ρ_ T').hom ≫ (λ_ T').inv ≫ c ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ (β_ T T').hom := by
    rw [← reassoc_of% whiskerLeft_braiding_inv_pair c T', ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id]
    simp [T']
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (𝟙_ C ◁ c ≫ η_ T T' ▷ (T' ⊗ T)) ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ▷ T ⊗≫
        f ▷ (T' ⊗ T') ▷ T ⊗≫ T ◁ evaluationTwisted θ T ▷ (T' ⊗ T) ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      simp only [crossedCup, c, T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫
        (T ⊗ T) ◁ (T' ◁ c ≫ (α_ T' T' T).inv ≫ (β_ T' T').inv ▷ T ≫ (α_ T' T' T).hom) ⊗≫
        f ▷ (T' ⊗ T') ▷ T ⊗≫ T ◁ evaluationTwisted θ T ▷ (T' ⊗ T) ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫ ((T ⊗ T) ◁ (c ▷ T') ⊗≫
          (T ⊗ T) ◁ (T' ◁ (β_ T T').hom) ≫ f ▷ (T' ⊗ (T' ⊗ T))) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (T' ⊗ T) ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [hpass]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫ ((T ⊗ T) ◁ (c ▷ T') ≫ f ▷ ((T' ⊗ T) ⊗ T')) ⊗≫
        T ◁ ((T ⊗ T') ◁ (β_ T T').hom ≫ evaluationTwisted θ T ▷ (T' ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫ f ▷ T' ⊗≫
        T ◁ (T ◁ c ≫ (α_ T T' T).inv ≫ evaluationTwisted θ T ▷ T) ▷ T' ⊗≫
          T ◁ (β_ T T').hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange (evaluationTwisted θ T)]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

end FieldTheoryResults.Orbifold

end
