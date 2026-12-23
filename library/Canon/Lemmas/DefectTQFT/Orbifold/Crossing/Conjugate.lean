/-
Crossings conjugated by maps of the object.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# Conjugated crossings

A crossing between maps `f : X' ⟶ X` and `g : X ⟶ X'` is a crossing of `X'`; crossing two
strands and bending commute with this when the crossing absorbs `g ≫ f`.

## Main results

* `DefectTQFT.dblCross_conj`.
* `DefectTQFT.SpecialOrbifoldDatum.bendCrossing_conj`, `bendCrossingBar_conj`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' S₁ S₂ S₁' S₂' : C}

/-- Two conjugated crossings, one after the other, are the conjugate of the two crossings. -/
theorem dblCross_conj (a : X ⊗ S₁ ⟶ S₁' ⊗ X) (b : X ⊗ S₂ ⟶ S₂' ⊗ X) (f : X' ⟶ X) (g : X ⟶ X')
    (ha : a ≫ S₁' ◁ (g ≫ f) = a) :
    dblCross (f ▷ S₁ ≫ a ≫ S₁' ◁ g) (f ▷ S₂ ≫ b ≫ S₂' ◁ g) =
      f ▷ (S₁ ⊗ S₂) ≫ dblCross a b ≫ (S₁' ⊗ S₂') ◁ g := by
  conv_rhs => rw [← ha]
  simp [dblCross]

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The bend of a conjugated crossing. -/
theorem bendCrossing_conj (a : X ⊗ D.T ⟶ D.T ⊗ X) (f : X' ⟶ X) (g : X ⟶ X') :
    D.bendCrossing (f ▷ D.T ≫ a ≫ D.T ◁ g) =
      (D.Tᘁ : C) ◁ f ≫ D.bendCrossing a ≫ g ▷ (D.Tᘁ : C) := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (X' ◁ η_ D.T (D.Tᘁ : C) ≫ f ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
          (((D.Tᘁ : C) ⊗ D.T) ◁ g ▷ (D.Tᘁ : C) ≫ ε_ D.T (D.Tᘁ : C) ▷ (X' ⊗ (D.Tᘁ : C))) ⊗≫
            𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange, whisker_exchange]; monoidal

/-- The bend of a conjugated crossing back. -/
theorem bendCrossingBar_conj (a : D.T ⊗ X ⟶ X ⊗ D.T) (f : X' ⟶ X) (g : X ⟶ X') :
    D.bendCrossingBar (D.T ◁ f ≫ a ≫ g ▷ D.T) =
      f ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar a ≫ (D.Tᘁ : C) ◁ g := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ▷ (X' ⊗ (D.Tᘁ : C)) ≫
          ((D.Tᘁ : C) ⊗ D.T) ◁ f ▷ (D.Tᘁ : C)) ⊗≫ (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
          (D.Tᘁ : C) ◁ (g ▷ (D.T ⊗ (D.Tᘁ : C)) ≫ X' ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; monoidal

end SpecialOrbifoldDatum

end DefectTQFT

end
