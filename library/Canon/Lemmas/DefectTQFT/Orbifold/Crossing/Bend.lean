/-
Bent crossings of pairs.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands
import Canon.Lemmas.ModifiedTrace.TwistedDuality

/-!
# Bent crossings of pairs

Bending the strand of the crossing of a pair gives the bent crossings one after the other, as the
zigzags straighten the strand between them.  For the second bend the zigzag is that of the
twisted duality, which is one for a ribbon twist.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.bendCrossing_crossPair`.
* `DefectTQFT.SpecialOrbifoldDatum.bendCrossingBar_crossPairBar`.
* `DefectTQFT.twisted_zigzag`, `DefectTQFT.twisted_zigzag'`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable {X Y T S : C}

/-- Bends of two crossings, one after the other, joined by a zigzag. -/
theorem bendRight_pair {e : S ⊗ T ⟶ 𝟙_ C} {h : 𝟙_ C ⟶ T ⊗ S}
    (zig : h ▷ T ≫ (α_ T S T).hom ≫ T ◁ e = (λ_ T).hom ≫ (ρ_ T).inv)
    (a : X ⊗ T ⟶ T ⊗ X) (b : Y ⊗ T ⟶ T ⊗ Y) :
    crossPairBar
        ((ρ_ _).inv ≫ (S ⊗ X) ◁ h ⊗≫ S ◁ a ▷ S ⊗≫ e ▷ (X ⊗ S) ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ (S ⊗ Y) ◁ h ⊗≫ S ◁ b ▷ S ⊗≫ e ▷ (Y ⊗ S) ≫ (λ_ _).hom) =
      (ρ_ _).inv ≫ (S ⊗ X ⊗ Y) ◁ h ⊗≫ S ◁ crossPair a b ▷ S ⊗≫
        e ▷ ((X ⊗ Y) ⊗ S) ≫ (λ_ _).hom := by
  simp only [crossPairBar, crossPair]
  calc
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ (h ▷ Y) ⊗≫ S ◁ a ▷ (S ⊗ Y) ⊗≫
        (e ▷ (X ⊗ ((S ⊗ Y) ⊗ 𝟙_ C)) ≫ 𝟙_ C ◁ (X ◁ ((S ⊗ Y) ◁ h ⊗≫ S ◁ b ▷ S ⊗≫ e ▷ (Y ⊗ S)))) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ (h ▷ Y) ⊗≫
        S ◁ (a ▷ ((S ⊗ Y) ⊗ 𝟙_ C) ≫
            (T ⊗ X) ◁ ((S ⊗ Y) ◁ h ⊗≫ S ◁ b ▷ S ⊗≫ e ▷ (Y ⊗ S))) ⊗≫
          e ▷ (X ⊗ (Y ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ ((h ▷ (Y ⊗ 𝟙_ C) ≫ (T ⊗ S) ◁ (Y ◁ h)) ⊗≫
          (T ⊗ S) ◁ b ▷ S ⊗≫ T ◁ e ▷ (Y ⊗ S)) ⊗≫
        S ◁ a ▷ (Y ⊗ S) ⊗≫ e ▷ (X ⊗ (Y ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ (Y ◁ h ⊗≫
          (h ▷ ((Y ⊗ T) ⊗ S) ≫ (T ⊗ S) ◁ b ▷ S) ⊗≫ T ◁ e ▷ (Y ⊗ S)) ⊗≫
        S ◁ a ▷ (Y ⊗ S) ⊗≫ e ▷ (X ⊗ (Y ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ (Y ◁ h ⊗≫ b ▷ S ⊗≫
          (h ▷ T ≫ (α_ T S T).hom ≫ T ◁ e) ▷ (Y ⊗ S)) ⊗≫
        S ◁ a ▷ (Y ⊗ S) ⊗≫ e ▷ (X ⊗ (Y ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [zig]; monoidal

/-- The other bends of two crossings back, joined by a zigzag. -/
theorem bendLeft_pair {e : T ⊗ S ⟶ 𝟙_ C} {h : 𝟙_ C ⟶ S ⊗ T}
    (zig : T ◁ h ≫ (α_ T S T).inv ≫ e ▷ T = (ρ_ T).hom ≫ (λ_ T).inv)
    (a : T ⊗ X ⟶ X ⊗ T) (b : T ⊗ Y ⟶ Y ⊗ T) :
    crossPair
        ((λ_ _).inv ≫ h ▷ (X ⊗ S) ⊗≫ S ◁ a ▷ S ⊗≫ (S ⊗ X) ◁ e ≫ (ρ_ _).hom)
        ((λ_ _).inv ≫ h ▷ (Y ⊗ S) ⊗≫ S ◁ b ▷ S ⊗≫ (S ⊗ Y) ◁ e ≫ (ρ_ _).hom) =
      (λ_ _).inv ≫ h ▷ ((X ⊗ Y) ⊗ S) ⊗≫ S ◁ crossPairBar a b ▷ S ⊗≫
        (S ⊗ X ⊗ Y) ◁ e ≫ (ρ_ _).hom := by
  simp only [crossPairBar, crossPair]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (X ◁ (h ▷ (Y ⊗ S) ⊗≫ S ◁ b ▷ S ⊗≫ (S ⊗ Y) ◁ e)) ≫
          h ▷ (X ⊗ ((S ⊗ Y) ⊗ 𝟙_ C))) ⊗≫
        S ◁ a ▷ S ▷ Y ⊗≫ (S ⊗ X) ◁ e ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ h ▷ (X ⊗ Y ⊗ S) ⊗≫
        S ◁ ((T ⊗ X) ◁ (h ▷ (Y ⊗ S) ⊗≫ S ◁ b ▷ S ⊗≫ (S ⊗ Y) ◁ e) ≫
          a ▷ ((S ⊗ Y) ⊗ 𝟙_ C)) ⊗≫ (S ⊗ X) ◁ e ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ h ▷ (X ⊗ Y ⊗ S) ⊗≫ S ◁ a ▷ (Y ⊗ S) ⊗≫
        (S ⊗ X) ◁ (T ◁ h ▷ (Y ⊗ S) ⊗≫ ((T ⊗ S) ◁ (b ▷ S) ≫ e ▷ ((Y ⊗ T) ⊗ S)) ⊗≫
          Y ◁ e) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; calc
        _ = 𝟙 _ ⊗≫ h ▷ (X ⊗ Y ⊗ S) ⊗≫ S ◁ a ▷ (Y ⊗ S) ⊗≫
            (S ⊗ X) ◁ (T ◁ h ▷ (Y ⊗ S) ⊗≫ (T ⊗ S) ◁ (b ▷ S) ⊗≫
              ((T ⊗ S) ◁ (Y ◁ e) ≫ e ▷ (Y ⊗ 𝟙_ C))) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ h ▷ (X ⊗ Y ⊗ S) ⊗≫ S ◁ a ▷ (Y ⊗ S) ⊗≫
        (S ⊗ X) ◁ ((T ◁ h ≫ (α_ T S T).inv ≫ e ▷ T) ▷ (Y ⊗ S) ⊗≫ b ▷ S ⊗≫ Y ◁ e) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [zig]; monoidal

end Bend

section Twisted

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The second zigzag of the twisted duality. -/
theorem twisted_zigzag (hθ : TensorCat.IsRibbon θ) (T : C) :
    T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T (Tᘁ : C) T).inv ≫ evaluationTwisted θ T ▷ T =
      (ρ_ T).hom ≫ (λ_ T).inv := by
  let p := TensorCat.twistedPairing θ T
  have hc : TensorCat.coevaluationTwisted θ T = @ExactPairing.coevaluation C _ _ (Tᘁ : C) T p :=
    ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ T
  have he : evaluationTwisted θ T = @ExactPairing.evaluation C _ _ (Tᘁ : C) T p := by
    simp [p, evaluationTwisted, Pivotal.twistedSwap_evaluation,
      Pivotal.swapEvaluation]
  rw [hc, he]
  exact @ExactPairing.coevaluation_evaluation C _ _ (Tᘁ : C) T p

/-- The first zigzag of the twisted duality. -/
theorem twisted_zigzag' (hθ : TensorCat.IsRibbon θ) (T : C) :
    TensorCat.coevaluationTwisted θ T ▷ (Tᘁ : C) ≫ (α_ (Tᘁ : C) T (Tᘁ : C)).hom ≫
      (Tᘁ : C) ◁ evaluationTwisted θ T = (λ_ (Tᘁ : C)).hom ≫ (ρ_ (Tᘁ : C)).inv := by
  let p := TensorCat.twistedPairing θ T
  have hc : TensorCat.coevaluationTwisted θ T = @ExactPairing.coevaluation C _ _ (Tᘁ : C) T p :=
    ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ T
  have he : evaluationTwisted θ T = @ExactPairing.evaluation C _ _ (Tᘁ : C) T p := by
    simp [p, evaluationTwisted, Pivotal.twistedSwap_evaluation,
      Pivotal.swapEvaluation]
  rw [hc, he]
  exact @ExactPairing.evaluation_coevaluation C _ _ (Tᘁ : C) T p

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ) {X Y : C}

/-- A bent crossing of a pair is the bent crossings one after the other. -/
theorem bendCrossing_crossPair (a : X ⊗ D.T ⟶ D.T ⊗ X) (b : Y ⊗ D.T ⟶ D.T ⊗ Y) :
    D.bendCrossing (crossPair a b) = crossPairBar (D.bendCrossing a) (D.bendCrossing b) := by
  rw [bendCrossing, bendCrossing, bendCrossing,
    bendRight_pair (ExactPairing.evaluation_coevaluation D.T (D.Tᘁ : C))]
  monoidal

/-- A bent crossing back of a pair is the bent crossings back one after the other. -/
theorem bendCrossingBar_crossPairBar (hθ : TensorCat.IsRibbon θ)
    (a : D.T ⊗ X ⟶ X ⊗ D.T) (b : D.T ⊗ Y ⟶ Y ⊗ D.T) :
    D.bendCrossingBar (crossPairBar a b) =
      crossPair (D.bendCrossingBar a) (D.bendCrossingBar b) := by
  rw [bendCrossingBar, bendCrossingBar, bendCrossingBar, bendLeft_pair (twisted_zigzag hθ D.T)]
  monoidal

end SpecialOrbifoldDatum

end Twisted

end DefectTQFT

end
