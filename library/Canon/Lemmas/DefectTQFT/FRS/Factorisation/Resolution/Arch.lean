/-
The arch between two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution

/-!
# The arch between two fields

Two fields joined by an arch of `U` which passes over the line of `V` can be read from their
bends: the bend of the first is closed by an evaluation of `V`, and the bend of the second is
undone by a copairing of `A`.

## Main definitions

* `DefectTQFT.fieldArch`: two fields joined by the arch.
* `DefectTQFT.bendEval`, `DefectTQFT.backEval`: the closings of the bent lines.

## Main results

* `DefectTQFT.leftBend_comp_bendEval`, `DefectTQFT.copairing_comp_rightBend`: the bends undone.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C)
  [FrobeniusObj A] {U U' V V' : C}

/-- The closing of the line of `V` bent up. -/
def bendEval (V V' : C) [ExactPairing V V'] : (A ⊗ V') ⊗ V ⟶ A :=
  (α_ A V' V).hom ≫ A ◁ ε_ V V' ≫ (ρ_ A).hom

/-- The evaluation of a duality from the other side. -/
def backEval (θ : 𝟭 C ≅ 𝟭 C) (V V' : C) [ExactPairing V V'] : V ⊗ V' ⟶ 𝟙_ C :=
  V ◁ θ.inv.app V' ≫ (β_ V' V).inv ≫ ε_ V V'

/-- Two morphisms joined by the arch of `U` over the line of `V`. -/
def fieldArch [ExactPairing U U'] (f : U ⊗ V ⟶ A) (g : U' ⊗ V' ⟶ A) : V ⊗ V' ⟶ A ⊗ A :=
  V ◁ ((λ_ V').inv ≫ η_ U U' ▷ V' ≫ (α_ U U' V').hom ≫ U ◁ g) ≫ (α_ V U A).inv ≫
    ((β_ U V).inv ≫ f) ▷ A

omit [BraidedCategory C] [FrobeniusObj A] in
theorem leftBend_comp_bendEval [ExactPairing V V'] (f : U ⊗ V ⟶ A) :
    leftBend A (V' := V') f ▷ V ≫ bendEval A V V' = f := by
  calc _ = 𝟙 _ ⊗≫ U ◁ η_ V V' ▷ V ⊗≫ (f ▷ (V' ⊗ V) ≫ A ◁ ε_ V V') ⊗≫ 𝟙 _ := by
        simp only [leftBend, bendEval]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (η_ V V' ▷ V ≫ (α_ V V' V).hom ≫ V ◁ ε_ V V') ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = f := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

omit [BraidedCategory C] in
/-- The bend of `U'` and of the ribbon, undone by a pair. -/
theorem copairing_comp_rightBend [ExactPairing U U'] [ExactPairing V V'] (g : U' ⊗ V' ⟶ A) :
    (ρ_ V').inv ≫ V' ◁ FrobeniusNetwork.copairing A ≫ (α_ V' A A).inv ≫
      rightBend A (U := U) g ▷ A =
        (λ_ V').inv ≫ η_ U U' ▷ V' ≫ (α_ U U' V').hom ≫ U ◁ g := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (V' ◁ FrobeniusNetwork.copairing A) ≫ η_ U U' ▷ (V' ⊗ A ⊗ A)) ⊗≫
        U ◁ (g ▷ A ⊗≫ FrobeniusNetwork.pairing A) ▷ A ⊗≫ 𝟙 _ := by
        simp only [rightBend]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ U U' ▷ V' ⊗≫ U ◁ ((U' ⊗ V') ◁ FrobeniusNetwork.copairing A ≫
          g ▷ (A ⊗ A)) ⊗≫ U ◁ FrobeniusNetwork.pairing A ▷ A ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ U U' ▷ V' ⊗≫ U ◁ g ⊗≫ U ◁ (A ◁ FrobeniusNetwork.copairing A ≫
          (α_ A A A).inv ≫ FrobeniusNetwork.pairing A ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [FrobeniusNetwork.whiskerLeft_copairing_pairing]
        monoidal

end DefectTQFT

end
