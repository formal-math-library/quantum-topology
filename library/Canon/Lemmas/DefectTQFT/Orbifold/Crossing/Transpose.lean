/-
Transposes of crossings along a pairing.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend
import Canon.Lemmas.DefectTQFT.Orbifold.CanonicalStructure

/-!
# Transposes of crossings

A crossing `Q ⊗ X ⟶ X ⊗ Q'` bent along a pairing of `X` with `S` is a crossing
`S ⊗ Q ⟶ Q' ⊗ S`.

## Main results

* `DefectTQFT.transpose`, `transposeBack`: the two bends, undoing each other.
* `DefectTQFT.transpose_evaluation`, `transpose_hom_ext`: the characterisation by evaluations.
* `DefectTQFT.transpose_crossPair`, `transpose_braiding`: pairs and braidings.
* `DefectTQFT.rightMate_transpose`, `rightMate_transpose'`: mates of crossings.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory BraidedCategory Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Q Q' R : C}

section Defs

variable (X S : C)

/-- A crossing of `X` bent along a pairing of `X` with `S`. -/
def transpose [ExactPairing X S] (f : Q ⊗ X ⟶ X ⊗ Q') : S ⊗ Q ⟶ Q' ⊗ S :=
  (ρ_ _).inv ≫ (S ⊗ Q) ◁ η_ X S ⊗≫ S ◁ f ▷ S ⊗≫ ε_ X S ▷ (Q' ⊗ S) ≫ (λ_ _).hom

/-- A crossing of `X` bent along a pairing of `S` with `X`. -/
def transposeBack [ExactPairing S X] (f : X ⊗ Q ⟶ Q' ⊗ X) : Q ⊗ S ⟶ S ⊗ Q' :=
  (λ_ _).inv ≫ η_ S X ▷ (Q ⊗ S) ⊗≫ S ◁ f ▷ S ⊗≫ (S ⊗ Q') ◁ ε_ S X ≫ (ρ_ _).hom

end Defs

variable {X S : C} [ExactPairing X S]

/-- The evaluation pairs a transpose with the crossing. -/
@[reassoc]
theorem transpose_evaluation (f : Q ⊗ X ⟶ X ⊗ Q') :
    transpose X S f ▷ X ≫ (α_ Q' S X).hom ≫ Q' ◁ ε_ X S =
      (α_ S Q X).hom ≫ S ◁ f ≫ (α_ S X Q').inv ≫ ε_ X S ▷ Q' ≫ (λ_ Q').hom ≫ (ρ_ Q').inv := by
  unfold transpose
  calc
    _ = 𝟙 _ ⊗≫ (S ⊗ Q) ◁ η_ X S ▷ X ⊗≫ S ◁ f ▷ (S ⊗ X) ⊗≫
        (ε_ X S ▷ (Q' ⊗ (S ⊗ X)) ≫ 𝟙_ C ◁ (Q' ◁ ε_ X S)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ Q) ◁ η_ X S ▷ X ⊗≫ S ◁ (f ▷ (S ⊗ X) ≫ (X ⊗ Q') ◁ ε_ X S) ⊗≫
          ε_ X S ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (S ⊗ Q) ◁ (η_ X S ▷ X ≫ (α_ X S X).hom ≫ X ◁ ε_ X S) ⊗≫ S ◁ f ⊗≫
          ε_ X S ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Maps into a dual beside another object agree when their pairings do. -/
theorem transpose_hom_ext {g g' : R ⟶ Q' ⊗ S}
    (h : g ▷ X ≫ (α_ Q' S X).hom ≫ Q' ◁ ε_ X S = g' ▷ X ≫ (α_ Q' S X).hom ≫ Q' ◁ ε_ X S) :
    g = g' := by
  have key : ∀ g : R ⟶ Q' ⊗ S, g = (ρ_ R).inv ≫ R ◁ η_ X S ≫ (α_ R X S).inv ≫
      (g ▷ X ≫ (α_ Q' S X).hom ≫ Q' ◁ ε_ X S) ▷ S ⊗≫ 𝟙 (Q' ⊗ S) := fun g => by
    symm
    calc
      _ = 𝟙 R ⊗≫ (R ◁ η_ X S ≫ g ▷ (X ⊗ S)) ⊗≫ Q' ◁ ε_ X S ▷ S ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 R ⊗≫ g ⊗≫ Q' ◁ (S ◁ η_ X S ≫ (α_ S X S).inv ≫ ε_ X S ▷ S) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal
  rw [key g, key g', h]

/-- A map of the strand before a crossing is one before its transpose. -/
theorem transpose_whiskerRight (g : R ⟶ Q) (f : Q ⊗ X ⟶ X ⊗ Q') :
    transpose X S (g ▷ X ≫ f) = S ◁ g ≫ transpose X S f := by
  refine transpose_hom_ext (X := X) ?_
  rw [transpose_evaluation, comp_whiskerRight, Category.assoc, transpose_evaluation]
  simp

/-- A map of the strand after a crossing is one after its transpose. -/
theorem transpose_whiskerLeft (f : Q ⊗ X ⟶ X ⊗ Q') (g : Q' ⟶ R) :
    transpose X S (f ≫ X ◁ g) = transpose X S f ≫ g ▷ S := by
  refine transpose_hom_ext (X := X) ?_
  rw [transpose_evaluation, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange, transpose_evaluation_assoc]
  calc
    _ = 𝟙 _ ⊗≫ S ◁ f ⊗≫ ((S ⊗ X) ◁ g ≫ ε_ X S ▷ R) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The transpose of the crossing of a pair of strands is the pair of the transposes. -/
theorem transpose_crossPair {T U : C} (a : T ⊗ X ⟶ X ⊗ T) (b : U ⊗ X ⟶ X ⊗ U) :
    transpose X S (crossPair a b) = crossPairBar (transpose X S a) (transpose X S b) := by
  rw [transpose, transpose, transpose,
    bendRight_pair (ExactPairing.evaluation_coevaluation X S)]
  monoidal

variable [BraidedCategory C]

/-- The transpose of a crossing over. -/
theorem transpose_braiding :
    transpose X S (β_ Q X).hom = (β_ Q S).inv := by
  refine transpose_hom_ext (X := X) ?_
  rw [transpose_evaluation]
  have h : (β_ Q (S ⊗ X)).inv ≫ Q ◁ ε_ X S = ε_ X S ▷ Q ≫ (β_ Q (𝟙_ C)).inv := by
    rw [braiding_inv_naturality_left]
  rw [BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at h
  simp only [Category.assoc] at h
  rw [← h]
  simp

/-- The transpose of a crossing under. -/
theorem transpose_braiding_inv :
    transpose X S (β_ X Q).inv = (β_ S Q).hom := by
  refine transpose_hom_ext (X := X) ?_
  rw [transpose_evaluation]
  have h : (β_ (S ⊗ X) Q).hom ≫ Q ◁ ε_ X S = ε_ X S ▷ Q ≫ (β_ (𝟙_ C) Q).hom := by
    rw [braiding_naturality_left]
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  simp only [Category.assoc] at h
  rw [← h]
  simp

omit [BraidedCategory C]

/-- Bending back undoes bending. -/
theorem transposeBack_transpose (f : Q ⊗ X ⟶ X ⊗ Q') :
    transposeBack S X (transpose X S f) = f := by
  unfold transposeBack transpose
  calc
    _ = 𝟙 _ ⊗≫ η_ X S ▷ (Q ⊗ X) ⊗≫ (X ⊗ S) ◁ (Q ◁ η_ X S ▷ X) ⊗≫
        (X ⊗ S) ◁ (f ▷ (S ⊗ X)) ⊗≫
        X ◁ (ε_ X S ▷ (Q' ⊗ (S ⊗ X)) ≫ 𝟙_ C ◁ (Q' ◁ ε_ X S)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X S ▷ (Q ⊗ X) ⊗≫ (X ⊗ S) ◁ (Q ◁ η_ X S ▷ X) ⊗≫
        (X ⊗ S) ◁ (f ▷ (S ⊗ X) ≫ (X ⊗ Q') ◁ ε_ X S) ⊗≫ X ◁ ε_ X S ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X S ▷ (Q ⊗ X) ⊗≫
        (X ⊗ S) ◁ (Q ◁ (η_ X S ▷ X ≫ (α_ X S X).hom ≫ X ◁ ε_ X S)) ⊗≫
        (X ⊗ S) ◁ f ⊗≫ X ◁ ε_ X S ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X S ▷ (Q ⊗ X) ≫ (X ⊗ S) ◁ f) ⊗≫ X ◁ ε_ X S ▷ Q' ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation]; monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ (η_ X S ▷ X ≫ (α_ X S X).hom ≫ X ◁ ε_ X S) ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Bending undoes bending back. -/
theorem transpose_transposeBack (g : S ⊗ Q ⟶ Q' ⊗ S) :
    transpose X S (transposeBack S X g) = g := by
  unfold transposeBack transpose
  calc
    _ = 𝟙 _ ⊗≫ (S ◁ (𝟙_ C ◁ (Q ◁ η_ X S) ≫ η_ X S ▷ (Q ⊗ (X ⊗ S)))) ⊗≫
        S ◁ (X ◁ (g ▷ (X ⊗ S))) ⊗≫ S ◁ X ◁ Q' ◁ ε_ X S ▷ S ⊗≫
        ε_ X S ▷ (Q' ⊗ S) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ S ◁ η_ X S ▷ Q ⊗≫ (S ⊗ X) ◁ ((S ⊗ Q) ◁ η_ X S ≫ g ▷ (X ⊗ S)) ⊗≫
        S ◁ X ◁ Q' ◁ ε_ X S ▷ S ⊗≫ ε_ X S ▷ (Q' ⊗ S) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ η_ X S ▷ Q ⊗≫ (S ⊗ X) ◁ g ⊗≫
        (S ⊗ X) ◁ (Q' ◁ (S ◁ η_ X S ≫ (α_ S X S).inv ≫ ε_ X S ▷ S)) ⊗≫
          ε_ X S ▷ (Q' ⊗ S) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ η_ X S ▷ Q ⊗≫ ((S ⊗ X) ◁ g ≫ ε_ X S ▷ (Q' ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (S ◁ η_ X S ≫ (α_ S X S).inv ≫ ε_ X S ▷ S) ▷ Q ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

variable {Y Y' : C} [ExactPairing Y Y']

/-- The mate of a crossing `Y ⊗ X ⟶ X ⊗ Y` is its transpose along both pairings. -/
theorem rightMate_transpose (f : Y ⊗ X ⟶ X ⊗ Y) :
    rightMate (Y ⊗ X) (S ⊗ Y') (X ⊗ Y) (Y' ⊗ S) f = transpose Y Y' (transpose X S f) := by
  symm
  refine CenterInduction.eq_rightMate_of_evaluation _ _ _ _ _ _ ?_
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (transpose Y Y' (transpose X S f) ▷ Y ≫ (α_ S Y' Y).hom ≫ S ◁ ε_ Y Y') ▷ X ⊗≫
        ε_ X S := by monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ (transpose X S f) ▷ X ⊗≫
        (ε_ Y Y' ▷ (S ⊗ X) ≫ 𝟙_ C ◁ ε_ X S) ⊗≫ 𝟙 _ := by
      rw [transpose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ (transpose X S f ▷ X ≫ (α_ Y S X).hom ≫ Y ◁ ε_ X S) ⊗≫
        ε_ Y Y' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [transpose_evaluation]; monoidal

/-- The mate of a crossing `X ⊗ Y ⟶ Y ⊗ X` is its transpose along both pairings. -/
theorem rightMate_transpose' (f : X ⊗ Y ⟶ Y ⊗ X) :
    rightMate (X ⊗ Y) (Y' ⊗ S) (Y ⊗ X) (S ⊗ Y') f = transpose X S (transpose Y Y' f) := by
  exact rightMate_transpose (X := Y) (S := Y') (Y := X) (Y' := S) f

end DefectTQFT

end
