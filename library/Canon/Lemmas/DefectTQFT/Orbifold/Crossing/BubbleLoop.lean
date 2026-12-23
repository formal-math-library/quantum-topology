/-
Loops of the line label, and the loop with a vertex inside.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend

/-!
# Loops of a line

A morphism `M ⊗ T ⟶ N ⊗ T` closes to a morphism `M ⟶ N` by the right loop of `T`.  Maps of
`T` run round the loop, and a loop beside a line is the loop of a vertex on that line.

* `DefectTQFT.loop`: the right loop.
* `DefectTQFT.loop_whiskerLeft_comm`: maps of `T` run round it.
* `DefectTQFT.loop_bent`: a loop beside a line, joined to it by two bent maps.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {T M N M' N' : C}

/-- The morphism `M ⟶ N` that closes `T` on the right of `F`. -/
def loop (F : M ⊗ T ⟶ N ⊗ T) : M ⟶ N :=
  (ρ_ M).inv ≫ M ◁ η_ T (Tᘁ : C) ≫ (α_ M T (Tᘁ : C)).inv ≫ F ▷ (Tᘁ : C) ≫
    (α_ N T (Tᘁ : C)).hom ≫ N ◁ evaluationTwisted θ T ≫ (ρ_ N).hom

/-- A map before the loop. -/
theorem loop_whiskerRight_comp (g : M' ⟶ M) (F : M ⊗ T ⟶ N ⊗ T) :
    loop θ (g ▷ T ≫ F) = g ≫ loop θ F := by
  simp only [loop]
  calc
    _ = 𝟙 M' ⊗≫ (M' ◁ η_ T (Tᘁ : C) ≫ g ▷ (T ⊗ (Tᘁ : C))) ⊗≫ F ▷ (Tᘁ : C) ⊗≫
        N ◁ evaluationTwisted θ T ⊗≫ 𝟙 N := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map after the loop. -/
theorem loop_comp_whiskerRight (F : M ⊗ T ⟶ N ⊗ T) (g : N ⟶ N') :
    loop θ (F ≫ g ▷ T) = loop θ F ≫ g := by
  simp only [loop]
  calc
    _ = 𝟙 M ⊗≫ M ◁ η_ T (Tᘁ : C) ⊗≫ F ▷ (Tᘁ : C) ⊗≫
        (g ▷ (T ⊗ (Tᘁ : C)) ≫ N' ◁ evaluationTwisted θ T) ⊗≫ 𝟙 N' := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A factor left of the loop. -/
theorem loop_whiskerLeft (L : C) (F : M ⊗ T ⟶ N ⊗ T) :
    loop θ ((α_ L M T).hom ≫ L ◁ F ≫ (α_ L N T).inv) = L ◁ loop θ F := by
  simp only [loop]
  monoidal

/-- Both mates of a map agree under the twisted evaluation. -/
theorem whiskerRight_evaluationTwisted {T' : C} (f : T ⟶ T') :
    f ▷ (T'ᘁ : C) ≫ evaluationTwisted θ T' = T ◁ (fᘁ) ≫ evaluationTwisted θ T := by
  simp only [evaluationTwisted, Functor.id_obj]
  rw [← comp_whiskerRight_assoc,
    show f ≫ θ.hom.app T' = θ.hom.app T ≫ f by simpa using θ.hom.naturality f,
    comp_whiskerRight_assoc]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    ← rightAdjointMate_comp_evaluation, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

/-- A map of `T` runs round the loop. -/
theorem loop_whiskerLeft_comm (F : M ⊗ T ⟶ N ⊗ T) (f : T ⟶ T) :
    loop θ (M ◁ f ≫ F) = loop θ (F ≫ N ◁ f) := by
  simp only [loop]
  calc
    _ = 𝟙 M ⊗≫ M ◁ (η_ T (Tᘁ : C) ≫ f ▷ (Tᘁ : C)) ⊗≫ F ▷ (Tᘁ : C) ⊗≫
        N ◁ evaluationTwisted θ T ⊗≫ 𝟙 N := by monoidal
    _ = 𝟙 M ⊗≫ M ◁ η_ T (Tᘁ : C) ⊗≫ ((M ⊗ T) ◁ (fᘁ) ≫ F ▷ (Tᘁ : C)) ⊗≫
        N ◁ evaluationTwisted θ T ⊗≫ 𝟙 N := by
      rw [← coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 M ⊗≫ M ◁ η_ T (Tᘁ : C) ⊗≫ F ▷ (Tᘁ : C) ⊗≫
        N ◁ (T ◁ (fᘁ) ≫ evaluationTwisted θ T) ⊗≫ 𝟙 N := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whiskerRight_evaluationTwisted]; monoidal

omit [BraidedCategory C] in
/-- Bending the first output of a map up turns the loop into a map on two lines. -/
theorem coevaluation_bentLeftTop (g : T ⊗ T ⟶ T ⊗ T) :
    η_ T (Tᘁ : C) ▷ T ⊗≫ T ◁ bentLeftTop g =
      (𝟙 _ : 𝟙_ C ⊗ T ⟶ _) ⊗≫ T ◁ η_ T (Tᘁ : C) ⊗≫ g ▷ (Tᘁ : C) ⊗≫
        (𝟙 _ : _ ⟶ T ⊗ (T ⊗ (Tᘁ : C))) := by
  simp only [bentLeftTop]
  calc
    _ = 𝟙 _ ⊗≫ (η_ T (Tᘁ : C) ▷ (T ⊗ 𝟙_ C) ≫ (T ⊗ (Tᘁ : C)) ◁ (T ◁ η_ T (Tᘁ : C))) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ g ▷ (Tᘁ : C) ⊗≫ T ◁ ε_ T (Tᘁ : C) ▷ (T ⊗ (Tᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ (T ◁ η_ T (Tᘁ : C)) ⊗≫ (η_ T (Tᘁ : C) ▷ ((T ⊗ T) ⊗ (Tᘁ : C)) ≫
          (T ⊗ (Tᘁ : C)) ◁ (g ▷ (Tᘁ : C))) ⊗≫
        T ◁ ε_ T (Tᘁ : C) ▷ (T ⊗ (Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ (T ◁ η_ T (Tᘁ : C)) ⊗≫ g ▷ (Tᘁ : C) ⊗≫
          (η_ T (Tᘁ : C) ▷ T ⊗≫ T ◁ ε_ T (Tᘁ : C)) ▷ (T ⊗ (Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable {θ} in
/-- Bending the first input of a map down turns the loop into a map on two lines. -/
theorem bentLeftBottom_evaluationTwisted (hθ : TensorCat.IsRibbon θ) (g : T ⊗ T ⟶ T ⊗ T) :
    T ◁ bentLeftBottom θ g ⊗≫ evaluationTwisted θ T ▷ T =
      (𝟙 _ : T ⊗ (T ⊗ (Tᘁ : C)) ⟶ _) ⊗≫ g ▷ (Tᘁ : C) ⊗≫ T ◁ evaluationTwisted θ T ⊗≫
        (𝟙 _ : _ ⟶ 𝟙_ C ⊗ T) := by
  simp only [bentLeftBottom]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ TensorCat.coevaluationTwisted θ T ▷ (T ⊗ (Tᘁ : C)) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ g ▷ (Tᘁ : C) ⊗≫
          ((T ⊗ (Tᘁ : C)) ◁ (T ◁ evaluationTwisted θ T) ≫
            evaluationTwisted θ T ▷ (T ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ T ◁ TensorCat.coevaluationTwisted θ T ▷ (T ⊗ (Tᘁ : C)) ⊗≫
        ((T ⊗ (Tᘁ : C)) ◁ (g ▷ (Tᘁ : C)) ≫
          evaluationTwisted θ T ▷ ((T ⊗ T) ⊗ (Tᘁ : C))) ⊗≫
          𝟙_ C ◁ (T ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T (Tᘁ : C) T).inv ≫
          evaluationTwisted θ T ▷ T) ▷ (T ⊗ (Tᘁ : C)) ⊗≫ g ▷ (Tᘁ : C) ⊗≫
        𝟙_ C ◁ (T ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

variable {θ} in
/-- A loop beside a line, joined to it by two bent maps, is a loop of the second line. -/
theorem loop_bent (hθ : TensorCat.IsRibbon θ) (F : M ⊗ T ⟶ N ⊗ T) (g g' : T ⊗ T ⟶ T ⊗ T)
    (w : T ⟶ T) :
    (𝟙 _ : M ⊗ T ⟶ _) ⊗≫ M ◁ η_ T (Tᘁ : C) ▷ T ⊗≫ F ▷ ((Tᘁ : C) ⊗ T) ⊗≫
        N ◁ T ◁ (bentLeftTop g ≫ w ▷ (Tᘁ : C) ≫ bentLeftBottom θ g') ⊗≫
          N ◁ evaluationTwisted θ T ▷ T ⊗≫ (𝟙 _ : _ ⟶ N ⊗ T) =
      loop θ ((α_ M T T).hom ≫ M ◁ g ≫ (α_ M T T).inv ≫ F ▷ T ≫ (α_ N T T).hom ≫
        N ◁ (T ◁ w) ≫ N ◁ g' ≫ (α_ N T T).inv) := by
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ T (Tᘁ : C) ▷ T ⊗≫
        (F ▷ ((Tᘁ : C) ⊗ T) ≫ (N ⊗ T) ◁ bentLeftTop g) ⊗≫
          N ◁ T ◁ (w ▷ (Tᘁ : C)) ⊗≫
            N ◁ (T ◁ bentLeftBottom θ g' ⊗≫ evaluationTwisted θ T ▷ T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η_ T (Tᘁ : C) ▷ T ⊗≫ T ◁ bentLeftTop g) ⊗≫ F ▷ (T ⊗ (Tᘁ : C)) ⊗≫
          N ◁ T ◁ (w ▷ (Tᘁ : C)) ⊗≫
            N ◁ (T ◁ bentLeftBottom θ g' ⊗≫ evaluationTwisted θ T ▷ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_bentLeftTop, bentLeftBottom_evaluationTwisted hθ]
      simp only [loop]
      monoidal

end DefectTQFT
