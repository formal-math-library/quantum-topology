/-
Traces over an object that winds around two strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.SymmetricAlgebra

/-!
# Peeling a strand off a trace

An object `X` crosses two strands `S ⊗ R` forth and back.  In the trace of the composite either
strand may be closed up on its own, as a loop around `X` on its side.

## Main results

* `FieldTheoryResults.Orbifold.ribbonTrace_peelLeft`: the left strand becomes a left loop.
* `FieldTheoryResults.Orbifold.ribbonTrace_peelRight`: the right strand becomes a right loop.
* `FieldTheoryResults.Orbifold.ribbonTrace_loop_eq_loopLeft_braiding`: a loop around an element may be moved
  to the other side.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A factor right of a left partial trace. -/
theorem loopLeft_whiskerRight {T M N : C} (F : T ⊗ M ⟶ T ⊗ N) (R : C) :
    loopLeft θ ((α_ T M R).inv ≫ F ▷ R ≫ (α_ T N R).hom) = loopLeft θ F ▷ R := by
  simp only [loopLeft]
  monoidal

/-- A map of the object before a left partial trace. -/
theorem whiskerLeft_comp_loopLeft {T M M' N : C} (g : M' ⟶ M) (F : T ⊗ M ⟶ T ⊗ N) :
    loopLeft θ (T ◁ g ≫ F) = g ≫ loopLeft θ F := by
  simp only [loopLeft]
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ T ▷ M' ≫ ((Tᘁ : C) ⊗ T) ◁ g) ⊗≫
        (Tᘁ : C) ◁ F ⊗≫ ε_ T (Tᘁ : C) ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [RightRigidCategory C] in
/-- The braiding with two strands is the braiding with one after the other. -/
theorem braiding_tensor_eq_crossPairBar (X S R : C) :
    (β_ X (S ⊗ R)).hom = crossPairBar (β_ X S).hom (β_ X R).hom := by
  rw [crossPairBar, BraidedCategory.braiding_tensor_right_hom]

variable {X S R : C}

/-- **The left of two strands closes to a left loop.** -/
theorem ribbonTrace_peelLeft (hθ : TensorCat.IsRibbon θ) (f : X ⊗ S ⟶ S ⊗ X)
    (g : X ⊗ R ⟶ R ⊗ X) (f' : S ⊗ X ⟶ X ⊗ S) (g' : R ⊗ X ⟶ X ⊗ R) :
    TensorCat.ribbonTrace θ (crossPairBar f g ≫ crossPair f' g') =
      TensorCat.ribbonTrace θ (g ≫ g' ≫ loopLeft θ (f' ≫ f) ▷ R) := by
  rw [← loopLeft_whiskerRight, ← Category.assoc g,
    ← ribbonTrace_whiskerLeft_comp hθ (g ≫ g'),
    show crossPairBar f g ≫ crossPair f' g' = ((α_ X S R).inv ≫ f ▷ R ≫ (α_ S X R).hom) ≫
      S ◁ (g ≫ g') ≫ (α_ S X R).inv ≫ f' ▷ R ≫ (α_ X S R).hom by simp [crossPair, crossPairBar],
    TensorCat.ribbonTrace_comm]
  simp

/-- **The right of two strands closes to a right loop.** -/
theorem ribbonTrace_peelRight (hθ : TensorCat.IsTwist θ) (f : X ⊗ S ⟶ S ⊗ X)
    (g : X ⊗ R ⟶ R ⊗ X) (f' : S ⊗ X ⟶ X ⊗ S) (g' : R ⊗ X ⟶ X ⊗ R) :
    TensorCat.ribbonTrace θ (crossPairBar f g ≫ crossPair f' g') =
      TensorCat.ribbonTrace θ (f ≫ S ◁ loop θ (g ≫ g') ≫ f') := by
  rw [← loop_whiskerLeft, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp,
    ribbonTrace_loop θ hθ,
    show crossPairBar f g ≫ crossPair f' g' = (α_ X S R).inv ≫ (f ▷ R ≫ (α_ S X R).hom ≫
      S ◁ (g ≫ g') ≫ (α_ S X R).inv ≫ f' ▷ R) ≫ (α_ X S R).hom by
        simp [crossPair, crossPairBar],
    TensorCat.ribbonTrace_comm]
  simp

/-- A loop around an element may be moved to the other side, against any functional. -/
theorem ribbonTrace_loop_eq_loopLeft_braiding (hθ : TensorCat.IsRibbon θ) {T : C}
    (G : T ⟶ X ⊗ T) (h : X ⟶ 𝟙_ C) :
    TensorCat.ribbonTrace θ (loop θ ((λ_ T).hom ≫ G) ≫ h) =
      TensorCat.ribbonTrace θ (loopLeft θ ((ρ_ T).hom ≫ G ≫ (β_ X T).hom) ≫ h) := by
  rw [← loop_comp_whiskerRight, ribbonTrace_loop θ hθ.1, ← loopLeft_comp_whiskerLeft,
    ← Category.id_comp (loopLeft θ _), ← ribbonTrace_whiskerLeft_comp hθ]
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
  rw [TensorCat.ribbonTrace_comm θ (λ_ T).hom, TensorCat.ribbonTrace_comm θ (ρ_ T).hom]
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]

end FieldTheoryResults.Orbifold

end
