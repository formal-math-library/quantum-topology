/-
Loops of a line around the morphisms of a ribbon category.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Loops

The loop of a line closes it on the right by the cup and by the twisted cap: it is a partial
trace.  A morphism on two lines between two vertices, looped on the second one, is a loop around
the two bent vertices.

* `DefectTQFT.ribbonTrace_loop`: its trace is the trace.
* `DefectTQFT.loopPair`: the loop on the second of two lines.
* `DefectTQFT.loopPair_eq_around`: it is a loop around the bent vertices.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {T U V W : C}

/-- The twisted cap is the evaluation of the twisted pairing. -/
theorem evaluationTwisted_eq (T : C) : evaluationTwisted θ T =
    @ExactPairing.evaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T) := by
  simp [evaluationTwisted, Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation]

/-- The loop is the partial trace of the twisted pairing. -/
theorem loop_eq_rightPartialTrace (h : V ⊗ T ⟶ W ⊗ T) :
    loop θ h =
      @Pivotal.rightPartialTrace C _ _ T Tᘁ _ (TensorCat.twistedPairing θ T) V W h := by
  rw [loop, evaluationTwisted_eq]
  rfl

/-- The trace of a loop is the trace. -/
theorem ribbonTrace_loop (hθ : TensorCat.IsTwist θ) (h : V ⊗ T ⟶ V ⊗ T) :
    TensorCat.ribbonTrace θ (loop θ h) = TensorCat.ribbonTrace θ h := by
  rw [loop_eq_rightPartialTrace, TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]

/-- The loop on the second of two lines. -/
def loopPair {S : C} (M : V ⊗ (T ⊗ S) ⟶ W ⊗ (T ⊗ S)) : V ⊗ T ⟶ W ⊗ T :=
  loop θ ((α_ V T S).hom ≫ M ≫ (α_ W T S).inv)

/-- A morphism on the first line below a loop on the second leaves it. -/
theorem whiskerLeft_loopPair (a : T ⟶ T) (M : V ⊗ (T ⊗ T) ⟶ W ⊗ (T ⊗ T)) :
    loopPair θ (V ◁ (a ▷ T) ≫ M) = V ◁ a ≫ loopPair θ M := by
  rw [loopPair, loopPair, ← loop_whiskerRight_comp]
  simp

/-- A morphism on the first line above a loop on the second leaves it. -/
theorem loopPair_whiskerLeft (M : V ⊗ (T ⊗ T) ⟶ W ⊗ (T ⊗ T)) (b : T ⟶ T) :
    loopPair θ (M ≫ W ◁ (b ▷ T)) = loopPair θ M ≫ W ◁ b := by
  rw [loopPair, loopPair, ← loop_comp_whiskerRight]
  simp

/-- A morphism `K` from a line to itself closed around `R`, whose legs are two bent vertices. -/
def around (K : V ⊗ T ⟶ W ⊗ T) (R : (Tᘁ : C) ⊗ T ⟶ (Tᘁ : C) ⊗ T) : V ⊗ T ⟶ W ⊗ T :=
  𝟙 (V ⊗ T) ⊗≫ V ◁ η_ T (Tᘁ : C) ▷ T ⊗≫ K ▷ ((Tᘁ : C) ⊗ T) ⊗≫ W ◁ (T ◁ R) ⊗≫
    W ◁ evaluationTwisted θ T ▷ T ⊗≫ 𝟙 (W ⊗ T)

/-- Looping the second line between two vertices gives a loop around the bent vertices. -/
theorem loopPair_eq_around (hθ : TensorCat.IsRibbon θ) (f g : T ⊗ T ⟶ T ⊗ T) (w : T ⟶ T)
    (K : V ⊗ T ⟶ W ⊗ T) :
    loopPair θ (V ◁ f ≫ (α_ V T T).inv ≫ K ▷ T ≫ (α_ W T T).hom ≫ W ◁ (T ◁ w ≫ g)) =
      around θ K (bentLeftTop f ≫ w ▷ (Tᘁ : C) ≫ bentLeftBottom θ g) := by
  rw [around, loop_bent hθ, loopPair]
  simp

end DefectTQFT

end
