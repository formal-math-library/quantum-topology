/-
Pieces of a network turned upside down.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Corners
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.SymmetricAlgebra
import Canon.Lemmas.FurtherTheory.Orbifold.Pivotal

/-!
# Pieces of a network turned upside down

The strands of a network that runs round a disc go up beside the lines with the disc on their right
and down beside the lines with the disc on their left.  A piece of the network that comes to a
coupon along the first of the two lines below it leaves along the second one, upside down; in the
same way it goes from the first line above the coupon to the second one.  For this the algebra has
to be symmetric.

## Main definitions

* `DefectTQFT.turnedStrip θ s`: the piece `s` upside down.

## Main results

* `DefectTQFT.turnedStrip_passBelow`, `DefectTQFT.turnedStrip_passAbove`.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A M₁ M₂ N₁ N₂ w w' Z : C}

/-- A piece of a network beside a line, turned upside down: its strands run the other way. -/
def turnedStrip (θ : 𝟭 C ≅ 𝟭 C) (s : w ⟶ A ⊗ w') : (w'ᘁ : C) ⟶ (wᘁ : C) ⊗ A :=
  (λ_ (w'ᘁ : C)).inv ≫ coevaluationTwisted θ w ▷ (w'ᘁ : C) ⊗≫
    (wᘁ : C) ◁ s ▷ (w'ᘁ : C) ⊗≫ ((wᘁ : C) ⊗ A) ◁ evaluationTwisted θ w' ≫ (ρ_ _).hom

/-- Below a coupon a piece of a network is the turned piece on the other line. -/
theorem turnedStrip_evaluationTwisted (hθ : IsRibbon θ) (s : w ⟶ A ⊗ w') :
    s ▷ (w'ᘁ : C) ≫ (α_ A w' (w'ᘁ : C)).hom ≫ A ◁ evaluationTwisted θ w' ≫ (ρ_ A).hom =
      w ◁ turnedStrip θ s ≫ (α_ w (wᘁ : C) A).inv ≫ evaluationTwisted θ w ▷ A ≫ (λ_ A).hom := by
  unfold turnedStrip
  symm
  calc
    _ = 𝟙 _ ⊗≫ w ◁ coevaluationTwisted θ w ▷ (w'ᘁ : C) ⊗≫
        (w ⊗ (wᘁ : C)) ◁ (s ▷ (w'ᘁ : C)) ⊗≫
        ((w ⊗ (wᘁ : C)) ◁ (A ◁ evaluationTwisted θ w') ≫
          evaluationTwisted θ w ▷ (A ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ w ◁ coevaluationTwisted θ w ▷ (w'ᘁ : C) ⊗≫
        ((w ⊗ (wᘁ : C)) ◁ (s ▷ (w'ᘁ : C)) ≫
          evaluationTwisted θ w ▷ ((A ⊗ w') ⊗ (w'ᘁ : C))) ⊗≫
          A ◁ evaluationTwisted θ w' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (w ◁ coevaluationTwisted θ w ≫ (α_ w (wᘁ : C) w).inv ≫
          evaluationTwisted θ w ▷ w) ▷ (w'ᘁ : C) ⊗≫
        s ▷ (w'ᘁ : C) ⊗≫ A ◁ evaluationTwisted θ w' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

/-- A piece of a network goes from the first line below a coupon to the second. -/
theorem turnedStrip_passBelow (hθ : IsRibbon θ) {r : M₁ ⊗ A ⟶ M₁} {l : A ⊗ M₂ ⟶ M₂}
    {f : M₁ ⊗ M₂ ⟶ Z} (hf : IsBalancedPairing r l f) (s : w ⟶ A ⊗ w') :
    stripRight r s ▷ ((w'ᘁ : C) ⊗ M₂) ≫ passBelow (evaluationTwisted θ w') f =
      (M₁ ⊗ w) ◁ stripLeft l (turnedStrip θ s) ≫ passBelow (evaluationTwisted θ w) f :=
  strip_passBelow hf (turnedStrip_evaluationTwisted hθ s)

/-- The twisted evaluation of the product of two objects on the product of their duals. -/
theorem rightDualTensorIso_inv_evaluationTwisted (hθ : IsTwist θ) (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ evaluationTwisted θ (X ⊗ Y) =
      (α_ X Y ((Yᘁ : C) ⊗ (Xᘁ : C))).hom ≫ X ◁ ((α_ Y (Yᘁ : C) (Xᘁ : C)).inv ≫
        evaluationTwisted θ Y ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom) ≫ evaluationTwisted θ X := by
  rw [evaluationTwisted_eq, evaluationTwisted_eq, evaluationTwisted_eq,
    twistedPairing_tensor_evaluation hθ]
  let _ := twistedPairing θ X
  let _ := twistedPairing θ Y
  rw [ExactPairing.tensor_evaluation]
  monoidal

variable [FrobeniusObj A]

/-- The form of a symmetric algebra and the evaluation of another object, one around the other,
are the two evaluations of the product. -/
theorem nested_form_evaluationTwisted (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A]) (X : C) :
    (α_ A X ((Xᘁ : C) ⊗ A)).hom ≫ A ◁ ((α_ X (Xᘁ : C) A).inv ≫
        evaluationTwisted θ X ▷ A ≫ (λ_ A).hom) ≫ μ[A] ≫ ε[A] =
      θ.hom.app (A ⊗ X) ▷ ((Xᘁ : C) ⊗ A) ≫ (β_ (A ⊗ X) ((Xᘁ : C) ⊗ A)).hom ≫
        (α_ (Xᘁ : C) A (A ⊗ X)).hom ≫ (Xᘁ : C) ◁ ((α_ A A X).inv ≫ (μ[A] ≫ ε[A]) ▷ X ≫
          (λ_ X).hom) ≫ ε_ X (Xᘁ : C) := by
  have h1 : (A ⊗ X) ◁ ((Xᘁ : C) ◁ pairingMapRight A ε[A] ≫ (rightDualTensorIso A X).inv) ≫
      evaluationTwisted θ (A ⊗ X) = (α_ A X ((Xᘁ : C) ⊗ A)).hom ≫ A ◁ ((α_ X (Xᘁ : C) A).inv ≫
        evaluationTwisted θ X ▷ A ≫ (λ_ A).hom) ≫ μ[A] ≫ ε[A] := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      rightDualTensorIso_inv_evaluationTwisted hθ.1, ← pairingMapRight_evaluationTwisted hθ hs]
    generalize pairingMapRight A ε[A] = k
    calc
      _ = 𝟙 _ ⊗≫ A ◁ ((X ⊗ (Xᘁ : C)) ◁ k ≫ evaluationTwisted θ X ▷ (Aᘁ : C)) ⊗≫
          evaluationTwisted θ A := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have h2 : ((Xᘁ : C) ◁ pairingMapRight A ε[A] ≫ (rightDualTensorIso A X).inv) ▷ (A ⊗ X) ≫
      ε_ (A ⊗ X) ((A ⊗ X)ᘁ : C) = (α_ (Xᘁ : C) A (A ⊗ X)).hom ≫ (Xᘁ : C) ◁ ((α_ A A X).inv ≫
        (μ[A] ≫ ε[A]) ▷ X ≫ (λ_ X).hom) ≫ ε_ X (Xᘁ : C) := by
    rw [comp_whiskerRight, Category.assoc, FurtherTheory.Orbifold.rightDualTensorIso_inv_evaluation,
      ExactPairing.tensor_evaluation, ← pairingMapRight_evaluation]
    monoidal
  rw [← h1, ← h2, evaluationTwisted, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [braiding_naturality_right_assoc]

/-- Above a coupon the strands of a piece of a network and of the turned piece are mates. -/
theorem coStripLeft_turnedStrip_evaluation (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
    (s : w ⟶ A ⊗ w') : coStripLeft (turnedStrip θ s) ▷ w ≫ ε_ w (wᘁ : C) =
      (α_ (w'ᘁ : C) A w).hom ≫ (w'ᘁ : C) ◁ coStripRight s ≫ ε_ w' (w'ᘁ : C) := by
  rw [← cancel_epi (β_ w ((w'ᘁ : C) ⊗ A)).hom, ← cancel_epi (θ.hom.app w ▷ ((w'ᘁ : C) ⊗ A))]
  have h1 : w ◁ coStripLeft (turnedStrip θ s) ≫ evaluationTwisted θ w =
      θ.hom.app w ▷ ((w'ᘁ : C) ⊗ A) ≫ (β_ w ((w'ᘁ : C) ⊗ A)).hom ≫
        coStripLeft (turnedStrip θ s) ▷ w ≫ ε_ w (wᘁ : C) := by
    rw [evaluationTwisted, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [braiding_naturality_right_assoc]
  rw [← h1]
  calc
    _ = 𝟙 _ ⊗≫ w ◁ turnedStrip θ s ▷ A ⊗≫ ((w ⊗ (wᘁ : C)) ◁ (μ[A] ≫ ε[A]) ≫
        evaluationTwisted θ w ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [coStripLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (w ◁ turnedStrip θ s ≫ (α_ w (wᘁ : C) A).inv ≫ evaluationTwisted θ w ▷ A ≫
        (λ_ A).hom) ▷ A ⊗≫ (μ[A] ≫ ε[A]) := by
      rw [whisker_exchange]; monoidal
    _ = s ▷ ((w'ᘁ : C) ⊗ A) ≫ (α_ A w' ((w'ᘁ : C) ⊗ A)).hom ≫ A ◁ ((α_ w' (w'ᘁ : C) A).inv ≫
        evaluationTwisted θ w' ▷ A ≫ (λ_ A).hom) ≫ μ[A] ≫ ε[A] := by
      rw [← turnedStrip_evaluationTwisted hθ]; monoidal
    _ = _ := by
      rw [nested_form_evaluationTwisted hθ hs, ← comp_whiskerRight_assoc]
      have := θ.hom.naturality s
      dsimp only [Functor.id_obj, Functor.id_map] at this ⊢
      rw [this, comp_whiskerRight_assoc, braiding_naturality_left_assoc, coStripRight]
      monoidal

/-- Above a coupon the strands of a piece of a network are those of the turned piece. -/
theorem coevaluation_coStripLeft (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
    (s : w ⟶ A ⊗ w') :
    (ρ_ A).inv ≫ A ◁ η_ w (wᘁ : C) ≫ (α_ A w (wᘁ : C)).inv ≫ coStripRight s ▷ (wᘁ : C) =
      (λ_ A).inv ≫ η_ w' (w'ᘁ : C) ▷ A ≫ (α_ w' (w'ᘁ : C) A).hom ≫
        w' ◁ coStripLeft (turnedStrip θ s) := by
  have h := coStripLeft_turnedStrip_evaluation hθ hs s
  generalize coStripLeft (turnedStrip θ s) = D at h ⊢
  generalize coStripRight s = E at h ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ η_ w' (w'ᘁ : C) ▷ A ⊗≫ w' ◁ D ⊗≫ w' ◁ ((ρ_ (wᘁ : C)).hom ≫ (λ_ (wᘁ : C)).inv) ⊗≫
        𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ w' (w'ᘁ : C) ▷ A ⊗≫ w' ◁ (D ▷ 𝟙_ C ≫ (wᘁ : C) ◁ η_ w (wᘁ : C)) ⊗≫
        w' ◁ ε_ w (wᘁ : C) ▷ (wᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← ExactPairing.coevaluation_evaluation w (wᘁ : C)]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ w' (w'ᘁ : C) ▷ (A ⊗ 𝟙_ C) ≫ (w' ⊗ (w'ᘁ : C)) ◁ (A ◁ η_ w (wᘁ : C))) ⊗≫
        w' ◁ (D ▷ w ≫ ε_ w (wᘁ : C)) ▷ (wᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ w (wᘁ : C) ⊗≫ (η_ w' (w'ᘁ : C) ▷ (A ⊗ w) ≫ (w' ⊗ (w'ᘁ : C)) ◁ E) ▷
        (wᘁ : C) ⊗≫ w' ◁ ε_ w' (w'ᘁ : C) ▷ (wᘁ : C) ⊗≫ 𝟙 _ := by
      rw [h, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ w (wᘁ : C) ⊗≫ E ▷ (wᘁ : C) ⊗≫
        (η_ w' (w'ᘁ : C) ▷ w' ≫ (α_ w' (w'ᘁ : C) w').hom ≫ w' ◁ ε_ w' (w'ᘁ : C)) ▷ (wᘁ : C) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- A piece of a network goes from the first line above a coupon to the second. -/
theorem turnedStrip_passAbove (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
    {r : N₁ ⊗ A ⟶ N₁} {l : A ⊗ N₂ ⟶ N₂} {f : Z ⟶ N₁ ⊗ N₂}
    (hf : f ≫ coRight r ▷ N₂ ≫ (α_ N₁ A N₂).hom = f ≫ N₁ ◁ coLeft l) (s : w ⟶ A ⊗ w') :
    passAbove (η_ w (wᘁ : C)) f ≫ stripRight r s ▷ ((wᘁ : C) ⊗ N₂) =
      passAbove (η_ w' (w'ᘁ : C)) f ≫ (N₁ ⊗ w') ◁ stripLeft l (turnedStrip θ s) :=
  strip_passAbove hf (coevaluation_coStripLeft hθ hs s)

end DefectTQFT

end
