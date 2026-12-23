/-
The double dual of an object of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualPairing
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# An object of `C_A` and its double dual

In a ribbon category the map `u_X ∘ θ_X : X ⟶ Xᘁᘁ`, with `u` the Drinfeld morphism, identifies
an object of `C_A` with the dual of its dual, bimodule structure and crossings included.

## Main definitions

* `FieldTheoryResults.Orbifold.doubleDualIso X`: this isomorphism of `C_A`.

## Main results

* `FieldTheoryResults.Orbifold.leftMate_transposeBack`: the left mate of a crossing as two bends.
* `FieldTheoryResults.Orbifold.matesAgree_pairs`: both mates agree between products of two objects.
* `FieldTheoryResults.Orbifold.dualTauBar_eq_transposeBack`: the crossing back of a dual is the crossing
  bent along the twisted duality.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT SpecialOrbifoldDatum
  SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bends

variable {X S Y Y' Q Q' : C}

/-- The evaluation on the other side pairs a back bend with the map. -/
theorem transposeBack_evaluation [ExactPairing S X] (f : X ⊗ Q ⟶ Q' ⊗ X) :
    X ◁ transposeBack X S f ≫ (α_ X S Q').inv ≫ ε_ S X ▷ Q' =
      (α_ X Q S).inv ≫ f ▷ S ≫ (α_ Q' X S).hom ≫ Q' ◁ ε_ S X ≫ (ρ_ Q').hom ≫ (λ_ Q').inv := by
  unfold transposeBack
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ S X ▷ (Q ⊗ S) ⊗≫ (X ⊗ S) ◁ (f ▷ S) ⊗≫
        ((X ⊗ S) ◁ (Q' ◁ ε_ S X) ≫ ε_ S X ▷ (Q' ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ S X ▷ (Q ⊗ S) ⊗≫
        ((X ⊗ S) ◁ (f ▷ S) ≫ ε_ S X ▷ ((Q' ⊗ X) ⊗ S)) ⊗≫ Q' ◁ ε_ S X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ S X ≫ (α_ X S X).inv ≫ ε_ S X ▷ X) ▷ (Q ⊗ S) ⊗≫ f ▷ S ⊗≫
        Q' ◁ ε_ S X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- The left mate of a crossing `X ⊗ Y ⟶ Y ⊗ X` is its back bend along both pairings. -/
theorem leftMate_transposeBack [ExactPairing S X] [ExactPairing Y' Y] (f : X ⊗ Y ⟶ Y ⊗ X) :
    leftMate (X ⊗ Y) (Y' ⊗ S) (Y ⊗ X) (S ⊗ Y') f = transposeBack Y Y' (transposeBack X S f) := by
  have h : rightMate (S ⊗ Y') (Y ⊗ X) (Y' ⊗ S) (X ⊗ Y)
      (transposeBack Y Y' (transposeBack X S f)) = f := by
    rw [rightMate_transpose', transpose_transposeBack, transpose_transposeBack]
  conv_lhs => rw [← h]
  exact leftMate_rightMate (X := S ⊗ Y') (X' := Y ⊗ X) (Y := Y' ⊗ S) (Y' := X ⊗ Y) _

end Bends

section Mates

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a twist, both mates of a map between products of two objects agree, for the products of
the chosen and of the twisted pairings. -/
theorem matesAgree_pairs (hθ : TensorCat.IsTwist θ) {X Y X' Y' : C} (f : X ⊗ Y ⟶ X' ⊗ Y') :
    letI := TensorCat.twistedPairing θ X
    letI := TensorCat.twistedPairing θ Y
    letI := TensorCat.twistedPairing θ X'
    letI := TensorCat.twistedPairing θ Y'
    MatesAgree (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (X' ⊗ Y') ((Y'ᘁ : C) ⊗ (X'ᘁ : C)) f := by
  let _ := TensorCat.twistedPairing θ X
  let _ := TensorCat.twistedPairing θ Y
  let _ := TensorCat.twistedPairing θ X'
  let _ := TensorCat.twistedPairing θ Y'
  let _ := TensorCat.twistedPairing θ (X ⊗ Y)
  let _ := TensorCat.twistedPairing θ (X' ⊗ Y')
  have h1 : MatesAgree (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (𝟙 _) :=
    CenterInduction.matesAgree_id_symm (TensorCat.matesAgree_twistedPairing_tensor hθ X Y)
  have h2 : MatesAgree (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X' ⊗ Y') ((X' ⊗ Y')ᘁ : C) f :=
    TensorCat.matesAgree_twistedPairing θ f
  have h3 : MatesAgree (X' ⊗ Y') ((X' ⊗ Y')ᘁ : C) (X' ⊗ Y') ((Y'ᘁ : C) ⊗ (X'ᘁ : C)) (𝟙 _) :=
    TensorCat.matesAgree_twistedPairing_tensor hθ X' Y'
  have := CenterInduction.matesAgree_comp (CenterInduction.matesAgree_comp h1 h2) h3
  rwa [Category.id_comp, Category.comp_id] at this

variable (θ) in
/-- The evaluation of the twisted pairing is the twisted evaluation. -/
theorem twistedPairing_evaluation (X : C) :
    @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) =
      evaluationTwisted θ X := by
  simp [evaluationTwisted, Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation]

/-- The coevaluation of the twisted pairing is the twisted coevaluation. -/
theorem twistedPairing_coevaluation (hθ : TensorCat.IsRibbon θ) (X : C) :
    @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) =
      TensorCat.coevaluationTwisted θ X :=
  (ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X).symm

variable (θ) in
/-- The evaluation of the dual pairs `u ∘ θ` as the twisted evaluation. -/
theorem doubleDual_evaluation (X : C) :
    (θ.hom.app X ≫ TensorCat.drinfeldMorphism X) ▷ (Xᘁ : C) ≫
        ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = evaluationTwisted θ X := by
  rw [comp_whiskerRight, Category.assoc]
  erw [TensorCat.drinfeldMorphism_whiskerRight_comp_evaluation]
  rfl

/-- The twisted evaluation pairs an element acting on the dual with the element acting from the
right. -/
theorem actLeftBy_evaluationTwisted (hθ : TensorCat.IsRibbon θ) {A X : C} [MonObj A]
    (r : X ⊗ A ⟶ X) (g : A ⟶ A) :
    X ◁ actLeftBy (dualActRight θ r) g ≫ evaluationTwisted θ X =
      actRightBy r g ▷ (Xᘁ : C) ≫ evaluationTwisted θ X := by
  simp only [actLeftBy, actRightBy, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [dualActRight_evaluationTwisted hθ]
  monoidal

/-- A right action after the twisted coevaluation is the dual action before it. -/
theorem dualActRight_coevaluationTwisted (hθ : TensorCat.IsRibbon θ) {A X : C}
    (r : X ⊗ A ⟶ X) :
    (ρ_ A).inv ≫ A ◁ TensorCat.coevaluationTwisted θ X ≫ (α_ A (Xᘁ : C) X).inv ≫
        dualActRight θ r ▷ X =
      (λ_ A).inv ≫ TensorCat.coevaluationTwisted θ X ▷ A ≫ (α_ (Xᘁ : C) X A).hom ≫
        (Xᘁ : C) ◁ r := by
  unfold dualActRight
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (A ◁ TensorCat.coevaluationTwisted θ X) ≫
          TensorCat.coevaluationTwisted θ X ▷ (A ⊗ ((Xᘁ : C) ⊗ X))) ⊗≫
        (Xᘁ : C) ◁ r ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        (Xᘁ : C) ◁ evaluationTwisted θ X ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ X ▷ A ⊗≫
        (Xᘁ : C) ◁ ((X ⊗ A) ◁ TensorCat.coevaluationTwisted θ X ≫ r ▷ ((Xᘁ : C) ⊗ X)) ⊗≫
        (Xᘁ : C) ◁ evaluationTwisted θ X ▷ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ X ▷ A ⊗≫ (Xᘁ : C) ◁ r ⊗≫
        (Xᘁ : C) ◁ (X ◁ TensorCat.coevaluationTwisted θ X ≫ (α_ X (Xᘁ : C) X).inv ≫
          evaluationTwisted θ X ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

/-- `u ∘ θ` commutes with a left action and the action that dualising it twice gives. -/
theorem doubleDual_actLeft (hθ : TensorCat.IsRibbon θ) {A X : C} (l : A ⊗ X ⟶ X) :
    A ◁ (θ.hom.app X ≫ TensorCat.drinfeldMorphism X) ≫ dualActRight θ (dualActLeft l) =
      l ≫ θ.hom.app X ≫ TensorCat.drinfeldMorphism X := by
  have hp := doubleDual_evaluation θ X
  generalize hq : θ.hom.app X ≫ TensorCat.drinfeldMorphism X = p
  rw [hq] at hp
  dsimp only [Functor.id_obj] at hp p ⊢
  refine evaluation_hom_ext ?_
  rw [comp_whiskerRight, Category.assoc, dualActRight_evaluation hθ,
    associator_naturality_middle_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [braiding_naturality_right_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, hp, dualActLeft_evaluationTwisted hθ]
  simp [hp]

/-- `u ∘ θ` commutes with a right action and the action that dualising it twice gives. -/
theorem doubleDual_actRight (hθ : TensorCat.IsRibbon θ) {A X : C} (r : X ⊗ A ⟶ X) :
    (θ.hom.app X ≫ TensorCat.drinfeldMorphism X) ▷ A ≫ dualActLeft (dualActRight θ r) =
      r ≫ θ.hom.app X ≫ TensorCat.drinfeldMorphism X := by
  have hp := doubleDual_evaluation θ X
  generalize hq : θ.hom.app X ≫ TensorCat.drinfeldMorphism X = p
  rw [hq] at hp
  dsimp only [Functor.id_obj] at hp p ⊢
  refine evaluation_hom_ext ?_
  rw [comp_whiskerRight, Category.assoc, dualActLeft_evaluation,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, hp,
    dualActRight_evaluationTwisted hθ]
  simp [hp]

/-- `u ∘ θ` commutes with a crossing and the crossing that bending it twice gives. -/
theorem doubleDual_crossing {X T : C} (f : X ⊗ T ⟶ T ⊗ X) :
    letI := TensorCat.twistedPairing θ X
    (θ.hom.app X ≫ TensorCat.drinfeldMorphism X) ▷ T ≫
        DefectTQFT.transpose (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (transposeBack X (Xᘁ : C) f) =
      f ≫ T ◁ (θ.hom.app X ≫ TensorCat.drinfeldMorphism X) := by
  let _ := TensorCat.twistedPairing θ X
  have hp := doubleDual_evaluation θ X
  generalize hq : θ.hom.app X ≫ TensorCat.drinfeldMorphism X = p
  rw [hq] at hp
  simp only [Functor.id_obj] at hp p ⊢
  refine transpose_hom_ext (X := (Xᘁ : C)) ?_
  have he := transposeBack_evaluation (S := (Xᘁ : C)) f
  rw [twistedPairing_evaluation] at he
  rw [comp_whiskerRight, Category.assoc, transpose_evaluation,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hp, reassoc_of% he]
  simp [← hp]

/-- The cap of the dual after `u ∘ θ` is the cap of the twisted duality, with its weights. -/
theorem doubleDual_cap (hθ : TensorCat.IsRibbon θ) {A X : C} [FrobeniusObj A]
    (l : A ⊗ X ⟶ X) (r : X ⊗ A ⟶ X) (h g : A ⟶ A)
    (hl : A ◁ actRightBy r h ≫ l = l ≫ actRightBy r h) :
    (θ.hom.app X ≫ TensorCat.drinfeldMorphism X) ▷ (Xᘁ : C) ≫
        ((Xᘁ : C)ᘁ : C) ◁ actLeftBy (dualActRight θ r) h ≫
          coLeft (dualActRight θ (dualActLeft l)) ▷ (Xᘁ : C) ≫
            (α_ A ((Xᘁ : C)ᘁ : C) (Xᘁ : C)).hom ≫ A ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
              (ρ_ A).hom ≫ g =
      (λ_ (X ⊗ (Xᘁ : C))).inv ≫ (η[A] ≫ Δ[A]) ▷ (X ⊗ (Xᘁ : C)) ⊗≫
        A ◁ (A ◁ actRightBy r h ≫ l) ▷ (Xᘁ : C) ⊗≫
          A ◁ evaluationTwisted θ X ≫ (ρ_ A).hom ≫ g := by
  have hp := doubleDual_evaluation θ X
  have hn := coLeft_natural (doubleDual_actLeft hθ l)
  have hw := actLeftBy_evaluationTwisted hθ r h
  generalize hq : θ.hom.app X ≫ TensorCat.drinfeldMorphism X = p
  rw [hq] at hp hn
  simp only [Functor.id_obj] at hp hn p ⊢
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hn, hl]
  generalize actLeftBy (dualActRight θ r) h = b at hw ⊢
  generalize actRightBy r h = R at hw ⊢
  simp only [coLeft]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ b ≫ ((λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫
          A ◁ l) ▷ (Xᘁ : C)) ⊗≫
        A ◁ (p ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫ g := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ l) ▷ (Xᘁ : C) ⊗≫
        A ◁ (X ◁ b ≫ evaluationTwisted θ X) ⊗≫ g := by
      rw [hp, whisker_exchange]; monoidal
    _ = _ := by rw [hw]; monoidal

/-- The cup of the dual followed by the inverse of `u ∘ θ` is the cup of the twisted duality,
with its weight. -/
theorem doubleDual_cup (hθ : TensorCat.IsRibbon θ) {A X : C} [MonObj A]
    (l : A ⊗ X ⟶ X) (r : X ⊗ A ⟶ X) (h : A ⟶ A) (e : X ≅ ((Xᘁ : C)ᘁ : C))
    (he : e.hom = θ.hom.app X ≫ TensorCat.drinfeldMorphism X)
    (hc : A ◁ actRightBy (dualActLeft l) h ≫ dualActRight θ r =
      dualActRight θ r ≫ actRightBy (dualActLeft l) h) :
    (ρ_ A).inv ≫ A ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (α_ A (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ dualActRight θ r ▷ ((Xᘁ : C)ᘁ : C) ≫
          actRightBy (dualActLeft l) h ▷ ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ e.inv =
      (λ_ A).inv ≫ TensorCat.coevaluationTwisted θ X ▷ A ⊗≫
        (Xᘁ : C) ◁ (r ≫ actLeftBy l h) := by
  let _ := TensorCat.twistedPairing θ X
  have hη : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ e.inv =
      TensorCat.coevaluationTwisted θ X := by
    rw [← twistedPairing_coevaluation hθ]
    exact TensorCat.coevaluation_comp_whiskerLeft_inv_of_hom_eq θ e he
  have hw : TensorCat.coevaluationTwisted θ X ≫ actRightBy (dualActLeft l) h ▷ X =
      TensorCat.coevaluationTwisted θ X ≫ (Xᘁ : C) ◁ actLeftBy l h := by
    rw [← twistedPairing_coevaluation hθ, ← rightAdjointMate_actLeftBy,
      ← rightMate_eq_rightAdjointMate,
      show rightMate X (Xᘁ : C) X (Xᘁ : C) (actLeftBy l h) =
        leftMate X (Xᘁ : C) X (Xᘁ : C) (actLeftBy l h) from
          TensorCat.matesAgree_twistedPairing θ _]
    exact coevaluation_leftMate _ _ _ _ _
  have hd := dualActRight_coevaluationTwisted hθ r
  generalize dualActRight θ r = d at hc hd ⊢
  generalize actRightBy (dualActLeft l) h = R at hc hw ⊢
  generalize actLeftBy l h = L at hw ⊢
  calc
    _ = (ρ_ A).inv ≫ A ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ⊗≫
        ((d ≫ R) ▷ ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ e.inv) := by monoidal
    _ = (ρ_ A).inv ≫
        A ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ e.inv ≫ R ▷ X) ⊗≫ d ▷ X := by
      rw [← hc, ← whisker_exchange]
      monoidal
    _ = (ρ_ A).inv ≫ A ◁ TensorCat.coevaluationTwisted θ X ⊗≫
        ((A ⊗ (Xᘁ : C)) ◁ L ≫ d ▷ X) := by
      rw [reassoc_of% hη, hw]; monoidal
    _ = ((ρ_ A).inv ≫ A ◁ TensorCat.coevaluationTwisted θ X ≫
        (α_ A (Xᘁ : C) X).inv ≫ d ▷ X) ≫ (Xᘁ : C) ◁ L := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hd]; monoidal

variable (θ) in
/-- `u ∘ θ` as an isomorphism. -/
def doubleDualUnderlying (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) :=
  θ.app X ≪≫ @asIso _ _ _ _ (TensorCat.drinfeldMorphism X) (TensorCat.isIso_drinfeldMorphism X)

end Mates

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject)

/-- The crossing back of a dual is the crossing bent along the twisted duality. -/
theorem dualTauBar_eq_transposeBack (i : Fin 2) :
    X.dualTauBar i =
      letI := TensorCat.twistedPairing θ X.X
      transposeBack X.X (X.Xᘁ : C) (X.tau i) := by
  let _ := TensorCat.twistedPairing θ X.X
  let _ := TensorCat.twistedPairing θ D.T
  have h := rightMate_tau X i
  rw [show rightMate (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) (D.T ⊗ X.X)
        ((X.Xᘁ : C) ⊗ (D.Tᘁ : C)) (X.tau i) =
      leftMate (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) (D.T ⊗ X.X)
        ((X.Xᘁ : C) ⊗ (D.Tᘁ : C)) (X.tau i) from matesAgree_pairs D.isRibbon.1 _,
    leftMate_transposeBack, bendCrossingBar_eq_transposeBack] at h
  have h' := congrArg (fun g => DefectTQFT.transpose (D.Tᘁ : C) D.T g) h
  erw [transpose_transposeBack, transpose_transposeBack] at h'
  exact h'.symm

/-- `u ∘ θ` as a morphism of `C_A` into the double dual. -/
def doubleDualHom : X ⟶ X.dualObject.dualObject :=
  ⟨θ.hom.app X.X ≫ TensorCat.drinfeldMorphism X.X,
    doubleDual_actLeft D.isRibbon X.bimodule.actLeft,
    doubleDual_actRight D.isRibbon X.bimodule.actRight, fun i => by
      change _ ▷ D.T ≫ DefectTQFT.transpose (X.Xᘁ : C) ((X.Xᘁ : C)ᘁ : C) (X.dualTauBar i) = _
      rw [dualTauBar_eq_transposeBack]
      exact doubleDual_crossing (X.tau i)⟩

/-- An object of `C_A` is isomorphic to the dual of its dual by `u ∘ θ`. -/
def doubleDualIso : X ≅ X.dualObject.dualObject :=
  isoMk (doubleDualHom X) (doubleDualUnderlying θ X.X).inv
    (doubleDualUnderlying θ X.X).hom_inv_id
    (doubleDualUnderlying θ X.X).inv_hom_id

/-- The cap of the second duality is the cap of the dual after `u ∘ θ`. -/
theorem doubleDual_capLeft :
    (doubleDualHom X).1 ▷ (X.Xᘁ : C) ≫ X.dualObject.capLeft = X.capRight := by
  rw [capLeft_eq_capLine, capLine_eq]
  simp only [Category.assoc]
  exact doubleDual_cap D.isRibbon X.bimodule.actLeft X.bimodule.actRight D.psi.hom D.psi.inv
    (actLeft_actRightBy X.bimodule _)

/-- The cup of the second duality is the cup of the dual followed by the inverse of `u ∘ θ`. -/
theorem cupLeft_doubleDual_inv :
    X.dualObject.cupLeft ≫ (X.Xᘁ : C) ◁ (doubleDualIso X).inv.1 = X.cupRight := by
  rw [cupLeft_eq_cupLine, cupLine]
  simp only [Category.assoc]
  repeat erw [Category.assoc]
  exact congrArg (D.psi.inv ≫ ·) (doubleDual_cup D.isRibbon X.bimodule.actLeft X.bimodule.actRight
    D.psi.hom (doubleDualUnderlying θ X.X) rfl
    (actLeft_actRightBy X.dualBimodule _))

end FieldTheoryResults.Orbifold

end
