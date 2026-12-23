/-
The flips of a segment moved to its two lines.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Colift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Segment

/-!
# The flips of a segment on the lines

Two lines lifted one inside the other meet the flip of their dual lines as a vertex of the lines
themselves, which moves the inner line outside.  The same holds for the maps out, as the vertex
commutes with the weights of two bubbles.

## Main results

* `FieldTheoryResults.Orbifold.stageLift_flip`: the lift into a segment, with the lines exchanged.
* `FieldTheoryResults.Orbifold.stageColift_flip`: the map out of a segment, with the lines exchanged.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section Head

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T₁ T₂ T₁' T₂' : C}

/-- A map of the first two of five strands. -/
def onHead (S U U' : C) (f : T₁ ⊗ T₂ ⟶ T₁' ⊗ T₂') :
    (T₁ ⊗ ((T₂ ⊗ S) ⊗ U)) ⊗ U' ⟶ (T₁' ⊗ ((T₂' ⊗ S) ⊗ U)) ⊗ U' :=
  ((α_ T₁ (T₂ ⊗ S) U).inv ≫ ((α_ T₁ T₂ S).inv ≫ f ▷ S ≫ (α_ T₁' T₂' S).hom) ▷ U ≫
    (α_ T₁' (T₂' ⊗ S) U).hom) ▷ U'

end Head

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : D.CrossingObject} {S : C}

attribute [local instance] linePairing

/-- Two lifts are the two crossings after the coevaluation of two lines. -/
theorem stageLift_stageLift (i j : Fin 2) (p : X.X ⟶ S) :
    stageLift i (stageLift j p) =
      𝟙 _ ⊗≫ X.X ◁ η_ (D.T ⊗ D.T) ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
        (dblCross (X.sigma i) (X.sigma j) ≫ (D.T ⊗ D.T) ◁ p) ▷
          ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
  simp only [stageLift, tensorRightHomEquiv, Equiv.coe_fn_mk, ExactPairing.tensor_coevaluation,
    dblCross]
  symm
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        ((X.X ⊗ D.T) ◁ η_ D.T (D.Tᘁ : C) ≫ X.sigma i ▷ (D.T ⊗ (D.Tᘁ : C))) ▷ (D.Tᘁ : C) ⊗≫
          D.T ◁ ((X.sigma j ≫ D.T ◁ p) ▷ (D.Tᘁ : C)) ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Two colifts are the two crossings back before the evaluation of two lines. -/
theorem stageColift_stageColift (i j : Fin 2) (q : S ⟶ X.X) :
    stageColift i (stageColift j q) =
      𝟙 _ ⊗≫ ((D.T ⊗ D.T) ◁ q ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar j ≫
          (α_ D.T X.X D.T).inv ≫ X.sigmaBar i ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫
            X.X ◁ (D.bubbleWeight ▷ D.T ≫ D.T ◁ D.bubbleWeight)) ▷
          ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
        X.X ◁ ε_ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
  simp only [stageColift, ExactPairing.tensor_evaluation, linePairing_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ◁ q ≫ X.sigmaBar j)) ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
        ((D.T ⊗ X.X) ◁ (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ≫
          (X.sigmaBar i ≫ X.X ◁ D.bubbleWeight) ▷ 𝟙_ C) ▷ (D.Tᘁ : C) ⊗≫
            X.X ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ◁ q ≫ X.sigmaBar j)) ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
        (X.sigmaBar i ≫ X.X ◁ D.bubbleWeight) ▷ (D.T ⊗ (D.Tᘁ : C)) ▷ (D.Tᘁ : C) ⊗≫
          X.X ◁ D.T ◁ (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ▷
              (D.Tᘁ : C) ⊗≫
            X.X ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by monoidal

/-- The vertex commutes with the weights of two bubbles. -/
theorem bubbleWeights_vertexBar :
    (D.bubbleWeight ▷ D.T ≫ D.T ◁ D.bubbleWeight) ≫ D.vertexBar =
      D.vertexBar ≫ D.bubbleWeight ▷ D.T ≫ D.T ◁ D.bubbleWeight := by
  let g := reversedWeight D (D.sheetBimodule 0)
  let a := D.weightAt 1
  have hw : D.bubbleWeight = g ≫ a := by
    simp [g, a, bubbleWeight_eq, reversedWeight, sheetBimodule, weightLeftInv_eq, weightAt_eq]
  have hw' : D.bubbleWeight = a ≫ g := by
    simp only [g, a, reversedWeight, sheetBimodule, ← weightLeftInv_eq, ← weightAt_eq,
      bubbleWeight_eq]
    simp only [weightAt_eq_sheetWeight, Category.assoc]
    rw [← reassoc_of% D.weightLeftInv_sheetWeight 1, ← reassoc_of% D.weightLeftInv_sheetWeight 1]
    simp only [reassoc_of% D.sheetWeight_comm 0 1, D.sheetWeight_comm 0 1]
  have shift : g ▷ D.T ≫ D.T ◁ D.bubbleWeight ≫ D.vertexBar =
      D.vertexBar ≫ D.bubbleWeight ▷ D.T ≫ D.T ◁ g :=
    bubbleWeight_crossing (isCrossing_line D 0)
  have sheet : a ▷ D.T ≫ D.vertexBar = D.vertexBar ≫ D.T ◁ a := by
    have e := actRightBy_naturality (vertexAt_right D 1) (D.psi.hom ≫ D.psi.hom)
    rw [actRightBy_actSecondRight, actRightBy_actFirstRight, ← weightAt_eq] at e
    exact e
  conv_lhs => enter [1, 1]; rw [hw', comp_whiskerRight]
  simp only [Category.assoc]
  rw [shift, reassoc_of% sheet, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← hw']

/-- The crossings back of two lines slide past the vertex. -/
theorem sigmaBar_sigmaBar_vertexBar :
    (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar 1 ≫ (α_ D.T X.X D.T).inv ≫
        X.sigmaBar 0 ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertexBar =
      D.vertexBar ▷ X.X ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar 0 ≫ (α_ D.T X.X D.T).inv ≫
        X.sigmaBar 1 ▷ D.T ≫ (α_ X.X D.T D.T).hom := by
  have below : X.X ◁ D.vertexBar ≫ (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T =
      (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertexBar ≫
        (α_ X.X D.T D.T).inv := by
    have e := contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
      (r' := X.bimodule.actRight) (by simp) (vertexAt_left D 0).symm
    simp only [id_tensorHom, DefectTQFT.contraction_actFirstLeft, Category.assoc] at e
    have e' := congrArg (fun z => z ≫ (α_ X.X D.T D.T).inv) e
    simpa [CrossingObject.below, vertexAt] using e'
  have above : (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above 1 ≫ (α_ D.T D.T X.X).inv ≫
      D.vertexBar ▷ X.X =
      D.vertexBar ▷ X.X ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above 0 ≫ (α_ D.T D.T X.X).inv := by
    have e := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
      (l' := X.bimodule.actLeft) (isCrossing_line D 0).right.symm (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
    simpa [CrossingObject.above, vertexAt, sheetBimodule] using e.symm
  have e := congrArg (fun z => (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar 1 ≫
    (α_ D.T X.X D.T).inv ≫ z ≫ (α_ D.T X.X D.T).inv ≫ X.sigmaBar 1 ▷ D.T)
      (sigmaBar_slide_snd (X := X))
  simp only [crossPair, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] at e
  rw [← comp_whiskerRight (X.sigma 1), X.sigma_sigmaBar, below,
    ← MonoidalCategory.whiskerLeft_comp_assoc D.T (X.sigmaBar 1) (X.sigma 1), X.sigmaBar_sigma,
    reassoc_of% above, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc D.T (X.above 0), X.above_sigmaBar,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc (X.sigmaBar 0), X.sigmaBar_below] at e
  rw [← cancel_mono (α_ X.X D.T D.T).inv]
  simpa using e.symm

/-- **A lift into a segment, with its lines exchanged.** -/
theorem stageLift_flip (p : X.X ⟶ S) :
    stageLift 0 (stageLift 1 p) ≫ onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) =
      stageLift 1 (stageLift 0 p) ≫ onHead S (D.Tᘁ : C) (D.Tᘁ : C) D.vertex := by
  let U : C := (D.Tᘁ : C)
  have e : η_ (D.T ⊗ D.T) (U ⊗ U) ≫ (D.T ⊗ D.T) ◁ dualFlip D D.vertex =
      η_ (D.T ⊗ D.T) (U ⊗ U) ≫ D.vertex ▷ (U ⊗ U) := by
    rw [dualFlip, ← rightMate_transpose']
    exact coevaluation_rightMate _ _ _ _ _
  have s : X.X ◁ D.vertex ≫ dblCross (X.sigma 0) (X.sigma 1) =
      dblCross (X.sigma 1) (X.sigma 0) ≫ D.vertex ▷ X.X := by
    rw [← cancel_mono (α_ D.T D.T X.X).hom]
    simp only [dblCross, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact X.sigma_slide_snd.symm
  rw [stageLift_stageLift, stageLift_stageLift]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ η_ (D.T ⊗ D.T) (U ⊗ U) ⊗≫
        ((dblCross (X.sigma 0) (X.sigma 1) ≫ (D.T ⊗ D.T) ◁ p) ▷ (U ⊗ U) ≫
          ((D.T ⊗ D.T) ⊗ S) ◁ dualFlip D D.vertex) ⊗≫ 𝟙 _ := by
      simp only [onTail, U]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (η_ (D.T ⊗ D.T) (U ⊗ U) ≫ (D.T ⊗ D.T) ◁ dualFlip D D.vertex) ⊗≫
        (dblCross (X.sigma 0) (X.sigma 1) ≫ (D.T ⊗ D.T) ◁ p) ▷ (U ⊗ U) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ η_ (D.T ⊗ D.T) (U ⊗ U) ⊗≫
        ((X.X ◁ D.vertex ≫ dblCross (X.sigma 0) (X.sigma 1)) ≫ (D.T ⊗ D.T) ◁ p) ▷ (U ⊗ U) ⊗≫
          𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ η_ (D.T ⊗ D.T) (U ⊗ U) ⊗≫
        (dblCross (X.sigma 1) (X.sigma 0) ≫ ((D.T ⊗ D.T) ◁ p ≫ D.vertex ▷ S)) ▷ (U ⊗ U) ⊗≫
          𝟙 _ := by
      rw [s, Category.assoc, ← whisker_exchange]
    _ = _ := by simp only [onHead, U]; monoidal

/-- **A map out of a segment, with its lines exchanged.** -/
theorem stageColift_flip (q : S ⟶ X.X) :
    onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ stageColift 0 (stageColift 1 q) =
      onHead S (D.Tᘁ : C) (D.Tᘁ : C) D.vertexBar ≫ stageColift 1 (stageColift 0 q) := by
  let U : C := (D.Tᘁ : C)
  have e : (D.T ⊗ D.T) ◁ dualFlip D D.vertexBar ≫ ε_ (U ⊗ U) (D.T ⊗ D.T) =
      D.vertexBar ▷ (U ⊗ U) ≫ ε_ (U ⊗ U) (D.T ⊗ D.T) := by
    rw [dualFlip, ← rightMate_transpose',
      show rightMate (D.T ⊗ D.T) ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) (D.T ⊗ D.T)
          ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) D.vertexBar =
        leftMate (D.T ⊗ D.T) ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) (D.T ⊗ D.T)
          ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) D.vertexBar from matesAgree_pairs D.isRibbon.1 D.vertexBar]
    exact leftMate_evaluation _ _ _ _ _
  let W := D.bubbleWeight ▷ D.T ≫ D.T ◁ D.bubbleWeight
  rw [stageColift_stageColift, stageColift_stageColift]
  calc
    _ = 𝟙 _ ⊗≫ (((D.T ⊗ D.T) ⊗ S) ◁ dualFlip D D.vertexBar ≫
        ((D.T ⊗ D.T) ◁ q ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar 1 ≫ (α_ D.T X.X D.T).inv ≫
          X.sigmaBar 0 ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ W) ▷ (U ⊗ U)) ⊗≫
        X.X ◁ ε_ (U ⊗ U) (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      simp only [onTail, U, W]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ D.T) ◁ q ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar 1 ≫
          (α_ D.T X.X D.T).inv ≫ X.sigmaBar 0 ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫
            X.X ◁ W) ▷ (U ⊗ U) ⊗≫
        X.X ◁ ((D.T ⊗ D.T) ◁ dualFlip D D.vertexBar ≫ ε_ (U ⊗ U) (D.T ⊗ D.T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ D.T) ◁ q ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar 1 ≫
          (α_ D.T X.X D.T).inv ≫ X.sigmaBar 0 ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫
            X.X ◁ (W ≫ D.vertexBar)) ▷ (U ⊗ U) ⊗≫
        X.X ◁ ε_ (U ⊗ U) (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ (((D.T ⊗ D.T) ◁ q ≫ D.vertexBar ▷ X.X) ≫ (α_ D.T D.T X.X).hom ≫
          D.T ◁ X.sigmaBar 0 ≫ (α_ D.T X.X D.T).inv ≫ X.sigmaBar 1 ▷ D.T ≫
            (α_ X.X D.T D.T).hom ≫ X.X ◁ W) ▷ (U ⊗ U) ⊗≫
        X.X ◁ ε_ (U ⊗ U) (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      simp only [W]
      rw [bubbleWeights_vertexBar, MonoidalCategory.whiskerLeft_comp X.X D.vertexBar,
        reassoc_of% sigmaBar_sigmaBar_vertexBar, Category.assoc]
    _ = _ := by
      rw [whisker_exchange]; simp only [onHead, U, W]; monoidal

end FieldTheoryResults.Orbifold

end
