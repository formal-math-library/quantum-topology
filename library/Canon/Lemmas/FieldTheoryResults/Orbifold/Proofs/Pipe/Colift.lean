/-
Maps out of the strands around one line of a pipe.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Adjunction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionWiden
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionStrands
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.VertexAverage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DoubleDual

/-!
# Maps out of a pipe

A map `q : M ⟶ X` into an object of `C_A` gives a map out of the strands around one line: the
line crosses back over `X` and is closed with the dual line by the weight of a bubble.  The map
commutes with the crossings of the strands, so two lines give a morphism out of a pipe.  A lift
followed by such a map is the loop of the line.

## Main definitions

* `FieldTheoryResults.Orbifold.stageColift`: the map out of the strands around one line.
* `FieldTheoryResults.Orbifold.pipeColift`: the morphism out of a pipe.

## Main results

* `FieldTheoryResults.Orbifold.stageLift_colift`: a lift and then a colift is the loop of the line.
* `FieldTheoryResults.Orbifold.pipeLift_colift`: for two lines it is the average into `C_A`, up to a scalar.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The form recovers a right action from its coaction. -/
theorem coRight_form {A M : C} [BraidedCategory C] [FrobeniusObj A] (r : M ⊗ A ⟶ M) :
    coRight r ▷ A ≫ (α_ M A A).hom ≫ M ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ M).hom = r := by
  simp only [coRight]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (η[A] ≫ Δ[A]) ▷ A ⊗≫
        (r ▷ (A ⊗ A) ≫ M ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
          (ρ_ A).hom) ⊗≫ r := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [copairing_form_right]; monoidal

/-- A map of coactions from the right is a map of actions. -/
theorem actRight_comm_of_coRight {A M N : C} [BraidedCategory C] [FrobeniusObj A]
    {r : M ⊗ A ⟶ M} {r' : N ⊗ A ⟶ N} {f : M ⟶ N}
    (h : f ≫ coRight r' = coRight r ≫ f ▷ A) : f ▷ A ≫ r' = r ≫ f := by
  conv_lhs => rw [← coRight_form r']
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  conv_rhs => rw [← coRight_form r]
  simp

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

section Line

attribute [local instance] linePairing

/-- A vertex and the weight of a bubble pass the turned vertex onto the dual line. -/
theorem turn_vertex_cap (j : Fin 2) :
    D.T ◁ transpose D.T (D.Tᘁ : C) (vertexAt D j) ≫ (α_ D.T D.T (D.Tᘁ : C)).inv ≫
        vertexAt D j.rev ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom ≫
          D.T ◁ (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ≫ (ρ_ D.T).hom =
      D.T ◁ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ≫
        (α_ D.T (D.Tᘁ : C) D.T).inv ≫
          (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ▷ D.T ≫ (λ_ D.T).hom := by
  let U : C := (D.Tᘁ : C)
  let g := reversedWeight D (D.sheetBimodule j)
  let g' := reversedWeightInv D (D.sheetBimodule j)
  let τ := transpose D.T U (vertexAt D j)
  let v := vertexAt D j.rev
  let W := D.bubbleWeight
  let E : D.T ⊗ U ⟶ 𝟙_ C := evaluationTwisted θ D.T
  have ha := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hb := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have gg : g ≫ g' = 𝟙 D.T := by
    simp only [g, g', reversedWeight, reversedWeightInv, Category.assoc]
    rw [← reassoc_of% actLeftBy_naturality
        (actRightBy_actLeft (D.sheetBimodule j).actLeft_actRight (D.psi.hom ≫ D.psi.hom)),
      reassoc_of% actLeftBy_comp (D.sheetBimodule j).mul_actLeft _ ha.mul_right,
      actRightBy_comp (D.sheetBimodule j).actRight_mul _ hb.mul_left]
    simp [actLeftBy_id (D.sheetBimodule j).one_actLeft,
      actRightBy_id (D.sheetBimodule j).actRight_one]
  have gl : D.A ◁ g ≫ (D.sheetBimodule j).actLeft = (D.sheetBimodule j).actLeft ≫ g := by
    simp only [g, reversedWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actRightBy_actLeft (D.sheetBimodule j).actLeft_actRight,
      reassoc_of% whiskerLeft_actLeftBy (D.sheetBimodule j).mul_actLeft hb.mul_left hb.mul_right]
  have gr : g ▷ D.A ≫ (D.sheetBimodule j).actRight = (D.sheetBimodule j).actRight ≫ g := by
    simp only [g, reversedWeight, comp_whiskerRight, Category.assoc]
    rw [whiskerRight_actRightBy (D.sheetBimodule j).actRight_mul ha.mul_left ha.mul_right,
      reassoc_of% actLeftBy_actRight (D.sheetBimodule j).actLeft_actRight
        (D.psi.inv ≫ D.psi.inv)]
  simp only [sheetBimodule] at gl gr
  have : IsIso g := ⟨g', gg, reversedWeightInv_comp⟩
  have shift : v ≫ g ▷ D.T ≫ D.T ◁ W = W ▷ D.T ≫ D.T ◁ g ≫ v := by
    have e := congrArg (fun z => v ≫ z ≫ v) (bubbleWeight_crossing (isCrossing_line D j))
    simp only [v, Category.assoc, line_comp_bar] at e
    rw [reassoc_of% line_bar_comp D j] at e
    have c₁ : g ▷ D.T ≫ D.T ◁ W ≫ contraction (D.actAt j) D.bimodule.actLeft =
        contraction (D.actAt j) D.bimodule.actLeft ≫ g ▷ D.T ≫ D.T ◁ W := by
      rw [whiskerLeft_comp_contraction D D.actLeft_bubbleWeight,
        reassoc_of% whiskerRight_comp_contraction D gr]
    have c₂ : contraction (D.actAt j.rev) D.bimodule.actLeft ≫ W ▷ D.T ≫ D.T ◁ g =
        W ▷ D.T ≫ D.T ◁ g ≫ contraction (D.actAt j.rev) D.bimodule.actLeft := by
      rw [← reassoc_of% whiskerRight_comp_contraction D (actAt_bubbleWeight D j.rev),
        ← whiskerLeft_comp_contraction D gl]
    simp only [g, W, sheetBimodule] at c₁ c₂
    simp only [sheetBimodule] at e
    rw [c₁, reassoc_of% vertexAt_contraction D j, reassoc_of% c₂,
      contraction_vertexAt] at e
    exact e
  have cap : D.T ◁ (τ ≫ g ▷ U) ≫ (α_ D.T D.T U).inv ≫ v ▷ U ≫ (α_ D.T D.T U).hom ≫
      D.T ◁ E ≫ (ρ_ D.T).hom =
      D.T ◁ (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ≫ U ◁ g) ≫
        (α_ D.T U D.T).inv ≫ E ▷ D.T ≫ (λ_ D.T).hom := by
    have e := transposeBack_evaluation (X := D.T) (S := U) v
    rw [linePairing_evaluation] at e
    have b := line_bend D j
    rw [bendCrossingBar_eq_transposeBack, bendCrossing_eq_transpose] at b
    change τ ≫ g ▷ U ≫ transposeBack D.T U v =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ≫ U ◁ g at b
    rw [← b]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, E]
    rw [reassoc_of% e]
    simp
  rw [← cancel_mono g, Category.assoc, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ τ ⊗≫ v ▷ U ⊗≫ (D.T ◁ (W ▷ U ≫ E) ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      simp only [τ, v, W, E, g, U]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ τ ⊗≫ ((v ≫ g ▷ D.T ≫ D.T ◁ W) ▷ U) ⊗≫ D.T ◁ E ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ τ ≫ W ▷ (D.T ⊗ U)) ⊗≫ D.T ◁ (g ▷ U) ⊗≫ v ▷ U ⊗≫ D.T ◁ E ⊗≫ 𝟙 _ := by
      rw [shift]; monoidal
    _ = 𝟙 _ ⊗≫ (W ▷ (U ⊗ D.T) ≫ D.T ◁ (τ ≫ g ▷ U) ≫ (α_ D.T D.T U).inv ≫ v ▷ U ≫
          (α_ D.T D.T U).hom ≫ D.T ◁ E ≫ (ρ_ D.T).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (W ▷ (U ⊗ D.T) ≫
        D.T ◁ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) ⊗≫
          ((D.T ⊗ U) ◁ g ≫ E ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [cap]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ⊗≫
        W ▷ (U ⊗ D.T) ⊗≫ ((D.T ⊗ U) ◁ g ≫ E ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := W)]; monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [W, E, g, U]; monoidal

end Line

variable {X Y : D.CrossingObject} {M : C}

/-- A map into an object crossed back onto a line and closed by the weight of a bubble. -/
def stageColift (i : Fin 2) (q : M ⟶ X.X) : stageStrands D M ⟶ X.X :=
  (D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight) ▷ (D.Tᘁ : C) ≫
    (α_ X.X D.T (D.Tᘁ : C)).hom ≫ X.X ◁ evaluationTwisted θ D.T ≫ (ρ_ X.X).hom

/-- A colift is linear in the map. -/
theorem stageColift_add (i : Fin 2) (q q' : M ⟶ X.X) :
    stageColift i (q + q') = stageColift i q + stageColift i q' := by
  simp [stageColift]

/-- A colift commutes with scalars. -/
theorem stageColift_smul (i : Fin 2) (c : k) (q : M ⟶ X.X) :
    stageColift i (c • q) = c • stageColift i q := by
  simp [stageColift]

/-- The crossing back with the weight of a bubble is balanced above. -/
theorem sigmaBar_bubble_below (i : Fin 2) (q : M ⟶ X.X) :
    (D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight) ≫ X.below =
      D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight := by
  have e := whiskerLeft_comp_contraction (M := X.X) D (r := X.bimodule.actRight)
    D.actLeft_bubbleWeight
  simp only [CrossingObject.below, Category.assoc]
  rw [e]
  exact congrArg (D.T ◁ q ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (X.sigmaBar_below i)))

/-- A colift respects the left actions. -/
theorem stageColift_left (i : Fin 2) (q : M ⟶ X.X) :
    actFirstLeft (actFirstLeft D.bimodule.actLeft M) (D.Tᘁ : C) ≫ stageColift i q =
      D.A ◁ stageColift i q ≫ X.bimodule.actLeft := by
  have e : actFirstLeft D.bimodule.actLeft M ≫ D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight =
      D.A ◁ (D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight) ≫
        actFirstLeft X.bimodule.actLeft D.T := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← actFirstLeft_natural_snd_assoc, reassoc_of% (X.isCrossingBar_sigmaBar i).left,
      actFirstLeft_natural_snd]
  unfold stageColift
  generalize D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight = F at e ⊢
  calc
    _ = 𝟙 _ ⊗≫ (actFirstLeft D.bimodule.actLeft M ≫ F) ▷ (D.Tᘁ : C) ⊗≫
        X.X ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by simp only [actFirstLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (D.A ◁ F) ▷ (D.Tᘁ : C) ⊗≫ (X.bimodule.actLeft ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
        X.X ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      rw [e]; simp only [actFirstLeft]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A colift respects the right actions. -/
theorem stageColift_right (i : Fin 2) (q : M ⟶ X.X) :
    actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ M) ≫ stageColift i q =
      stageColift i q ▷ D.A ≫ X.bimodule.actRight := by
  refine (actRight_comm_of_coRight ?_).symm
  have hF := sigmaBar_bubble_below i q
  unfold stageColift
  generalize D.T ◁ q ≫ X.sigmaBar i ≫ X.X ◁ D.bubbleWeight = F at hF ⊢
  have hc : F ≫ coRight X.bimodule.actRight ▷ D.T ≫ (α_ X.X D.A D.T).hom =
      F ≫ X.X ◁ coLeft D.bimodule.actLeft := by
    rw [← hF, CrossingObject.below, Category.assoc, Category.assoc,
      contraction_coaction X.bimodule.actRight_mul D.bimodule.mul_actLeft]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ M) ◁ coRight (dualActLeft D.bimodule.actLeft) ≫
          F ▷ ((D.Tᘁ : C) ⊗ D.A)) ⊗≫ X.X ◁ evaluationTwisted θ D.T ▷ D.A ⊗≫ 𝟙 _ := by
      rw [coRight_actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ F ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ (D.T ◁ coRight (dualActLeft D.bimodule.actLeft) ≫
          (α_ D.T (D.Tᘁ : C) D.A).inv ≫ evaluationTwisted θ D.T ▷ D.A) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (F ≫ X.X ◁ coLeft D.bimodule.actLeft) ▷ (D.Tᘁ : C) ⊗≫
          (X.X ⊗ D.A) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [← bendInput_coLeft D.isRibbon D.symmetric, bendInput_evaluationTwisted D.isRibbon]
      monoidal
    _ = 𝟙 _ ⊗≫ F ▷ (D.Tᘁ : C) ⊗≫ (coRight X.bimodule.actRight ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
          (X.X ⊗ D.A) ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      rw [← hc]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A line and its dual closed over a contraction act through the coaction of the line. -/
theorem contraction_cap {Z : C} (l : D.A ⊗ Z ⟶ Z) :
    D.T ◁ contraction (dualActLeft D.bimodule.actLeft) l ≫ (α_ D.T (D.Tᘁ : C) Z).inv ≫
        (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ▷ Z ≫ (λ_ Z).hom =
      𝟙 _ ⊗≫ (D.bubbleWeight ≫ coLeft D.bimodule.actLeft) ▷ ((D.Tᘁ : C) ⊗ Z) ⊗≫
        D.A ◁ evaluationTwisted θ D.T ▷ Z ⊗≫ l := by
  rw [← coRight_contraction (dualActLeft D.bimodule.actLeft) l]
  calc
    _ = 𝟙 _ ⊗≫ (D.T ◁ (coRight (dualActLeft D.bimodule.actLeft) ▷ Z ≫
          (α_ (D.Tᘁ : C) D.A Z).hom ≫ (D.Tᘁ : C) ◁ l) ≫
            D.bubbleWeight ▷ ((D.Tᘁ : C) ⊗ Z)) ⊗≫ evaluationTwisted θ D.T ▷ Z ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ D.bubbleWeight ▷ ((D.Tᘁ : C) ⊗ Z) ⊗≫
        (D.T ◁ coRight (dualActLeft D.bimodule.actLeft)) ▷ Z ⊗≫
          ((D.T ⊗ (D.Tᘁ : C)) ◁ l ≫ evaluationTwisted θ D.T ▷ Z) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.bubbleWeight ▷ ((D.Tᘁ : C) ⊗ Z) ⊗≫
        (D.T ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.T (D.Tᘁ : C) D.A).inv ≫
          evaluationTwisted θ D.T ▷ D.A) ▷ Z ⊗≫ l := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← bendInput_coLeft D.isRibbon D.symmetric, bendInput_evaluationTwisted D.isRibbon]
      monoidal

/-- A crossing back and a vertex slide past each other when the crossings do. -/
theorem sigmaBar_slide {a i : Fin 2} {c : X.X ⊗ D.T ⟶ D.T ⊗ X.X}
    (hs : dblCross (X.sigma i) c ≫ vertexAt D a.rev ▷ X.X =
      X.X ◁ vertexAt D a.rev ≫ dblCross (X.sigma a) (X.sigma i))
    (ha : X.above i ▷ D.T ≫ crossPair (vertexAt D a.rev) c ≫ D.T ◁ X.sigmaBar i =
      crossPair (vertexAt D a.rev) c ≫ D.T ◁ X.sigmaBar i) :
    crossPair (vertexAt D a.rev) c ≫ D.T ◁ X.sigmaBar i =
      X.sigmaBar i ▷ D.T ≫ crossPair (X.sigma a) (vertexAt D a.rev) := by
  have e := congrArg (fun z => X.sigmaBar i ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ z ≫
    (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar i) hs
  simp only [dblCross, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, X.sigmaBar_sigma, ← MonoidalCategory.whiskerLeft_comp,
    X.sigma_sigmaBar] at e
  have b : X.X ◁ vertexAt D a.rev ≫ (α_ X.X D.T D.T).inv ≫ X.sigma a ▷ D.T ≫
      (α_ D.T X.X D.T).hom ≫ D.T ◁ X.below =
      X.X ◁ vertexAt D a.rev ≫ (α_ X.X D.T D.T).inv ≫ X.sigma a ▷ D.T ≫
        (α_ D.T X.X D.T).hom := by
    conv_rhs => rw [← vertexAt_contraction D a, MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% below_crossing_pass D (X.isCrossing_sigma a)]
    simp [CrossingObject.below]
  rw [← ha]
  simp only [crossPair, Category.assoc]
  rw [e, b]

/-- The slide past the line that passes. -/
theorem sigmaBar_slide_pass (i : Fin 2) :
    crossPair (vertexAt D i.rev) (crossLeftwards (decide (i = 0)) D.T X.X).hom ≫
        D.T ◁ X.sigmaBar i =
      X.sigmaBar i ▷ D.T ≫ crossPair (X.sigma i) (vertexAt D i.rev) := by
  refine sigmaBar_slide (slideBar_vertexAt (isWeightlessCrossing_sigma X) i) ?_
  have e := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft) (l' := X.bimodule.actLeft)
    (vertexAt_right D i) (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, DefectTQFT.contraction_actFirstRight,
    Category.assoc] at e
  simp only [crossLeftwards_not, crossLeftwards_not_inv] at e
  have pass : X.above i ▷ D.T ≫
      crossPair (vertexAt D i.rev) (crossLeftwards (decide (i = 0)) D.T X.X).hom =
      crossPair (vertexAt D i.rev) (crossLeftwards (decide (i = 0)) D.T X.X).hom ≫
        D.T ◁ X.above i := by
    have e' := congrArg (fun z => (α_ D.T X.X D.T).hom ≫
      D.T ◁ (crossLeftwards (decide (i = 0)) D.T X.X).hom ≫ (α_ D.T D.T X.X).inv ≫ z ≫
        (α_ D.T D.T X.X).hom) e
    simp only [crossPair, Category.assoc]
    simpa [CrossingObject.above] using e'.symm
  rw [reassoc_of% pass, ← MonoidalCategory.whiskerLeft_comp, X.above_sigmaBar]

/-- The slide between the two sheets. -/
theorem sigmaBar_slide_snd :
    crossPair D.vertexBar (X.sigma 1) ≫ D.T ◁ X.sigmaBar 0 =
      X.sigmaBar 0 ▷ D.T ≫ crossPair (X.sigma 1) D.vertexBar := by
  refine sigmaBar_slide (a := 1) (i := 0) X.dblCross_slide_snd ?_
  have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt 0) (r' := D.actAt 0) (by simp)
    (X.isCrossing_sigma 1).left.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  have v := contraction_vertexAt D (0 : Fin 2)
  have h : X.above 0 ▷ D.T ≫ crossPair (vertexAt D (1 : Fin 2).rev) (X.sigma 1) =
      crossPair (vertexAt D (1 : Fin 2).rev) (X.sigma 1) := by
    change _ ≫ crossPair (vertexAt D 0) _ = crossPair (vertexAt D 0) _
    conv_rhs => rw [crossPair, ← v, comp_whiskerRight_assoc]
    simp only [crossPair, CrossingObject.above] at e ⊢
    have e' := congrArg (fun z => (α_ D.T X.X D.T).hom ≫ z ≫ (α_ D.T D.T X.X).inv ≫
      vertexAt D 0 ▷ X.X ≫ (α_ D.T D.T X.X).hom) e
    simpa using e'.symm
  rw [reassoc_of% h]

/-- **A colift commutes with the crossings of the strands**, when the map does and a crossing
back slides past the vertex. -/
theorem stageColift_cross {a i : Fin 2} {κ : M ⊗ D.T ⟶ D.T ⊗ M}
    {c : X.X ⊗ D.T ⟶ D.T ⊗ X.X} {q : M ⟶ X.X} (hq : κ ≫ D.T ◁ q = q ▷ D.T ≫ c)
    (hs : crossPair (vertexAt D a.rev) c ≫ D.T ◁ X.sigmaBar i =
      X.sigmaBar i ▷ D.T ≫ crossPair (X.sigma a) (vertexAt D a.rev)) :
    crossPair (crossPair (vertexAt D a.rev) κ) (transpose D.T (D.Tᘁ : C) (vertexAt D a)) ≫
        D.T ◁ stageColift i q =
      stageColift i q ▷ D.T ≫ X.sigma a := by
  let U : C := (D.Tᘁ : C)
  let τ := transpose D.T U (vertexAt D a)
  let v := vertexAt D a.rev
  let F := D.T ◁ q ≫ X.sigmaBar i
  let W := D.bubbleWeight
  let E : D.T ⊗ U ⟶ 𝟙_ C := evaluationTwisted θ D.T
  have h₁ : crossPair v κ ≫ D.T ◁ F = F ▷ D.T ≫ crossPair (X.sigma a) v := by
    have n : crossPair v κ ≫ D.T ◁ (D.T ◁ q) = (D.T ◁ q) ▷ D.T ≫ crossPair v c := by
      simp only [crossPair]
      calc
        _ = 𝟙 _ ⊗≫ D.T ◁ κ ⊗≫ (v ▷ M ≫ (D.T ⊗ D.T) ◁ q) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ D.T ◁ (κ ≫ D.T ◁ q) ⊗≫ v ▷ X.X ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
        _ = _ := by rw [hq]; monoidal
    simp only [F, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% n, hs]
  have hb : (F ≫ X.X ◁ W) ≫ X.below = F ≫ X.X ◁ W := by
    simpa [F, W] using sigmaBar_bubble_below i q
  have bal : X.X ◁ D.bimodule.actLeft ≫ X.sigma a =
      (α_ X.X D.A D.T).inv ≫ X.bimodule.actRight ▷ D.T ≫ X.sigma a := by
    have e : IsBalancedPairing X.bimodule.actRight D.bimodule.actLeft (X.sigma a) := by
      rw [← X.below_sigma a]
      exact (contraction_isBalanced X.bimodule.actRight_mul D.bimodule.mul_actLeft).comp _
    unfold IsBalancedPairing at e
    rw [e, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (D.T ⊗ M) ◁ τ ⊗≫ (crossPair v κ ≫ D.T ◁ F) ▷ U ⊗≫
        D.T ◁ X.X ◁ (W ▷ U ≫ E) ⊗≫ 𝟙 _ := by
      simp only [stageColift, crossPair, τ, v, F, W, E, U]
      monoidal
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ M) ◁ τ ≫ F ▷ (D.T ⊗ U)) ⊗≫ X.X ◁ v ▷ U ⊗≫
        (X.sigma a ▷ (D.T ⊗ U) ≫ (D.T ⊗ X.X) ◁ (W ▷ U ≫ E)) ⊗≫ 𝟙 _ := by
      rw [h₁]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ F ▷ (U ⊗ D.T) ⊗≫ X.X ◁ (D.T ◁ τ ≫ (α_ D.T D.T U).inv ≫ v ▷ U ≫
          (α_ D.T D.T U).hom ≫ D.T ◁ (W ▷ U ≫ E) ≫ (ρ_ D.T).hom) ⊗≫ X.sigma a := by
      rw [whisker_exchange (f := F), ← whisker_exchange (f := X.sigma a)]; monoidal
    _ = 𝟙 _ ⊗≫ (F ≫ X.X ◁ W ≫ X.X ◁ coLeft D.bimodule.actLeft) ▷ (U ⊗ D.T) ⊗≫
          (X.X ⊗ D.A) ◁ E ▷ D.T ⊗≫ (X.X ◁ D.bimodule.actLeft ≫ X.sigma a) := by
      simp only [τ, v, W, E, U, turn_vertex_cap a, contraction_cap]
      monoidal
    _ = 𝟙 _ ⊗≫ (F ≫ X.X ◁ W ≫ X.X ◁ coLeft D.bimodule.actLeft) ▷ (U ⊗ D.T) ⊗≫
          ((X.X ⊗ D.A) ◁ E ≫ X.bimodule.actRight ▷ 𝟙_ C) ▷ D.T ⊗≫ X.sigma a := by
      rw [bal]; monoidal
    _ = 𝟙 _ ⊗≫ ((F ≫ X.X ◁ W) ≫ X.below) ▷ (U ⊗ D.T) ⊗≫ X.X ◁ E ▷ D.T ⊗≫ X.sigma a := by
      rw [whisker_exchange, CrossingObject.below, ← coLeft_contraction]; monoidal
    _ = _ := by
      rw [hb]; simp only [stageColift, F, W, E, U]; monoidal

/-- A lift and then a colift is the loop of the line. -/
theorem stageLift_colift (i : Fin 2) (p : X.X ⟶ M) (q : M ⟶ Y.X) :
    stageLift i p ≫ stageColift i q = lineLoop i (p ≫ q) := by
  rw [lineLoop, loop_whiskerLeft_comm]
  simp only [stageLift, stageColift, tensorRightHomEquiv, Equiv.coe_fn_mk, loop, throughLine]
  monoidal

/-- A map before a crossing is told apart. -/
theorem eq_of_whiskerRight_sigma (i : Fin 2) {N : C} {f g : N ⟶ X.X}
    (h : f ▷ D.T ≫ X.sigma i = g ▷ D.T ≫ X.sigma i) : f = g := by
  have e := congrArg (fun z => D.average (z ≫ X.sigmaBar i)) h
  simpa [Category.assoc, X.sigma_sigmaBar, average_whiskerRight_comp, CrossingObject.below,
    average_contraction D X.bimodule.actRight_one] using e

/-- A map out of a part that commutes with its crossing absorbs the idempotent. -/
theorem absorb_source (i : Fin 2) {N : C} {f : N ⟶ X.X} {e : N ⟶ N}
    {t : N ⊗ D.T ⟶ D.T ⊗ N} (ht : e ▷ D.T ≫ t = t)
    (h : t ≫ D.T ◁ f = f ▷ D.T ≫ X.sigma i) : e ≫ f = f := by
  refine eq_of_whiskerRight_sigma i ?_
  rw [comp_whiskerRight_assoc, ← h, reassoc_of% ht]

variable [IsIdempotentComplete C] {S : C}

/-- A colift through both lines has the crossings of a pipe and absorbs its gluings. -/
theorem stageColift_pipe (q : S ⟶ X.X) :
    (∀ i, pipeCross D S i ≫ D.T ◁ stageColift 0 (stageColift 1 q) =
        stageColift 0 (stageColift 1 q) ▷ D.T ≫ X.sigma i) ∧
      pipeProj D S ≫ pipeIncl D S ≫ stageColift 0 (stageColift 1 q) =
        stageColift 0 (stageColift 1 q) := by
  have hin : innerCross D S ≫ D.T ◁ stageColift 1 q = stageColift 1 q ▷ D.T ≫ X.sigma 1 :=
    stageColift_cross (a := 1) (crossLeftwards_natural_snd false D.T q).symm
      (sigmaBar_slide_pass 1)
  have hc₀ : pipeCross D S 0 ≫ D.T ◁ stageColift 0 (stageColift 1 q) =
      stageColift 0 (stageColift 1 q) ▷ D.T ≫ X.sigma 0 :=
    stageColift_cross (a := 0) (crossLeftwards_natural_snd true D.T _).symm
      (sigmaBar_slide_pass 0)
  have hc₁ : pipeCross D S 1 ≫ D.T ◁ stageColift 0 (stageColift 1 q) =
      stageColift 0 (stageColift 1 q) ▷ D.T ≫ X.sigma 1 :=
    stageColift_cross (a := 1) hin sigmaBar_slide_snd
  refine ⟨Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩, ?_⟩
  rw [← Category.assoc, pipeProj_incl, Category.assoc,
    absorb_source 1 (partSlide_pipe D S).snd.below hc₁,
    absorb_source 0 (partSlide_pipe D S).fst.below hc₀]

/-- The morphism out of a pipe of a map out of its core. -/
def pipeColift (q : S ⟶ X.X) : pipeObject D S ⟶ X :=
  let h : pipeStrands D S ⟶ X.X := stageColift 0 (stageColift 1 q)
  have hl : (pipeBimodule D S).actLeft ≫ h = D.A ◁ h ≫ X.bimodule.actLeft := stageColift_left 0 _
  have hr : (pipeBimodule D S).actRight ≫ h = h ▷ D.A ≫ X.bimodule.actRight :=
    stageColift_right 0 _
  have hE : pipeProj D S ≫ pipeIncl D S ≫ h = h := (stageColift_pipe q).2
  ⟨pipeIncl D S ≫ h,
    by
      change D.A ◁ (pipeIncl D S ≫ h) ≫ X.bimodule.actLeft =
        (D.A ◁ pipeIncl D S ≫ (pipeBimodule D S).actLeft ≫ pipeProj D S) ≫ pipeIncl D S ≫ h
      simp only [Category.assoc, hE, hl, MonoidalCategory.whiskerLeft_comp],
    by
      change (pipeIncl D S ≫ h) ▷ D.A ≫ X.bimodule.actRight =
        (pipeIncl D S ▷ D.A ≫ (pipeBimodule D S).actRight ≫ pipeProj D S) ≫ pipeIncl D S ≫ h
      simp only [Category.assoc, hE, hr, comp_whiskerRight],
    fun i => by
      refine tau_comm_of_sigma (X := pipeObject D S) i ?_
      have e : (pipeIncl D S ≫ h) ▷ D.T ≫ X.sigma i =
          (pipeIncl D S ▷ D.T ≫ pipeCross D S i ≫ D.T ◁ pipeProj D S) ≫
            D.T ◁ (pipeIncl D S ≫ h) := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hE]
        rw [comp_whiskerRight_assoc, (stageColift_pipe q).1 i]
      exact e.trans (congrArg (fun z => z ≫ D.T ◁ (pipeIncl D S ≫ h))
        (pipeObject_sigma D S i).symm)⟩

/-- The strands of the morphism out of a pipe. -/
theorem pipeProj_colift (q : S ⟶ X.X) :
    pipeProj D S ≫ (pipeColift q).1 = stageColift 0 (stageColift 1 q) :=
  (stageColift_pipe q).2

/-- A morphism into a pipe and one out of it compose to two loops around their maps. -/
theorem pipeLift_colift_val (p : X.X ⟶ S) (q : S ⟶ Y.X) :
    (pipeLift p ≫ pipeColift q).1 = lineLoop 0 (lineLoop 1 (p ≫ q)) := by
  change (pipeLift p).1 ≫ (pipeColift q).1 = _
  refine Eq.trans ?_ ((stageLift_colift 0 (stageLift 1 p) (stageColift 1 q)).trans
    (congrArg (lineLoop 0) (stageLift_colift 1 p q)))
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ stageColift 0 (stageColift 1 q)) (pipeLift_incl p))

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **A morphism into a pipe and one out of it compose to the average of their maps**, up to a
scalar. -/
theorem pipeLift_colift (p : X.X ⟶ S) (q : S ⟶ Y.X) :
    ((D.phi ^ 4 : kˣ) : k) • (pipeLift p ≫ pipeColift q).1 = (averageMap (p ≫ q)).1 := by
  rw [← smul_averageActRight_lineLoop_lineLoop, ← pipeLift_colift_val,
    averageActRight_eq_self (pipeLift p ≫ pipeColift q).2.2.1]

end FieldTheoryResults.Orbifold

end
