/-
Crossings of the parts of a glued object.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Linear
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Split
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairActions
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleCrossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.ReversedInverse

/-!
# Crossings that invert to an idempotent

A line crosses an object that is yet to be glued by crossings that are inverse to each other up
to the idempotent of the gluing.  Two such objects give a third by gluing them next to each
other, and one gives another by letting a plain object pass beside it.

## Main definitions

* `FieldTheoryResults.Orbifold.IsPartCrossing`: such crossings.
* `FieldTheoryResults.Orbifold.passBimodule`: a bimodule with an object beside it that the right action
  passes.

## Main results

* `FieldTheoryResults.Orbifold.IsPartCrossing.pair`, `IsPartCrossing.pass`: the two operations.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X Y : C}

variable (D) in
/-- Linear crossings of a bimodule that undo each other up to an idempotent bimodule map. -/
structure IsPartCrossing (P : BimoduleStructure D.A D.A X) (i : Fin 2) (e : X ⟶ X)
    (t : X ⊗ D.T ⟶ D.T ⊗ X) (t' : D.T ⊗ X ⟶ X ⊗ D.T) : Prop where
  /-- The crossing is linear. -/
  crossing : D.IsCrossing P i t
  /-- The crossing back is linear. -/
  crossingBar : D.IsCrossingBar P i t'
  /-- The map is idempotent. -/
  idem : e ≫ e = e
  /-- It is linear on the left. -/
  left : D.A ◁ e ≫ P.actLeft = P.actLeft ≫ e
  /-- It is linear on the right. -/
  right : e ▷ D.A ≫ P.actRight = P.actRight ≫ e
  /-- The crossing absorbs it below. -/
  below : e ▷ D.T ≫ t = t
  /-- The crossing absorbs it above. -/
  above : t ≫ D.T ◁ e = t
  /-- The crossing back absorbs it above. -/
  aboveBar : D.T ◁ e ≫ t' = t'
  /-- The crossing back absorbs it below. -/
  belowBar : t' ≫ e ▷ D.T = t'
  /-- Crossing and crossing back is the idempotent with the contraction. -/
  comp_bar : t ≫ t' = e ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft
  /-- Crossing back and crossing is the idempotent with the contraction. -/
  bar_comp : t' ≫ t = D.T ◁ e ≫ contraction (D.actAt i) P.actLeft

/-- Inverse crossings are crossings of a part with nothing to glue. -/
theorem IsPartCrossing.of_inverse {P : BimoduleStructure D.A D.A X} {i : Fin 2}
    {t : X ⊗ D.T ⟶ D.T ⊗ X} {t' : D.T ⊗ X ⟶ X ⊗ D.T} (h : D.IsCrossing P i t)
    (h' : D.IsCrossingBar P i t') (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft)
    (st : t' ≫ t = contraction (D.actAt i) P.actLeft) : IsPartCrossing D P i (𝟙 X) t t' where
  crossing := h
  crossingBar := h'
  idem := Category.id_comp _
  left := by simp
  right := by simp
  below := by simp
  above := by simp
  aboveBar := by simp
  belowBar := by simp
  comp_bar := by simp [ts]
  bar_comp := by simp [st]

variable {P : BimoduleStructure D.A D.A X} {Q : BimoduleStructure D.A D.A Y} {i : Fin 2}
  {e : X ⟶ X} {f : Y ⟶ Y} {t : X ⊗ D.T ⟶ D.T ⊗ X} {t' : D.T ⊗ X ⟶ X ⊗ D.T}
  {s : Y ⊗ D.T ⟶ D.T ⊗ Y} {s' : D.T ⊗ Y ⟶ Y ⊗ D.T}

variable (P Q e f) in
/-- The idempotent of two parts glued next to each other. -/
def glue : X ⊗ Y ⟶ X ⊗ Y :=
  e ▷ Y ≫ X ◁ f ≫ contraction P.actRight Q.actLeft

/-- A bimodule map of the first factor commutes with the contraction of the two. -/
theorem whiskerRight_contraction_comm (he : e ▷ D.A ≫ P.actRight = P.actRight ≫ e) :
    e ▷ Y ≫ contraction P.actRight Q.actLeft = contraction P.actRight Q.actLeft ≫ e ▷ Y := by
  simpa using contraction_natural (g := 𝟙 Y) (l := Q.actLeft) (l' := Q.actLeft) he (by simp)

/-- A bimodule map of the second factor commutes with the contraction of the two. -/
theorem whiskerLeft_snd_contraction_comm (hf : D.A ◁ f ≫ Q.actLeft = Q.actLeft ≫ f) :
    X ◁ f ≫ contraction P.actRight Q.actLeft = contraction P.actRight Q.actLeft ≫ X ◁ f := by
  simpa using contraction_natural (f := 𝟙 X) (r := P.actRight) (r' := P.actRight) (by simp) hf

/-- Two parts next to each other are glued to a part. -/
theorem IsPartCrossing.pair (h : IsPartCrossing D P i e t t')
    (h' : IsPartCrossing D Q i f s s') :
    IsPartCrossing D (pairBimodule P Q) i (glue P Q e f) (crossPair t s) (crossPairBar t' s') := by
  have cI : contraction P.actRight Q.actLeft ≫ contraction P.actRight Q.actLeft =
      contraction P.actRight Q.actLeft :=
    contraction_comp D.comul_mul P.actRight_one P.actRight_mul
      (contraction_isBalanced P.actRight_mul Q.mul_actLeft)
  have ce := whiskerRight_contraction_comm (Q := Q) h.right
  have cf := whiskerLeft_snd_contraction_comm (P := P) h'.left
  refine ⟨h.crossing.pair h'.crossing, h.crossingBar.pair h'.crossingBar, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [glue, Category.assoc]
    rw [← reassoc_of% ce, ← reassoc_of% cf, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      h.idem, ← MonoidalCategory.whiskerLeft_comp_assoc, h'.idem, cI]
  · simp only [glue, pairBimodule, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [contraction_actFirstLeft_comm P Q, reassoc_of% actFirstLeft_natural_snd P.actLeft f]
    have he : D.A ◁ e ▷ Y ≫ actFirstLeft P.actLeft Y = actFirstLeft P.actLeft Y ≫ e ▷ Y := by
      simp only [actFirstLeft, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
        h.left]
    rw [reassoc_of% he]
  · simp only [glue, pairBimodule, comp_whiskerRight, Category.assoc]
    rw [contraction_actSecondRight_comm P Q,
      reassoc_of% show (X ◁ f) ▷ D.A ≫ actSecondRight Q.actRight X =
        actSecondRight Q.actRight X ≫ X ◁ f from ?_,
      reassoc_of% actSecondRight_natural_fst Q.actRight e]
    simp only [actSecondRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, h'.right]
  · simp only [glue, comp_whiskerRight, Category.assoc]
    rw [contraction_whiskerRight_crossPair h.crossing.below_comp h'.crossing.left,
      whiskerRight_snd_crossPair, h'.below, crossPair, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, h.below]
  · simp only [glue, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% crossPair_whiskerLeft_fst, h.above, reassoc_of% crossPair_whiskerLeft_snd,
      h'.above, crossPair_whiskerLeft_contraction h.crossing.right h'.crossing.comp_above]
  · simp only [glue, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [contraction_whiskerLeft_crossPairBar h.crossingBar.right h'.crossingBar.above_comp]
    simp only [crossPairBar]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      h'.aboveBar, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h.aboveBar]
  · simp only [glue, comp_whiskerRight]
    simp only [crossPairBar, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, h.belowBar,
      ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      h'.belowBar]
    simpa [crossPairBar] using
      crossPairBar_contraction_whiskerRight h.crossingBar.comp_below h'.crossingBar.left
  · have e₁ : contraction P.actRight (actFirstLeft Q.actLeft D.T) ≫ X ◁ s =
        X ◁ s ≫ contraction P.actRight (actFirstLeft D.bimodule.actLeft Y) := by
      simpa using (contraction_natural (f := 𝟙 X) (r := P.actRight) (r' := P.actRight) (by simp)
        h'.crossing.left.symm).symm
    calc
      _ = (α_ X Y D.T).hom ≫ X ◁ s ≫ (α_ X D.T Y).inv ≫ (t ≫ t') ▷ Y ≫ (α_ X D.T Y).hom ≫
          X ◁ s' ≫ (α_ X Y D.T).inv := by simp [crossPair, crossPairBar]
      _ = (α_ X Y D.T).hom ≫ e ▷ (Y ⊗ D.T) ≫
          (X ◁ s ≫ contraction P.actRight (actFirstLeft D.bimodule.actLeft Y)) ≫
          X ◁ s' ≫ (α_ X Y D.T).inv := by
        rw [h.comp_bar, contraction_actFirstLeft]
        simp only [comp_whiskerRight, Category.assoc]
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
      _ = (e ▷ Y ≫ contraction P.actRight Q.actLeft ≫ X ◁ f) ▷ D.T ≫
          (α_ X Y D.T).hom ≫ X ◁ contraction Q.actRight D.bimodule.actLeft ≫
            (α_ X Y D.T).inv := by
        rw [← e₁, contraction_actFirstLeft]
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, h'.comp_bar]
        simp
      _ = _ := by
        simp only [glue, pairBimodule, contraction_actSecondRight]
        rw [← cf]
  · have e₁ : contraction (actSecondRight (D.actAt i) X) Q.actLeft ≫ t ▷ Y =
        t ▷ Y ≫ contraction (actSecondRight P.actRight D.T) Q.actLeft := by
      simpa using (contraction_natural (g := 𝟙 Y) (l := Q.actLeft) (l' := Q.actLeft)
        h.crossing.right.symm (by simp)).symm
    have e₂ : contraction (D.actAt i) (actFirstLeft P.actLeft Y) ≫
        D.T ◁ (X ◁ f ≫ contraction P.actRight Q.actLeft) =
        D.T ◁ (X ◁ f ≫ contraction P.actRight Q.actLeft) ≫
          contraction (D.actAt i) (actFirstLeft P.actLeft Y) := by
      refine (whiskerLeft_contraction_comm i ?_).symm
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, contraction_actFirstLeft_comm P Q,
        reassoc_of% actFirstLeft_natural_snd P.actLeft f]
    calc
      _ = (α_ D.T X Y).inv ≫ t' ▷ Y ≫ (α_ X D.T Y).hom ≫ X ◁ (s' ≫ s) ≫ (α_ X D.T Y).inv ≫
          t ▷ Y ≫ (α_ D.T X Y).hom := by simp [crossPair, crossPairBar]
      _ = (α_ D.T X Y).inv ≫ t' ▷ Y ≫ (X ⊗ D.T) ◁ f ≫
          (contraction (actSecondRight (D.actAt i) X) Q.actLeft ≫ t ▷ Y) ≫
            (α_ D.T X Y).hom := by
        rw [h'.bar_comp, contraction_actSecondRight]
        simp
      _ = (α_ D.T X Y).inv ≫ (t' ≫ t) ▷ Y ≫ (α_ D.T X Y).hom ≫
          D.T ◁ (X ◁ f ≫ contraction P.actRight Q.actLeft) := by
        rw [e₁, contraction_actSecondRight]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
        simp
      _ = D.T ◁ e ▷ Y ≫ contraction (D.actAt i) (actFirstLeft P.actLeft Y) ≫
          D.T ◁ (X ◁ f ≫ contraction P.actRight Q.actLeft) := by
        rw [h.bar_comp, contraction_actFirstLeft]
        simp
      _ = _ := by
        rw [e₂]
        simp [glue, pairBimodule]

variable (ov : Bool)

/-- An object beside a bimodule that the right action passes. -/
def passBimodule (P : BimoduleStructure D.A D.A X) (S : C) :
    BimoduleStructure D.A D.A (X ⊗ S) where
  actLeft := actFirstLeft P.actLeft S
  actRight := actFirstRight ov P.actRight S
  one_actLeft := by
    simp only [actFirstLeft]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.one_actLeft]
    monoidal
  mul_actLeft := by
    simp only [actFirstLeft]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.mul_actLeft]
    monoidal
  actRight_one := by
    simp only [actFirstRight]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (S ◁ η[D.A] ≫ (crossLeftwards ov D.A S).hom) ⊗≫ P.actRight ▷ S := by
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η[D.A] ≫ P.actRight) ▷ S := by
        rw [DefectTQFT.crossLeftwards_unit]; monoidal
      _ = _ := by rw [P.actRight_one]; monoidal
  actRight_mul := by
    simp only [actFirstRight]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (S ◁ μ[D.A] ≫ (crossLeftwards ov D.A S).hom) ⊗≫ P.actRight ▷ S := by
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (crossLeftwards ov D.A S).hom ▷ D.A ⊗≫
          (X ⊗ D.A) ◁ (crossLeftwards ov D.A S).hom ⊗≫
          (X ◁ μ[D.A] ≫ P.actRight) ▷ S := by
        rw [crossLeftwards_naturality, crossLeftwards_tensor]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (crossLeftwards ov D.A S).hom ▷ D.A ⊗≫
          ((X ⊗ D.A) ◁ (crossLeftwards ov D.A S).hom ≫ P.actRight ▷ (D.A ⊗ S)) ⊗≫
          P.actRight ▷ S := by
        rw [P.actRight_mul]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  actLeft_actRight := by
    simp only [actFirstLeft, actFirstRight]
    calc
      _ = 𝟙 _ ⊗≫ (P.actLeft ▷ (S ⊗ D.A) ≫ X ◁ (crossLeftwards ov D.A S).hom) ⊗≫
          P.actRight ▷ S := by monoidal
      _ = 𝟙 _ ⊗≫ D.A ◁ X ◁ (crossLeftwards ov D.A S).hom ⊗≫
          (P.actLeft ▷ D.A ≫ P.actRight) ▷ S := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [P.actLeft_actRight]; monoidal

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A strand that passes takes an action of the line past. -/
theorem actSecondRight_cross {T A : C} (r : T ⊗ A ⟶ T) (S : C) :
    actSecondRight r S ≫ (crossLeftwards ov T S).hom =
      (crossLeftwards ov T S).hom ▷ A ≫ actFirstRight ov r S := by
  simp only [actSecondRight, actFirstRight, Category.assoc]
  rw [crossLeftwards_naturality, crossLeftwards_tensor]
  simp

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A strand that passes back takes an action of the line past. -/
theorem actFirstRight_crossInv {T A : C} (r : T ⊗ A ⟶ T) (S : C) :
    actFirstRight ov r S ≫ (crossLeftwards ov T S).inv =
      (crossLeftwards ov T S).inv ▷ A ≫ actSecondRight r S := by
  rw [Iso.comp_inv_eq, Category.assoc, actSecondRight_cross, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- A part with an object beside it that the line passes is a part. -/
theorem IsPartCrossing.pass (h : IsPartCrossing D P i e t t') (S : C) :
    IsPartCrossing D (passBimodule (decide (i = 0)) P S) i (e ▷ S)
      (crossPair t (crossLeftwards (decide (i = 0)) D.T S).hom)
      (crossPairBar t' (crossLeftwards (decide (i = 0)) D.T S).inv) := by
  generalize hov : decide (i = 0) = ov
  have hl : contraction (D.actAt i) (actFirstLeft P.actLeft S) =
      (α_ D.T X S).inv ≫ contraction (D.actAt i) P.actLeft ▷ S ≫ (α_ D.T X S).hom :=
    contraction_actFirstLeft _ _ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [passBimodule, DefectTQFT.contraction_actFirstRight, crossPair, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, h.crossing.below_comp]
  · exact crossPair_contraction h.crossing.comp_above
  · exact crossPair_left h.crossing.left
  · simp only [passBimodule, crossPair]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (actSecondRight (D.actAt i) S ≫ (crossLeftwards ov D.T S).hom) ⊗≫
          t ▷ S ⊗≫ 𝟙 _ := by simp only [actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (crossLeftwards ov D.T S).hom ▷ D.A ⊗≫
          (X ⊗ D.T) ◁ (crossLeftwards ov D.A S).hom ⊗≫
          (actSecondRight (D.actAt i) X ≫ t) ▷ S ⊗≫ 𝟙 _ := by
        rw [actSecondRight_cross]; simp only [actFirstRight, actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (crossLeftwards ov D.T S).hom ▷ D.A ⊗≫
          ((X ⊗ D.T) ◁ (crossLeftwards ov D.A S).hom ≫ t ▷ (D.A ⊗ S)) ⊗≫
          D.T ◁ P.actRight ▷ S ⊗≫ 𝟙 _ := by
        rw [h.crossing.right]; simp only [actSecondRight]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [actFirstRight, actSecondRight]; monoidal
  · rw [hov]
    exact crossPair_right_other (hov ▸ h.crossing.rightOther) (actSecondRight_cross ov _ S)
  · exact contraction_crossPairBar h.crossingBar.above_comp
  · simp only [passBimodule, DefectTQFT.contraction_actFirstRight, crossPairBar, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, h.crossingBar.comp_below]
  · exact crossPairBar_left h.crossingBar.left
  · simp only [passBimodule, crossPairBar]
    calc
      _ = 𝟙 _ ⊗≫ (D.T ⊗ X) ◁ (crossLeftwards ov D.A S).hom ⊗≫
          (actSecondRight P.actRight D.T ≫ t') ▷ S ⊗≫
          X ◁ (crossLeftwards ov D.T S).inv ⊗≫ 𝟙 _ := by
        simp only [actSecondRight, actFirstRight]; monoidal
      _ = 𝟙 _ ⊗≫ ((D.T ⊗ X) ◁ (crossLeftwards ov D.A S).hom ≫ t' ▷ (D.A ⊗ S)) ⊗≫
          X ◁ D.actAt i ▷ S ⊗≫ X ◁ (crossLeftwards ov D.T S).inv ⊗≫ 𝟙 _ := by
        rw [h.crossingBar.right]; simp only [actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ t' ▷ (S ⊗ D.A) ⊗≫
          X ◁ (actFirstRight ov (D.actAt i) S ≫ (crossLeftwards ov D.T S).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [actFirstRight]; monoidal
      _ = _ := by rw [actFirstRight_crossInv]; simp only [actSecondRight]; monoidal
  · rw [hov]
    exact crossPairBar_right_other (hov ▸ h.crossingBar.rightOther) (actFirstRight_crossInv ov _ S)
  · rw [← comp_whiskerRight, h.idem]
  · simp only [passBimodule, actFirstLeft, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight, h.left]
  · simp only [passBimodule]
    exact actFirstRight_natural_fst ov h.right S
  · simp only [crossPair]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h.below]
  · rw [crossPair_whiskerLeft_fst, h.above]
  · simp only [crossPairBar]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h.aboveBar]
  · simp only [crossPairBar, Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, h.belowBar]
  · simp only [passBimodule, DefectTQFT.contraction_actFirstRight, crossPair, crossPairBar,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc t, h.comp_bar, comp_whiskerRight_assoc,
      ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
    simp
  · simp only [passBimodule, crossPair, crossPairBar, hl, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, h.bar_comp]
    simp

end FieldTheoryResults.Orbifold

end
