/-
A weightless crossing that slides is invertible with the line reversed.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Reversed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.SheetCancel
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.CrossingInverse
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weightless

/-!
# The laws with the line reversed follow from the slides

A linear crossing with a linear inverse that slides past the vertex where it is crossed by a
braiding is invertible with the line reversed too.  So weightless crossings of a bimodule give
an object of `C_A` without further laws.

## Main definitions

* `FieldTheoryResults.Orbifold.dualBimodule`: the two dual actions on a dual.

## Main results

* `FieldTheoryResults.Orbifold.bendBar_bend`, `FieldTheoryResults.Orbifold.bend_bendBar`: the two laws.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {X : C}

/-- The dual of a bimodule, with the two dual actions. -/
def dualBimodule (P : BimoduleStructure D.A D.A X) : BimoduleStructure D.A D.A (Xᘁ : C) where
  actLeft := dualActRight θ P.actRight
  actRight := dualActLeft P.actLeft
  one_actLeft := dualActRight_one D.isRibbon P.actRight_one
  mul_actLeft := dualActRight_mul D.isRibbon P.actRight_mul
  actRight_one := dualActLeft_one P.one_actLeft
  actRight_mul := dualActLeft_mul P.mul_actLeft
  actLeft_actRight := dualActRight_dualActLeft D.isRibbon P.actLeft_actRight

variable {D} {P : BimoduleStructure D.A D.A X} {i : Fin 2} {t : X ⊗ D.T ⟶ D.T ⊗ X}
  {t' : D.T ⊗ X ⟶ X ⊗ D.T}

/-- A bent crossing is left linear when the crossing is balanced above. -/
theorem bendCrossing_left (h : D.IsCrossing P i t) :
    actFirstLeft (dualActRight θ (D.actAt i)) X ≫ D.bendCrossing t =
      D.A ◁ D.bendCrossing t ≫ actFirstLeft P.actLeft (D.Tᘁ : C) := by
  refine (actLeft_comm_of_coLeft ?_).symm
  rw [coLeft_actFirstLeft, coLeft_actFirstLeft, bendCrossing_eq_transpose, Category.assoc,
    ← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_transpose, ← Category.assoc,
    ← transpose_whiskerLeft, ← h.comp_above, Category.assoc, Category.assoc,
    contraction_coaction (D.actAt_mul i) P.mul_actLeft]

/-- A bent crossing back is left linear. -/
theorem bendCrossingBar_actFirstLeft (h' : D.IsCrossingBar P i t') :
    D.A ◁ D.bendCrossingBar t' ≫ actFirstLeft (dualActRight θ (D.actAt i)) X =
      actFirstLeft P.actLeft (D.Tᘁ : C) ≫ D.bendCrossingBar t' := by
  refine D.bendCrossingBar_left D.isRibbon ?_
  rw [← h'.above_comp]
  exact (contraction_isBalanced (D.actAt_mul i) P.mul_actLeft).comp _

/-- An element on the left above a crossing is one on the sheet of the line. -/
theorem crossing_actLeftBy (h : D.IsCrossing P i t) {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    t ≫ D.T ◁ actLeftBy P.actLeft f = t ≫ actRightBy (D.actAt i) f ▷ X := by
  rw [← h.comp_above, Category.assoc, Category.assoc,
    contraction_actRightBy (D.actAt_mul i) P.mul_actLeft hf]

/-- An element on the sheet of the line below a crossing is one on the right above it. -/
theorem crossing_actRightBy (h : D.IsCrossing P i t) (f : D.A ⟶ D.A) :
    X ◁ actRightBy (D.actAt i) f ≫ t = t ≫ D.T ◁ actRightBy P.actRight f := by
  have e := actRightBy_naturality h.right.symm f
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at e

/-- An element on the other sheet passes a crossing. -/
theorem crossing_actRightBy_rev (h : D.IsCrossing P i t) (f : D.A ⟶ D.A) :
    X ◁ actRightBy (D.actAt i.rev) f ≫ t = t ≫ actRightBy (D.actAt i.rev) f ▷ X := by
  have e := actRightBy_naturality h.rightOther.symm f
  rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at e

variable (D) in
/-- Two elements on the two sheets of a line, the second on the sheet `i`. -/
def sheetPair (i : Fin 2) (a b : D.A ⟶ D.A) : D.T ⟶ D.T :=
  actRightBy (D.actAt i.rev) a ≫ actRightBy (D.actAt i) b

variable {a b : D.A ⟶ D.A}

/-- Elements on the two sheets commute. -/
theorem sheet_comm (j l : Fin 2) (hb : IsCentralEnd b) :
    actRightBy (D.actAt j) a ≫ actRightBy (D.actAt l) b =
      actRightBy (D.actAt l) b ≫ actRightBy (D.actAt j) a := by
  refine actRightBy_naturality ?_ a
  have hjl : l = j ∨ (l = 1 ∧ j = 0) ∨ (l = 0 ∧ j = 1) := by omega
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hjl
  · exact whiskerRight_actRightBy (D.actAt_mul l) hb.mul_left hb.mul_right
  · simp only [actRightBy]
    generalize η[D.A] ≫ b = e
    simp only [comp_whiskerRight, Category.assoc]
    rw [D.actSnd_actFst, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    calc
      _ = 𝟙 (D.T ⊗ D.A) ⊗≫ D.T ◁ (e ▷ D.A ≫ (β_ D.A D.A).hom) ⊗≫
          D.actAt 0 ▷ D.A ≫ D.actAt 1 := by monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
  · simp only [actRightBy]
    generalize η[D.A] ≫ b = e
    have h : D.actAt 0 ▷ D.A ≫ D.actAt 1 = (α_ D.T D.A D.A).hom ≫ D.T ◁ (β_ D.A D.A).inv ≫
        (α_ D.T D.A D.A).inv ≫ D.actAt 1 ▷ D.A ≫ D.actAt 0 := by
      rw [D.actSnd_actFst]; simp
    simp only [comp_whiskerRight, Category.assoc]
    rw [h, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    calc
      _ = 𝟙 (D.T ⊗ D.A) ⊗≫ D.T ◁ (e ▷ D.A ≫ (β_ D.A D.A).inv) ⊗≫
          D.actAt 1 ▷ D.A ≫ D.actAt 0 := by monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal

/-- The two elements beside a crossing, on the object and on the line, reach below it. -/
theorem crossing_sheetPair (h : D.IsCrossing P i t) (ha : IsCentralEnd a) (hb : IsCentralEnd b)
    (hab : a ≫ b = 𝟙 D.A) :
    t ≫ sheetPair D i a b ▷ X ≫ D.T ◁ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b) =
      X ◁ sheetPair D i a b ≫ t := by
  have e : t ≫ sheetPair D i a b ▷ X ≫ D.T ◁ actLeftBy P.actLeft a =
      t ≫ actRightBy (D.actAt i.rev) a ▷ X := by
    simp only [sheetPair, comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange, ← whisker_exchange_assoc, reassoc_of% crossing_actLeftBy h ha,
      ← comp_whiskerRight, ← comp_whiskerRight, sheet_comm i.rev i hb,
      ← Category.assoc (actRightBy (D.actAt i) a), actRightBy_comp (D.actAt_mul i) _ hb.mul_left,
      hab, actRightBy_id (D.actAt_one i), Category.id_comp]
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% e, ← whisker_exchange,
    ← reassoc_of% crossing_actRightBy h b, ← crossing_actRightBy_rev h a, sheetPair,
    sheet_comm i.rev i hb, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A crossing, the elements and the crossing back. -/
theorem crossing_sheetPair_back (h : D.IsCrossing P i t) (ha : IsCentralEnd a)
    (hb : IsCentralEnd b) (hab : a ≫ b = 𝟙 D.A)
    (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft) :
    t ≫ sheetPair D i a b ▷ X ≫ D.T ◁ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b) ≫ t' =
      contraction P.actRight D.bimodule.actLeft ≫ X ◁ sheetPair D i a b := by
  rw [reassoc_of% crossing_sheetPair h ha hb hab, ts]
  refine whiskerLeft_comp_contraction D ?_
  simp only [sheetPair, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actRightBy_actLeft (D.actLeft_actAt i),
    reassoc_of% actRightBy_actLeft (D.actLeft_actAt i.rev)]

/-- The elements below a crossing become one on the line and one on the right above it. -/
theorem sheetPair_crossing (h : D.IsCrossing P i t) :
    X ◁ sheetPair D i a b ≫ t =
      t ≫ actRightBy (D.actAt i.rev) a ▷ X ≫ D.T ◁ actRightBy P.actRight b := by
  rw [sheetPair, MonoidalCategory.whiskerLeft_comp, Category.assoc, crossing_actRightBy h,
    reassoc_of% crossing_actRightBy_rev h]

/-- A left linear map beside `X` passes the contraction below a crossing. -/
theorem below_corner_pass {f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)}
    (hf : actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ f =
      D.A ◁ f ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C)) :
    X ◁ f ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫
        contraction P.actRight D.bimodule.actLeft ▷ (D.Tᘁ : C) =
      (α_ X D.T (D.Tᘁ : C)).inv ≫ contraction P.actRight D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
        (α_ X D.T (D.Tᘁ : C)).hom ≫ X ◁ f ≫ (α_ X D.T (D.Tᘁ : C)).inv := by
  have e := contraction_natural (f := 𝟙 X) (r := P.actRight) (r' := P.actRight) (by simp) hf.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  rw [← cancel_mono (α_ X D.T (D.Tᘁ : C)).hom]
  simpa using e

/-- A closed weighted vertex is linear on the left. -/
theorem cornerAt_left (j : Fin 2) :
    actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ cornerAt D j =
      D.A ◁ cornerAt D j ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) :=
  crossClose_left _ θ (vertexAt_left D j)

/-- The middle of two bent slides: a crossing, elements and the crossing back between corners. -/
theorem corner_middle (h : D.IsCrossing P i t) (h' : D.IsCrossingBar P i t')
    (ha : IsCentralEnd a) (hb : IsCentralEnd b) (hab : a ≫ b = 𝟙 D.A)
    (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft)
    (F G : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C))
    (hF : actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ F =
      D.A ◁ F ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C)) :
    ((α_ D.T X (D.Tᘁ : C)).inv ≫ t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
        X ◁ F ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫
          (α_ D.T X (D.Tᘁ : C)).hom) ≫
      (sheetPair D i a b ▷ (X ⊗ (D.Tᘁ : C)) ≫
        D.T ◁ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b) ▷ (D.Tᘁ : C)) ≫
      ((α_ D.T X (D.Tᘁ : C)).inv ≫ t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
        X ◁ G ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫
          (α_ D.T X (D.Tᘁ : C)).hom) =
      (α_ D.T X (D.Tᘁ : C)).inv ≫ t' ▷ (D.Tᘁ : C) ≫ (α_ X D.T (D.Tᘁ : C)).hom ≫
        X ◁ (F ≫ sheetPair D i a b ▷ (D.Tᘁ : C) ≫ G) ≫ (α_ X D.T (D.Tᘁ : C)).inv ≫
          t ▷ (D.Tᘁ : C) ≫ (α_ D.T X (D.Tᘁ : C)).hom := by
  have e : (α_ D.T X (D.Tᘁ : C)).hom ≫
      (sheetPair D i a b ▷ (X ⊗ (D.Tᘁ : C)) ≫
        D.T ◁ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b) ▷ (D.Tᘁ : C)) ≫
        (α_ D.T X (D.Tᘁ : C)).inv =
      (sheetPair D i a b ▷ X ≫
        D.T ◁ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b)) ▷ (D.Tᘁ : C) := by monoidal
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    Category.assoc, crossing_sheetPair_back h ha hb hab ts, comp_whiskerRight_assoc,
    reassoc_of% below_corner_pass hF, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    h'.comp_below]
  simp

/-- The elements on the left of an object beside a line with corner weights. -/
theorem sheetPair_above {M N : C} {l : D.A ⊗ M ⟶ M}
    (mul_l : μ[D.A] ▷ M ≫ l = (α_ D.A D.A M).hom ≫ D.A ◁ l ≫ l) (hb : IsCentralEnd b)
    (g : M ⟶ N) :
    contraction (D.actAt i) l ≫ sheetPair D i a b ▷ M ≫ D.T ◁ g =
      contraction (D.actAt i) l ≫ actRightBy (D.actAt i.rev) a ▷ M ≫
        D.T ◁ (actLeftBy l b ≫ g) := by
  simp only [sheetPair, sheet_comm i.rev i hb, comp_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% contraction_actRightBy (D.actAt_mul i) mul_l hb, whisker_exchange_assoc]

/-- The squares of `ψ` and `ψ⁻¹` on the sheets are the weights of a corner. -/
theorem cornerWeight_eq (j : Fin 2) :
    cornerWeight D j.rev = sheetPair D j (D.psi.hom ≫ D.psi.hom) (D.psi.inv ≫ D.psi.inv) := by
  simp only [cornerWeight, Fin.rev_rev, weightAt_eq, weightAtInv_eq, sheetPair]

/-- The same weights with the sheets exchanged. -/
theorem cornerWeight_eq' (j : Fin 2) :
    cornerWeight D j = sheetPair D j (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) := by
  simp only [cornerWeight, weightAt_eq, weightAtInv_eq, sheetPair]
  exact sheet_comm _ _ (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv)

/-- The weights of the two corners are inverse. -/
theorem cornerWeight_rev_comp (j : Fin 2) : cornerWeight D j.rev ≫ cornerWeight D j = 𝟙 D.T := by
  simp [cornerWeight, weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight]

/-- The weights of a corner commute with a contraction of a sheet. -/
theorem cornerWeight_contraction (j l' : Fin 2) {M : C} (l : D.A ⊗ M ⟶ M) :
    cornerWeight D l' ▷ M ≫ contraction (D.actAt j) l =
      contraction (D.actAt j) l ≫ cornerWeight D l' ▷ M := by
  refine whiskerRight_comp_contraction D ?_
  have q : ∀ m, (D.sheetWeight m).inv ▷ D.A ≫ D.actAt j =
      D.actAt j ≫ (D.sheetWeight m).inv := fun m =>
    (IsLineMap.inv D (D.isLineMap_sheetWeight m)).sheet j
  simp only [cornerWeight, weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight, comp_whiskerRight,
    Category.assoc]
  rw [q, reassoc_of% q, reassoc_of% D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight]

/-- The region inside a closed vertex comes from the sheet beside it. -/
theorem cornerAt_pass (P : BimoduleStructure D.A D.A X) (j : Fin 2) :
    cornerAt D j ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
        D.T ◁ contraction (dualActLeft D.bimodule.actLeft) P.actLeft =
      (α_ D.T (D.Tᘁ : C) X).hom ≫ D.T ◁ (crossLeftwards (decide (j = 0)) (D.Tᘁ : C) X).inv ≫
        (α_ D.T X (D.Tᘁ : C)).inv ≫ contraction (D.actAt j) P.actLeft ▷ (D.Tᘁ : C) ≫
        (α_ D.T X (D.Tᘁ : C)).hom ≫ D.T ◁ (crossLeftwards (decide (j = 0)) (D.Tᘁ : C) X).hom ≫
        (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D j ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom := by
  have e := contraction_natural (g := 𝟙 X) (l := P.actLeft) (l' := P.actLeft)
    (crossClose_right (decide (j = 0)) θ (vertexAt_isBalanced D j)) (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, DefectTQFT.contraction_actFirstRight,
    Category.assoc, crossLeftwards_not, crossLeftwards_not_inv] at e
  rw [← cancel_mono (α_ D.T (D.Tᘁ : C) X).inv]
  simpa [cornerAt] using e

/-- The region beside the other sheet passes a crossing. -/
theorem crossing_contraction_rev (h : D.IsCrossing P i t) {N : C} (l : D.A ⊗ N ⟶ N) :
    X ◁ contraction (D.actAt i.rev) l ≫ (α_ X D.T N).inv ≫ t ▷ N =
      (α_ X D.T N).inv ≫ t ▷ N ≫ (α_ D.T X N).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) N X).hom ≫ (α_ D.T N X).inv ≫
        contraction (D.actAt i.rev) l ▷ X ≫ (α_ D.T N X).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) N X).inv ≫ (α_ D.T X N).inv := by
  have e := contraction_natural (g := 𝟙 N) (l := l) (l' := l) h.rightOther.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, DefectTQFT.contraction_actFirstRight,
    Category.assoc] at e
  rw [← cancel_epi (α_ X D.T N).hom, Iso.hom_inv_id_assoc, e]

/-- A linear map on the second factor commutes with the contraction of a sheet. -/
theorem whiskerLeft_contraction_comm (j : Fin 2) {M : C} {l : D.A ⊗ M ⟶ M} {f : M ⟶ M}
    (hf : D.A ◁ f ≫ l = l ≫ f) :
    D.T ◁ f ≫ contraction (D.actAt j) l = contraction (D.actAt j) l ≫ D.T ◁ f := by
  simpa using contraction_natural (f := 𝟙 D.T) (r := D.actAt j) (r' := D.actAt j) (by simp) hf

/-- Linear maps are equal when they are so between two closed vertices with weights. -/
theorem eq_of_corners (Q : BimoduleStructure D.A D.A ((D.Tᘁ : C) ⊗ X))
    (hQ : Q.actLeft = actFirstLeft (dualActRight θ (D.actAt i)) X)
    {f g : (D.Tᘁ : C) ⊗ X ⟶ (D.Tᘁ : C) ⊗ X}
    (hf : D.A ◁ f ≫ Q.actLeft = Q.actLeft ≫ f) (hg : D.A ◁ g ≫ Q.actLeft = Q.actLeft ≫ g)
    (e : (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
          cornerWeight D i ▷ ((D.Tᘁ : C) ⊗ X) ≫ D.T ◁ f ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫
          cornerAt D i.rev ▷ X =
        (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
          cornerWeight D i ▷ ((D.Tᘁ : C) ⊗ X) ≫ D.T ◁ g ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫
          cornerAt D i.rev ▷ X) : f = g := by
  refine eq_of_sheet_contraction D i (l := Q.actLeft) Q.one_actLeft Q.mul_actLeft ?_
  let E := contraction (D.actAt i) Q.actLeft
  let W' := cornerWeight D i.rev ▷ ((D.Tᘁ : C) ⊗ X)
  let W := cornerWeight D i ▷ ((D.Tᘁ : C) ⊗ X)
  have hE : E ≫ E = E := contraction_comp D.comul_mul (D.actAt_one i) (D.actAt_mul i)
    (contraction_isBalanced (D.actAt_mul i) Q.mul_actLeft)
  have hW : W' ≫ E = E ≫ W' := cornerWeight_contraction i i.rev _
  have hWW : W' ≫ W = 𝟙 _ := by
    simp only [W, W', ← comp_whiskerRight, cornerWeight_rev_comp, id_whiskerRight]
  have cc : (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i.rev ▷ X ≫
      cornerWeight D i.rev ▷ (D.Tᘁ : C) ▷ X ≫ cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom =
      W' ≫ E := by
    have e' := cornerAt_comp D i.rev
    simp only [Fin.rev_rev] at e'
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, e']
    simp only [E, W', hQ, contraction_actFirstLeft]
    monoidal
  have key : ∀ φ : (D.Tᘁ : C) ⊗ X ⟶ (D.Tᘁ : C) ⊗ X, D.A ◁ φ ≫ Q.actLeft = Q.actLeft ≫ φ →
      ((α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i.rev ▷ X ≫
          cornerWeight D i.rev ▷ (D.Tᘁ : C) ▷ X) ≫
        (cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
          W ≫ D.T ◁ φ ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i.rev ▷ X) ≫
        (cornerWeight D i.rev ▷ (D.Tᘁ : C) ▷ X ≫ cornerAt D i ▷ X ≫
          (α_ D.T (D.Tᘁ : C) X).hom) = E ≫ W' ≫ D.T ◁ φ := fun φ hφ => by
    simp only [Category.assoc]
    rw [reassoc_of% cc, cc, hW, reassoc_of% hW, reassoc_of% hWW,
      reassoc_of% whiskerLeft_contraction_comm i hφ, reassoc_of% hE, whisker_exchange]
  rw [← key f hf, ← key g hg]
  rw [cancel_epi] at e
  simp only [W, e]

variable (h : D.IsCrossing P i t) (h' : D.IsCrossingBar P i t')
  (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft)
  (st : t' ≫ t = contraction (D.actAt i) P.actLeft)
  (hS : dblCross t t ≫ vertexAt D i ▷ X =
    X ◁ vertexAt D i ≫ dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom)
  (hS' : dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
    X ◁ vertexAt D i.rev ≫ dblCross t t)

include h h' ts st hS hS' in
/-- With the line reversed, the crossing back and then the crossing. -/
theorem bendBar_bend :
    D.bendCrossingBar t' ≫ (D.Tᘁ : C) ◁ (actLeftBy P.actLeft (D.psi.hom ≫ D.psi.hom) ≫
        actRightBy P.actRight (D.psi.inv ≫ D.psi.inv)) ≫ D.bendCrossing t =
      (actLeftBy P.actLeft (D.psi.hom ≫ D.psi.hom) ≫
        actRightBy P.actRight (D.psi.inv ≫ D.psi.inv)) ▷ (D.Tᘁ : C) ≫
        contraction P.actRight (dualActRight θ (D.actAt i)) := by
  have ha : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hb : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hba : (D.psi.inv ≫ D.psi.inv) ≫ D.psi.hom ≫ D.psi.hom = 𝟙 D.A := by simp
  have hab : (D.psi.hom ≫ D.psi.hom) ≫ D.psi.inv ≫ D.psi.inv = 𝟙 D.A := by simp
  let Q := pairBimodule P (dualBimodule D (D.sheetBimodule i))
  let y := actLeftBy P.actLeft (D.psi.hom ≫ D.psi.hom) ≫
    actRightBy P.actRight (D.psi.inv ≫ D.psi.inv)
  let W := sheetPair D i (D.psi.hom ≫ D.psi.hom) (D.psi.inv ≫ D.psi.inv)
  refine eq_of_sheet_contraction D i (l := actFirstLeft P.actLeft (D.Tᘁ : C)) Q.one_actLeft
    Q.mul_actLeft ?_
  have ab : contraction (D.actAt i) (actFirstLeft P.actLeft (D.Tᘁ : C)) ≫
      D.T ◁ D.bendCrossingBar t' = D.T ◁ D.bendCrossingBar t' ≫
        contraction (D.actAt i) (actFirstLeft (dualActRight θ (D.actAt i)) X) := by
    simpa using (contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
      (bendCrossingBar_actFirstLeft h')).symm
  have cc : cornerAt D i.rev ≫ W ▷ (D.Tᘁ : C) ≫ cornerAt D i =
      W ▷ (D.Tᘁ : C) ≫ contraction (D.actAt i) (dualActRight θ (D.actAt i)) := by
    have e := cornerAt_comp D i.rev
    rwa [cornerWeight_eq, Fin.rev_rev] at e
  have hW : W ▷ (D.Tᘁ : C) ≫ contraction (D.actAt i) (dualActRight θ (D.actAt i)) =
      contraction (D.actAt i) (dualActRight θ (D.actAt i)) ≫ W ▷ (D.Tᘁ : C) := by
    refine whiskerRight_comp_contraction D ?_
    simp only [W, ← cornerWeight_eq, cornerWeight, weightAt_eq_sheetWeight,
      weightAtInv_eq_sheetWeight, comp_whiskerRight, Category.assoc]
    have q : ∀ j, (D.sheetWeight j).inv ▷ D.A ≫ D.actAt i =
        D.actAt i ≫ (D.sheetWeight j).inv := fun j =>
      (IsLineMap.inv D (D.isLineMap_sheetWeight j)).sheet i
    rw [q, reassoc_of% q, reassoc_of% D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight]
  rw [cornerWeight_eq]
  calc
    _ = D.T ◁ D.bendCrossingBar t' ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫
        (cornerAt D i.rev ≫ W ▷ (D.Tᘁ : C) ≫ cornerAt D i) ▷ X ≫
          (α_ D.T (D.Tᘁ : C) X).hom ≫
            D.T ◁ ((D.Tᘁ : C) ◁ y ≫ D.bendCrossing t) := by
      rw [cc, hW]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc (f := W), reassoc_of% ab, contraction_actFirstLeft]
      simp [W, y]
    _ = (D.T ◁ D.bendCrossingBar t' ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i.rev ▷ X ≫
          (α_ D.T (D.Tᘁ : C) X).hom ≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv) ≫
        (W ▷ (X ⊗ (D.Tᘁ : C)) ≫ D.T ◁ y ▷ (D.Tᘁ : C)) ≫
        (D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫
          (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
            D.T ◁ D.bendCrossing t) := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc D.T (y ▷ (D.Tᘁ : C)),
        crossLeftwards_natural_snd, MonoidalCategory.whiskerLeft_comp_assoc,
        whisker_exchange_assoc (f := W), ← MonoidalCategory.whiskerLeft_comp_assoc _
          (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv]
      simp only [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      calc
        _ = 𝟙 _ ⊗≫ D.T ◁ D.bendCrossingBar t' ⊗≫ cornerAt D i.rev ▷ X ⊗≫
            W ▷ (D.Tᘁ : C) ▷ X ⊗≫
            (cornerAt D i ▷ X ≫ (D.T ⊗ (D.Tᘁ : C)) ◁ y) ⊗≫
            D.T ◁ D.bendCrossing t ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [slideBar_bend D h h' ts st hS', slide_bend D h st hS,
        corner_middle h h' ha hb hab ts _ _ (cornerAt_left i.rev), cc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have c1 : X ◁ contraction (D.actAt i) (dualActRight θ (D.actAt i)) ≫
          (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) =
          (α_ X D.T (D.Tᘁ : C)).inv ≫ t ▷ (D.Tᘁ : C) ≫ (α_ D.T X (D.Tᘁ : C)).hom ≫
            D.T ◁ contraction P.actRight (dualActRight θ (D.actAt i)) ≫
              (α_ D.T X (D.Tᘁ : C)).inv := by
        have e := contraction_natural (g := 𝟙 (D.Tᘁ : C)) (l := dualActRight θ (D.actAt i))
          (l' := dualActRight θ (D.actAt i)) h.right.symm (by simp)
        simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
        rw [← cancel_epi (α_ X D.T (D.Tᘁ : C)).hom, Iso.hom_inv_id_assoc, e]
      rw [reassoc_of% c1, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc _ t, sheetPair_crossing h,
        MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, st,
        ← MonoidalCategory.whiskerLeft_comp D.T (_ ▷ (D.Tᘁ : C)),
        sheetPair_above (l := actFirstLeft P.actLeft (D.Tᘁ : C)) Q.mul_actLeft hb,
        actLeftBy_actFirstLeft,
        ← MonoidalCategory.comp_whiskerRight_assoc (actLeftBy P.actLeft _),
        reassoc_of% actLeftBy_comp P.mul_actLeft _ ha.mul_right, hba, actLeftBy_id P.one_actLeft,
        Category.id_comp, contraction_actFirstLeft]
      simp

include h h' ts st hS hS' in
/-- With the line reversed, the crossing and then the crossing back. -/
theorem bend_bendBar :
    D.bendCrossing t ≫ (actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ≫
        actRightBy P.actRight (D.psi.hom ≫ D.psi.hom)) ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t' =
      contraction (dualActLeft D.bimodule.actLeft) P.actLeft ≫
        (D.Tᘁ : C) ◁ (actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ≫
          actRightBy P.actRight (D.psi.hom ≫ D.psi.hom)) := by
  have ha : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hb : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hba : (D.psi.hom ≫ D.psi.hom) ≫ D.psi.inv ≫ D.psi.inv = 𝟙 D.A := by simp
  have hab : (D.psi.inv ≫ D.psi.inv) ≫ D.psi.hom ≫ D.psi.hom = 𝟙 D.A := by simp
  let Q := pairBimodule (dualBimodule D (D.sheetBimodule i)) P
  let z := actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ≫
    actRightBy P.actRight (D.psi.hom ≫ D.psi.hom)
  have hz : D.A ◁ z ≫ P.actLeft = P.actLeft ≫ z := by
    simp only [z, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actRightBy_actLeft P.actLeft_actRight,
      reassoc_of% whiskerLeft_actLeftBy P.mul_actLeft ha.mul_left ha.mul_right]
  refine eq_of_corners Q rfl ?_ ?_ ?_
  · have hzr : D.A ◁ (z ▷ (D.Tᘁ : C)) ≫ actFirstLeft P.actLeft (D.Tᘁ : C) =
        actFirstLeft P.actLeft (D.Tᘁ : C) ≫ z ▷ (D.Tᘁ : C) := by
      simp only [actFirstLeft, associator_inv_naturality_middle_assoc, Category.assoc,
        ← comp_whiskerRight, hz]
    change D.A ◁ (_ ≫ z ▷ _ ≫ _) ≫ actFirstLeft (dualActRight θ (D.actAt i)) X =
      actFirstLeft (dualActRight θ (D.actAt i)) X ≫ _ ≫ z ▷ _ ≫ _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [bendCrossingBar_actFirstLeft h', reassoc_of% hzr, ← reassoc_of% bendCrossing_left h]
  · have hzl : D.A ◁ ((D.Tᘁ : C) ◁ z) ≫ actFirstLeft (dualActRight θ (D.actAt i)) X =
        actFirstLeft (dualActRight θ (D.actAt i)) X ≫ (D.Tᘁ : C) ◁ z := by
      simp only [actFirstLeft, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
    change D.A ◁ (contraction (dualBimodule D (D.sheetBimodule i)).actRight P.actLeft ≫ _ ◁ z) ≫
      actFirstLeft (dualBimodule D (D.sheetBimodule i)).actLeft X = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    erw [hzl, ← Category.assoc, contraction_actFirstLeft_comm, Category.assoc]
    rfl
  rw [← cancel_epi (D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom),
    ← cancel_mono ((α_ D.T (D.Tᘁ : C) X).hom ≫
      D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv)]
  simp only [cornerWeight_eq']
  calc
    _ = (D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫
          (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i ▷ X ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
            D.T ◁ D.bendCrossing t) ≫
        (sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷ (X ⊗ (D.Tᘁ : C)) ≫
          D.T ◁ z ▷ (D.Tᘁ : C)) ≫
        (D.T ◁ D.bendCrossingBar t' ≫ (α_ D.T (D.Tᘁ : C) X).inv ≫ cornerAt D i.rev ▷ X ≫
          (α_ D.T (D.Tᘁ : C) X).hom ≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv) := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, z]
      rw [whisker_exchange_assoc (f := sheetPair D i _ _)]
    _ = (α_ D.T X (D.Tᘁ : C)).inv ≫ contraction (D.actAt i) P.actLeft ▷ (D.Tᘁ : C) ≫
        (sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷ X ≫
          D.T ◁ z) ▷ (D.Tᘁ : C) ≫ (α_ D.T X (D.Tᘁ : C)).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫
        (α_ D.T (D.Tᘁ : C) X).inv ≫
        contraction (D.actAt i.rev) (dualActRight θ (D.actAt i.rev)) ▷ X ≫
        (α_ D.T (D.Tᘁ : C) X).hom ≫
          D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv := by
      have cc := cornerAt_comp D i
      rw [cornerWeight_eq'] at cc
      rw [slide_bend D h st hS, slideBar_bend D h h' ts st hS',
        corner_middle h h' ha hb hab ts _ _ (cornerAt_left i), cc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% crossing_contraction_rev h, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc _ t, sheetPair_crossing h,
        MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, st,
        ← comp_whiskerRight_assoc _ (sheetPair D i _ _ ▷ X ≫ _),
        sheetPair_above P.mul_actLeft hb,
        reassoc_of% actLeftBy_comp P.mul_actLeft _ ha.mul_right, hba, actLeftBy_id P.one_actLeft,
        Category.id_comp]
      simp
    _ = _ := by
      symm
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, reassoc_of% cornerAt_pass P i, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      have cc := cornerAt_comp D i
      rw [cornerWeight_eq'] at cc
      calc
        _ = (α_ D.T X (D.Tᘁ : C)).inv ≫ contraction (D.actAt i) P.actLeft ▷ (D.Tᘁ : C) ≫
            (α_ D.T X (D.Tᘁ : C)).hom ≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫
            ((α_ D.T (D.Tᘁ : C) X).inv ≫ (cornerAt D i ≫
              sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷ (D.Tᘁ : C) ≫
              cornerAt D i.rev) ▷ X) ≫ (α_ D.T (D.Tᘁ : C) X).hom ≫
            D.T ◁ ((D.Tᘁ : C) ◁ z ≫
              (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, z]
          calc
            _ = 𝟙 _ ⊗≫ contraction (D.actAt i) P.actLeft ▷ (D.Tᘁ : C) ⊗≫
                D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ⊗≫
                (cornerAt D i ≫
                  sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷
                    (D.Tᘁ : C)) ▷ X ⊗≫
                ((D.T ⊗ (D.Tᘁ : C)) ◁ (actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ≫
                  actRightBy P.actRight (D.psi.hom ≫ D.psi.hom)) ≫ cornerAt D i.rev ▷ X) ⊗≫
                D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [whisker_exchange]; monoidal
        _ = _ := by
          rw [cc, crossLeftwards_inv_natural_snd]
          calc
            _ = 𝟙 _ ⊗≫ contraction (D.actAt i) P.actLeft ▷ (D.Tᘁ : C) ⊗≫
                (D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫
                  sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷
                    ((D.Tᘁ : C) ⊗ X)) ⊗≫
                contraction (D.actAt i.rev) (dualActRight θ (D.actAt i.rev)) ▷ X ⊗≫
                D.T ◁ ((crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv ≫ z ▷ (D.Tᘁ : C)) := by
              monoidal
            _ = 𝟙 _ ⊗≫ contraction (D.actAt i) P.actLeft ▷ (D.Tᘁ : C) ⊗≫
                sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷ X ▷
                  (D.Tᘁ : C) ⊗≫
                D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ⊗≫
                (contraction (D.actAt i.rev) (dualActRight θ (D.actAt i.rev)) ▷ X ≫
                  (D.T ⊗ (D.Tᘁ : C)) ◁ z) ⊗≫
                D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv := by
              rw [whisker_exchange, ← crossLeftwards_inv_natural_snd]; monoidal
            _ = 𝟙 _ ⊗≫ contraction (D.actAt i) P.actLeft ▷ (D.Tᘁ : C) ⊗≫
                sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom) ▷ X ▷
                  (D.Tᘁ : C) ⊗≫
                D.T ◁ ((crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).hom ≫ (D.Tᘁ : C) ◁ z) ⊗≫
                contraction (D.actAt i.rev) (dualActRight θ (D.actAt i.rev)) ▷ X ⊗≫
                D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X).inv := by
              rw [← whisker_exchange]; monoidal
            _ = _ := by rw [← crossLeftwards_natural_snd]; monoidal

end FieldTheoryResults.Orbifold

end
