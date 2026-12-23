/-
The unit object of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction

/-!
# The unit object of `C_A`

The algebra `A` with the multiplication on both sides and the crossings that pass the actions on
`T` through the copairing is an object of `C_A`.

## Main definitions

* `DefectTQFT.SpecialOrbifoldDatum.unitObject`: the object.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.unitTau_eq`, `unitTauBar_eq`: its crossings through the
  coactions.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Elements

variable {A M : C} [MonObj A] {f : A ⟶ A}

/-- A central element acts on the algebra from the right as itself. -/
theorem actRightBy_mul (hf : IsCentralEnd f) : actRightBy μ[A] f = f := by
  rw [actRightBy, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hf.mul_left,
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- A central element acts on the algebra from the left as itself. -/
theorem actLeftBy_mul (hf : IsCentralEnd f) : actLeftBy μ[A] f = f := by
  rw [actLeftBy, comp_whiskerRight, Category.assoc, ← hf.mul_right, MonObj.one_mul_assoc,
    Iso.inv_hom_id_assoc]

/-- A central element acting from the right after the action. -/
theorem actRight_comp_actRightBy {r : M ⊗ A ⟶ M}
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (hf : IsCentralEnd f) :
    r ≫ actRightBy r f = M ◁ f ≫ r := by
  calc
    _ = 𝟙 (M ⊗ A) ⊗≫ (r ▷ 𝟙_ C ≫ M ◁ (η[A] ≫ f)) ≫ r := by
      unfold actRightBy; monoidal
    _ = 𝟙 (M ⊗ A) ⊗≫ M ◁ (A ◁ η[A] ≫ A ◁ f) ⊗≫ ((α_ M A A).inv ≫ r ▷ A ≫ r) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 (M ⊗ A) ⊗≫ (M ◁ (A ◁ η[A] ≫ A ◁ f ≫ μ[A]) ≫ r) := by
      rw [← mul_r]; monoidal
    _ = _ := by rw [← hf.mul_left, MonObj.mul_one_assoc]; monoidal

end Elements

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ) (i : Fin 2)

/-- The two inverse weights beside the crossing of the unit. -/
def unitWeight : D.T ⟶ D.T :=
  (actLeftBy D.bimodule.actLeft D.psi.inv) ≫ (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv)

/-- The inverse weights commute. -/
theorem actLeftBy_actRightBy_inv : (actLeftBy D.bimodule.actLeft D.psi.inv) ≫
    (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) =
    (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) ≫
    (actLeftBy D.bimodule.actLeft D.psi.inv) :=
  (actRightBy_naturality (actLeftBy_actRight (D.actLeft_actAt i) _) _).symm

/-- The crossing of the unit through the coaction. -/
theorem unitTau_eq : D.unitTau i = D.bimodule.actLeft ≫ D.unitWeight i ≫ coRight (D.actAt i) := by
  simp [unitTau, unitWeight, coRight]

/-- The crossing back of the unit through the coaction. -/
theorem unitTauBar_eq : D.unitTauBar i = D.actAt i ≫ D.unitWeight i ≫
    coLeft D.bimodule.actLeft := by
  rw [unitWeight, actLeftBy_actRightBy_inv]
  simp [unitTauBar, coLeft]

/-- The inverse weights are linear from the left. -/
theorem actLeft_unitWeight : D.A ◁ D.unitWeight i ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫
    D.unitWeight i := by
  rw [unitWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    actRightBy_actLeft (D.actLeft_actAt i), ← Category.assoc,
    whiskerLeft_actLeftBy D.bimodule.mul_actLeft D.isCentralEnd_psi_inv.mul_left
      D.isCentralEnd_psi_inv.mul_right, Category.assoc]

/-- The inverse weight of a sheet is linear for both sheets. -/
theorem actAt_sheetWeight_inv (j : Fin 2) :
    (D.sheetWeight i).inv ▷ D.A ≫ D.actAt j = D.actAt j ≫ (D.sheetWeight i).inv := by
  rw [← cancel_epi ((D.sheetWeight i).hom ▷ D.A), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    reassoc_of% (D.actAt_sheetWeight i j), Iso.hom_inv_id]
  simp

/-- The inverse weights are linear for both sheets. -/
theorem actAt_unitWeight (j : Fin 2) :
    D.unitWeight i ▷ D.A ≫ D.actAt j = D.actAt j ≫ D.unitWeight i := by
  have h : (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) ▷ D.A ≫
      D.actAt j = D.actAt j ≫
      (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) := D.actAt_sheetWeight_inv i j
  rw [unitWeight, comp_whiskerRight, Category.assoc, h,
    reassoc_of% (actLeftBy_actRight (D.actLeft_actAt j) D.psi.inv)]

/-- A sheet passes the other across a crossing. -/
theorem actAt_actAt_other :
    D.actAt i.rev ▷ D.A ≫ D.actAt i =
      actFirstRight (!decide (i = 0)) (D.actAt i) D.A ≫ D.actAt i.rev := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change D.actAt 1 ▷ D.A ≫ D.actAt 0 = _
    rw [D.actSnd_actFst]
    simp [actFirstRight, crossLeftwards]
  · change D.actAt 0 ▷ D.A ≫ D.actAt 1 = _
    have h : (Fin.rev 1 : Fin 2) = 0 := rfl
    simp [actFirstRight, crossLeftwards, h, D.actSnd_actFst]

/-- The contraction with the multiplication absorbs the coaction. -/
@[reassoc]
theorem coRight_contraction_mul :
    coRight (D.actAt i) ≫ contraction (D.actAt i) μ[D.A] = coRight (D.actAt i) := by
  rw [← act_coRight (D.actAt_mul i),
    coRight_act_assoc D.comul_mul (D.actAt_one i) (D.actAt_mul i)]

/-- The contraction with the multiplication absorbs the coaction from the left. -/
@[reassoc]
theorem coLeft_contraction_mul : coLeft D.bimodule.actLeft ≫
    contraction μ[D.A] D.bimodule.actLeft = coLeft D.bimodule.actLeft := by
  rw [← act_coLeft D.bimodule.mul_actLeft,
    coLeft_act_assoc D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft]

/-- An element on the sheet above the coaction is one on the algebra. -/
theorem coRight_actRightBy {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    coRight (D.actAt i) ≫ actRightBy (D.actAt i) f ▷ D.A = coRight (D.actAt i) ≫ D.T ◁ f := by
  rw [← coRight_contraction_mul D i, Category.assoc, Category.assoc,
    contraction_actRightBy (D.actAt_mul i) (MonObj.mul_assoc D.A) hf, actLeftBy_mul hf]

/-- An element left of `T` above the coaction is one on the algebra. -/
theorem coLeft_actLeftBy {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    coLeft D.bimodule.actLeft ≫
        D.A ◁ actLeftBy D.bimodule.actLeft f = coLeft D.bimodule.actLeft ≫ f ▷ D.T := by
  rw [← coLeft_contraction_mul D, Category.assoc, Category.assoc,
    ← contraction_actRightBy (by simp : D.A ◁ μ[D.A] ≫ μ[D.A] = _) D.bimodule.mul_actLeft hf,
    actRightBy_mul hf]

/-- The crossing of the unit with the weights on the algebra. -/
theorem unitTau_eq_psi :
    D.unitTau i = D.psi.inv ▷ D.T ≫ (D.bimodule.actLeft ≫ coRight (D.actAt i)) ≫
        D.T ◁ D.psi.inv := by
  have hc := D.isCentralEnd_psi_inv
  have hn : (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) ≫
      coRight (D.actAt i) = coRight (D.actAt i) ≫
      (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) ▷ D.A :=
    coRight_natural (D.actAt_sheetWeight_inv i i)
  rw [unitTau_eq, unitWeight, Category.assoc, ← Category.assoc D.bimodule.actLeft,
    actLeft_comp_actLeftBy D.bimodule.mul_actLeft hc.mul_right, hn,
    coRight_actRightBy D i hc]
  simp only [Category.assoc]

/-- The crossing back of the unit with the weights on the algebra. -/
theorem unitTauBar_eq_psi :
    D.unitTauBar i = D.T ◁ D.psi.inv ≫ (D.actAt i ≫ coLeft D.bimodule.actLeft) ≫
        D.psi.inv ▷ D.T := by
  have hc := D.isCentralEnd_psi_inv
  rw [unitTauBar_eq, unitWeight, actLeftBy_actRightBy_inv, Category.assoc,
    ← Category.assoc (D.actAt i), actRight_comp_actRightBy (D.actAt_mul i) hc,
    coLeft_natural (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft)
      (whiskerLeft_actLeftBy D.bimodule.mul_actLeft hc.mul_left hc.mul_right),
    coLeft_actLeftBy D hc]
  simp only [Category.assoc]

/-- The two weights of the crossings with that of a sheet. -/
theorem unitWeight_weightAt :
    D.unitWeight i ≫ D.weightAt i = D.leftWeight.inv ≫ (D.sheetWeight i).hom := by
  change (D.leftWeight.inv ≫ (D.sheetWeight i).inv) ≫
    (D.sheetWeight i).hom ≫ (D.sheetWeight i).hom = _
  simp

/-- The left weight undoes the left one of the inverse weights. -/
theorem unitWeight_leftWeight : D.unitWeight i ≫ D.leftWeight.hom = (D.sheetWeight i).inv := by
  rw [show D.unitWeight i = (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) ≫
      (actLeftBy D.bimodule.actLeft D.psi.inv) from D.actLeftBy_actRightBy_inv i]
  change ((D.sheetWeight i).inv ≫ D.leftWeight.inv) ≫ D.leftWeight.hom = _
  simp

/-- The weights of a crossing and back below and above a sheet. -/
theorem unitWeight_weightAt_unitWeight :
    D.unitWeight i ≫ D.weightAt i ≫ D.unitWeight i = D.weightLeftInv := by
  have h : (D.sheetWeight i).hom ≫ D.leftWeight.inv = D.leftWeight.inv ≫ (D.sheetWeight i).hom := by
    rw [← cancel_epi D.leftWeight.hom, reassoc_of% (D.leftWeight_sheetWeight i)]
    simp
  rw [← Category.assoc, unitWeight_weightAt]
  change (D.leftWeight.inv ≫ (D.sheetWeight i).hom) ≫ D.leftWeight.inv ≫ (D.sheetWeight i).inv =
    D.leftWeight.inv ≫ D.leftWeight.inv
  simp [reassoc_of% h]

/-- The weights of a crossing back and a crossing below and above the line. -/
theorem unitWeight_weightLeft_unitWeight :
    D.unitWeight i ≫ D.weightLeft ≫ D.unitWeight i = D.weightAtInv i := by
  have h : D.leftWeight.hom ≫ (D.sheetWeight i).inv = (D.sheetWeight i).inv ≫ D.leftWeight.hom := by
    rw [← cancel_epi (D.sheetWeight i).hom, ← reassoc_of% (D.leftWeight_sheetWeight i)]
    simp
  rw [show D.unitWeight i = (actRightBy (SpecialOrbifoldDatum.actAt D i) D.psi.inv) ≫
      (actLeftBy D.bimodule.actLeft D.psi.inv) from D.actLeftBy_actRightBy_inv i]
  change ((D.sheetWeight i).inv ≫ D.leftWeight.inv) ≫ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫
    (D.sheetWeight i).inv ≫ D.leftWeight.inv = (D.sheetWeight i).inv ≫ (D.sheetWeight i).inv
  simp [reassoc_of% h]

omit i in
/-- The vertex carries the coaction of its first sheet to the second line. -/
theorem alpha_coRight_first :
    coRight (D.actAt 0) ▷ D.T ≫ (α_ D.T D.A D.T).hom ≫ D.T ◁ (β_ D.T D.A).inv ≫
        (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫ (α_ D.T D.T D.A).hom =
      D.alpha ≫ D.T ◁ coRight (D.actAt 0) := by
  have h : D.alpha ≫ coRight (actSecondRight (D.actAt 0) D.T) =
      coRight (actFirstRight false (D.actAt 0) D.T) ≫ D.alpha ▷ D.A :=
    coRight_natural D.alpha_right_first.symm
  rw [coRight_actSecondRight, coRight_actFirstRight] at h
  rw [← cancel_mono (α_ D.T D.T D.A).inv]
  simpa [crossLeftwards] using h.symm

omit i in
/-- The vertex carries the coaction of the first sheet of the second line to its second sheet. -/
theorem alpha_coRight_second :
    D.T ◁ coRight (D.actAt 0) ≫ (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫
        (α_ D.T D.T D.A).hom = D.alpha ≫ D.T ◁ coRight (D.actAt 1) := by
  have h : D.alpha ≫ coRight (actSecondRight (D.actAt 1) D.T) =
      coRight (actSecondRight (D.actAt 0) D.T) ≫ D.alpha ▷ D.A :=
    coRight_natural D.alpha_right_second.symm
  rw [coRight_actSecondRight, coRight_actSecondRight] at h
  rw [← cancel_mono (α_ D.T D.T D.A).inv]
  simpa using h.symm

omit i in
/-- The vertex carries the coaction of the last sheet to the first line. -/
theorem alpha_coRight_third :
    D.T ◁ coRight (D.actAt 1) ≫ (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫
        (α_ D.T D.T D.A).hom =
      D.alpha ≫ coRight (D.actAt 1) ▷ D.T ≫ (α_ D.T D.A D.T).hom ≫ D.T ◁ (β_ D.A D.T).hom := by
  have h : D.alpha ≫ coRight (actFirstRight true (D.actAt 1) D.T) =
      coRight (actSecondRight (D.actAt 1) D.T) ≫ D.alpha ▷ D.A :=
    coRight_natural D.alpha_right_third.symm
  rw [coRight_actSecondRight, coRight_actFirstRight] at h
  rw [← cancel_mono (α_ D.T D.T D.A).inv]
  simpa [crossLeftwards] using h.symm

omit i in
/-- The inverse left weight passes the vertex. -/
theorem alpha_leftWeight_inv :
    D.leftWeight.inv ▷ D.T ≫ D.alpha = D.alpha ≫ D.leftWeight.inv ▷ D.T := by
  have h := actLeftBy_naturality D.alpha_left.symm D.psi.inv
  rwa [actLeftBy_actFirstLeft] at h

omit i in
/-- The weights below a crossing of the unit onto the first sheet pass the vertex. -/
theorem unitWeight_alpha_first :
    D.unitWeight 0 ▷ D.T ≫ D.alpha =
      D.alpha ≫ D.leftWeight.inv ▷ D.T ≫ D.T ◁ (D.sheetWeight 0).inv := by
  have h : (D.sheetWeight 0).inv ▷ D.T ≫ D.alpha = D.alpha ≫ D.T ◁ (D.sheetWeight 0).inv := by
    have h' := actRightBy_naturality D.alpha_right_first.symm D.psi.inv
    rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h'
  change (D.leftWeight.inv ≫ (D.sheetWeight 0).inv) ▷ D.T ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, h, reassoc_of% D.alpha_leftWeight_inv]

omit i in
/-- The weights below the crossings of the unit onto the middle sheet pass the vertex. -/
theorem unitWeight_alpha_second :
    (D.unitWeight 1 ≫ D.weightAt 1) ▷ D.T ≫ D.T ◁ D.unitWeight 0 ≫ D.alpha =
      D.alpha ≫ D.leftWeight.inv ▷ D.T ≫ D.T ◁ (D.sheetWeight 1).inv := by
  have h : D.T ◁ (D.sheetWeight 0).inv ≫ D.alpha = D.alpha ≫ D.T ◁ (D.sheetWeight 1).inv := by
    have h' := actRightBy_naturality D.alpha_right_second.symm D.psi.inv
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h'
  have hb := D.sheetWeight_comp 1 D.contraction_alpha
  rw [unitWeight_weightAt, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, hb,
    ← whiskerLeft_comp_assoc]
  rw [unitWeight_leftWeight, h, reassoc_of% D.alpha_leftWeight_inv]

omit i in
/-- The weights below the crossings of the unit onto the last sheet pass the vertex. -/
theorem unitWeight_alpha_third :
    (D.unitWeight 1 ≫ D.weightAt 1) ▷ D.T ≫ D.T ◁ D.unitWeight 1 ≫ D.alpha =
      D.alpha ≫ D.unitWeight 1 ▷ D.T := by
  have h : D.T ◁ (D.sheetWeight 1).inv ≫ D.alpha = D.alpha ≫ (D.sheetWeight 1).inv ▷ D.T := by
    have h' := actRightBy_naturality D.alpha_right_third.symm D.psi.inv
    rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h'
  have hb := D.sheetWeight_comp 1 D.contraction_alpha
  rw [unitWeight_weightAt, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, hb,
    ← whiskerLeft_comp_assoc]
  rw [unitWeight_leftWeight, h, reassoc_of% D.alpha_leftWeight_inv]
  simp [unitWeight, leftWeight, sheetWeight]

/-- The weights above the vertex on the right of the slides. -/
theorem alpha_unitWeight :
    D.alpha ≫ D.unitWeight 0 ▷ D.T ≫ D.T ◁ (D.weightLeft ≫ D.unitWeight i) =
      D.alpha ≫ D.leftWeight.inv ▷ D.T ≫ D.T ◁ (D.sheetWeight i).inv := by
  have h : D.alpha ≫ (D.sheetWeight 0).inv ▷ D.T = D.alpha ≫ D.T ◁ D.leftWeight.inv := by
    have hk : D.alpha ≫ contraction (D.actAt 0) D.bimodule.actLeft = D.alpha := D.alpha_contraction
    rw [← hk, Category.assoc, Category.assoc]
    exact congrArg (D.alpha ≫ ·) (contraction_actRightBy (D.actAt_mul 0) D.bimodule.mul_actLeft
      D.isCentralEnd_psi_inv)
  change D.alpha ≫ (D.leftWeight.inv ≫ (D.sheetWeight 0).inv) ▷ D.T ≫
    D.T ◁ ((D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.leftWeight.inv ≫ (D.sheetWeight i).inv) = _
  have h2 : D.leftWeight.inv ≫ (D.sheetWeight 0).inv =
      (D.sheetWeight 0).inv ≫ D.leftWeight.inv := D.actLeftBy_actRightBy_inv 0
  rw [h2, comp_whiskerRight, Category.assoc, reassoc_of% h, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  simp

/-- The left side of a slide of the unit up to the second coaction. -/
theorem unitSlide_above (j : Fin 2) :
    D.A ◁ D.alpha ≫ (α_ D.A D.T D.T).inv ≫ (D.unitTau 0 ⊗ₘ D.weightLeft) ≫
        (α_ D.T D.A D.T).hom ≫ D.T ◁ D.unitTau j =
      actFirstLeft D.bimodule.actLeft D.T ≫ D.alpha ≫ D.leftWeight.inv ▷ D.T ≫
        D.T ◁ (D.sheetWeight j).inv ≫ D.T ◁ coRight (D.actAt j) := by
  have hl : D.A ◁ D.weightLeft ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ D.weightLeft := by
    rw [weightLeft_eq]
    exact whiskerLeft_actLeftBy D.bimodule.mul_actLeft
      (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_left
      (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right
  have hk : D.alpha ≫ contraction (D.actAt 0) D.bimodule.actLeft = D.alpha := D.alpha_contraction
  have ha : actFirstLeft D.bimodule.actLeft D.T ≫ D.alpha = D.A ◁ D.alpha ≫
      actFirstLeft D.bimodule.actLeft D.T := D.alpha_left
  rw [← reassoc_of% (D.alpha_unitWeight j), reassoc_of% ha]
  simp only [unitTau_eq, MonoidalCategory.tensorHom_def, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, actFirstLeft]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc D.T (D.A ◁ D.weightLeft), hl,
    whiskerLeft_comp_assoc]
  have hK : coRight (D.actAt 0) ▷ D.T ≫ (α_ D.T D.A D.T).hom ≫ D.T ◁ D.bimodule.actLeft =
      contraction (D.actAt 0) D.bimodule.actLeft := coRight_contraction _ _
  rw [reassoc_of% hK,
    reassoc_of% (whiskerRight_comp_contraction D (r := D.actAt 0) (l := D.bimodule.actLeft)
      (D.actAt_unitWeight 0 0))]
  have ha' : D.A ◁ D.alpha ≫ (α_ D.A D.T D.T).inv ≫ D.bimodule.actLeft ▷ D.T =
      (α_ D.A D.T D.T).inv ≫ D.bimodule.actLeft ▷ D.T ≫ D.alpha := by
    simpa [actFirstLeft] using ha.symm
  rw [reassoc_of% ha', reassoc_of% hk, reassoc_of% ha']

/-- The unit slides past the vertex onto the first sheet. -/
theorem unitTau_slide_fst :
    (α_ D.A D.T D.T).inv ≫ D.unitTau 0 ▷ D.T ≫ (α_ D.T D.A D.T).hom ≫
        D.T ◁ (β_ D.T D.A).inv ≫ (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫
          (α_ D.T D.T D.A).hom =
      D.A ◁ D.alpha ≫ (α_ D.A D.T D.T).inv ≫ (D.unitTau 0 ⊗ₘ D.weightLeft) ≫
        (α_ D.T D.A D.T).hom ≫ D.T ◁ D.unitTau 0 := by
  rw [unitSlide_above, unitTau_eq]
  simp only [comp_whiskerRight, Category.assoc, actFirstLeft]
  rw [alpha_coRight_first, reassoc_of% D.unitWeight_alpha_first]

/-- The left side of the other two slides of the unit. -/
theorem unitSlide_below :
    (α_ D.A D.T D.T).inv ≫ (D.unitTau 1 ≫ D.weightAt 1 ▷ D.A) ▷ D.T ≫
        (α_ D.T D.A D.T).hom ≫ D.T ◁ D.unitTau i ≫ (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫
          (α_ D.T D.T D.A).hom =
      actFirstLeft D.bimodule.actLeft D.T ≫ (D.unitWeight 1 ≫ D.weightAt 1) ▷ D.T ≫
        contraction (D.actAt 1) D.bimodule.actLeft ≫ D.T ◁ D.unitWeight i ≫
            D.T ◁ coRight (D.actAt i) ≫
          (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫ (α_ D.T D.T D.A).hom := by
  have hw : D.weightAt 1 ▷ D.A ≫ D.actAt 1 = D.actAt 1 ≫ D.weightAt 1 := by
    change ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ▷ D.A ≫ _ = _
    rw [comp_whiskerRight, Category.assoc, D.actAt_sheetWeight,
      reassoc_of% (D.actAt_sheetWeight 1 1)]
    rfl
  simp only [unitTau_eq, Category.assoc]
  rw [← coRight_natural hw, ← coRight_contraction]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, actFirstLeft]

omit i in
/-- The contraction between two crossings of the unit is absorbed by the vertex. -/
theorem contraction_unitWeight_alpha (j : Fin 2) :
    contraction (D.actAt 1) D.bimodule.actLeft ≫ D.T ◁ D.unitWeight j ≫ D.alpha =
      D.T ◁ D.unitWeight j ≫ D.alpha := by
  have hk : contraction (D.actAt 1) D.bimodule.actLeft ≫ D.alpha = D.alpha := D.contraction_alpha
  rw [← reassoc_of% (whiskerLeft_comp_contraction D (r := D.actAt 1) (D.actLeft_unitWeight j)),
    hk]

/-- The unit slides past the vertex onto the middle sheet. -/
theorem unitTau_slide_snd :
    (α_ D.A D.T D.T).inv ≫ (D.unitTau 1 ≫ D.weightAt 1 ▷ D.A) ▷ D.T ≫
        (α_ D.T D.A D.T).hom ≫ D.T ◁ D.unitTau 0 ≫ (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫
          (α_ D.T D.T D.A).hom =
      D.A ◁ D.alpha ≫ (α_ D.A D.T D.T).inv ≫ (D.unitTau 0 ⊗ₘ D.weightLeft) ≫
        (α_ D.T D.A D.T).hom ≫ D.T ◁ D.unitTau 1 := by
  rw [unitSlide_above, unitSlide_below, alpha_coRight_second,
    reassoc_of% (D.contraction_unitWeight_alpha 0), reassoc_of% D.unitWeight_alpha_second]

/-- The unit slides past the vertex onto the last sheet. -/
theorem unitTau_slide_third :
    (α_ D.A D.T D.T).inv ≫ (D.unitTau 1 ≫ D.weightAt 1 ▷ D.A) ▷ D.T ≫
        (α_ D.T D.A D.T).hom ≫ D.T ◁ D.unitTau 1 ≫ (α_ D.T D.T D.A).inv ≫ D.alpha ▷ D.A ≫
          (α_ D.T D.T D.A).hom =
      D.A ◁ D.alpha ≫ (α_ D.A D.T D.T).inv ≫ D.unitTau 1 ▷ D.T ≫ (α_ D.T D.A D.T).hom ≫
        D.T ◁ (β_ D.A D.T).hom := by
  have ha : actFirstLeft D.bimodule.actLeft D.T ≫ D.alpha = D.A ◁ D.alpha ≫
      actFirstLeft D.bimodule.actLeft D.T := D.alpha_left
  rw [unitSlide_below, alpha_coRight_third, reassoc_of% (D.contraction_unitWeight_alpha 1),
    reassoc_of% D.unitWeight_alpha_third, reassoc_of% ha, unitTau_eq]
  simp only [comp_whiskerRight, Category.assoc, actFirstLeft]

/-- The algebra with its canonical crossings, the unit of `C_A`. -/
def unitObject : D.CrossingObject where
  X := D.A
  bimodule := BimoduleStructure.self D.A
  tau := D.unitTau
  tauBar := D.unitTauBar
  contraction_tau i := by
    change contraction μ[D.A] D.bimodule.actLeft ≫ _ = _
    rw [unitTau_eq, ← act_coLeft D.bimodule.mul_actLeft, Category.assoc,
      coLeft_act_assoc D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft]
  tau_contraction i := by
    change _ ≫ contraction (D.actAt i) μ[D.A] = _
    simp only [unitTau_eq, Category.assoc, coRight_contraction_mul]
  contraction_tauBar i := by
    change contraction (D.actAt i) μ[D.A] ≫ _ = _
    rw [unitTauBar_eq, ← act_coRight (D.actAt_mul i), Category.assoc,
      coRight_act_assoc D.comul_mul (D.actAt_one i) (D.actAt_mul i)]
  tauBar_contraction i := by
    change _ ≫ contraction μ[D.A] D.bimodule.actLeft = _
    simp only [unitTauBar_eq, Category.assoc, coLeft_contraction_mul]
  tau_left i := by
    change actFirstLeft μ[D.A] D.T ≫ _ = _
    have h := coRight_natural (r := actSecondRight (D.actAt i) D.A) (r' := D.actAt i)
      (f := D.bimodule.actLeft) (by rw [D.actLeft_actAt, actSecondRight, Category.assoc])
    rw [coRight_actSecondRight] at h
    simp only [unitTau_eq, actFirstLeft, Category.assoc, MonoidalCategory.whiskerLeft_comp] at h ⊢
    rw [← h, reassoc_of% D.bimodule.mul_actLeft, Iso.inv_hom_id_assoc,
      reassoc_of% (D.actLeft_unitWeight i)]
  tau_right i := by
    change _ = _ ≫ actSecondRight μ[D.A] D.T
    simp only [unitTau_eq, actSecondRight, Category.assoc, comp_whiskerRight]
    rw [coRight_contraction, ← act_coRight (D.actAt_mul i),
      reassoc_of% (D.actAt_unitWeight i i), reassoc_of% (D.actLeft_actAt i)]
  tau_right_other i := by
    have h := coRight_natural (r' := D.actAt i) (f := D.actAt i.rev) (D.actAt_actAt_other i)
    rw [coRight_actFirstRight] at h
    have hc : (crossLeftwards (!decide (i = 0)) D.A D.A).inv =
        (crossLeftwards (decide (i = 0)) D.A D.A).hom := by
      cases decide (i = 0) <;> rfl
    rw [hc] at h
    simp only [unitTau_eq, actSecondRight, actFirstRight, Category.assoc,
      comp_whiskerRight] at h ⊢
    rw [← h, reassoc_of% (D.actAt_unitWeight i i.rev), reassoc_of% (D.actLeft_actAt i.rev)]
  tauBar_left i := by
    change _ = _ ≫ actFirstLeft μ[D.A] D.T
    simp only [unitTauBar_eq, actFirstLeft, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [coLeft_contraction, ← act_coLeft D.bimodule.mul_actLeft,
      reassoc_of% (D.actLeft_unitWeight i), reassoc_of% (D.actLeft_actAt i),
      Iso.inv_hom_id_assoc]
  tauBar_right i := by
    change actSecondRight μ[D.A] D.T ≫ _ = _
    have h := coLeft_natural (l := actFirstLeft D.bimodule.actLeft D.A) (l' := D.bimodule.actLeft)
      (f := D.actAt i) (by simp [actFirstLeft, D.actLeft_actAt i])
    rw [coLeft_actFirstLeft] at h
    simp only [unitTauBar_eq, actSecondRight, Category.assoc, comp_whiskerRight] at h ⊢
    rw [← h, reassoc_of% (D.actAt_mul i), Iso.hom_inv_id_assoc,
      reassoc_of% (D.actAt_unitWeight i i)]
  tauBar_right_other i := by
    have h := coLeft_natural (l := actFirstLeft D.bimodule.actLeft D.A) (l' := D.bimodule.actLeft)
      (f := D.actAt i.rev) (by simp [actFirstLeft, D.actLeft_actAt i.rev])
    rw [coLeft_actFirstLeft] at h
    have ho : actFirstRight (decide (i = 0)) (D.actAt i.rev) D.A ≫ D.actAt i =
        D.actAt i ▷ D.A ≫ D.actAt i.rev := by
      simp only [actFirstRight, Category.assoc, D.actAt_actAt_other i]
      cases decide (i = 0) <;> simp [crossLeftwards]
    simp only [unitTauBar_eq, actSecondRight, Category.assoc, comp_whiskerRight] at h ⊢
    rw [← h, reassoc_of% ho, reassoc_of% (D.actAt_unitWeight i i.rev)]
  slide_fst := D.unitTau_slide_fst
  slide_snd := D.unitTau_slide_snd
  slide_third := D.unitTau_slide_third
  tau_tauBar i := by
    change _ = contraction μ[D.A] D.bimodule.actLeft ≫ _
    have hw : D.weightAt i ▷ D.A ≫ D.actAt i = D.actAt i ≫ D.weightAt i := by
      rw [weightAt_eq]
      exact whiskerRight_actRightBy (D.actAt_mul i)
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_left
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right
    have hl : D.A ◁ D.weightLeftInv ≫ D.bimodule.actLeft =
        D.bimodule.actLeft ≫ D.weightLeftInv := by
      rw [weightLeftInv_eq]
      exact whiskerLeft_actLeftBy D.bimodule.mul_actLeft
        (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_left
        (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_right
    simp only [unitTau_eq, unitTauBar_eq, Category.assoc]
    rw [← reassoc_of% (coRight_natural hw),
        coRight_act_assoc D.comul_mul (D.actAt_one i) (D.actAt_mul i),
      reassoc_of% (D.unitWeight_weightAt_unitWeight i), coLeft_natural hl,
      ← act_coLeft D.bimodule.mul_actLeft, Category.assoc]
  tauBar_tau i := by
    change _ = contraction (D.actAt i) μ[D.A] ≫ _
    have hl : D.A ◁ D.weightLeft ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ D.weightLeft := by
      rw [weightLeft_eq]
      exact whiskerLeft_actLeftBy D.bimodule.mul_actLeft
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_left
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right
    have hr : D.weightAtInv i ▷ D.A ≫ D.actAt i = D.actAt i ≫ D.weightAtInv i := by
      rw [weightAtInv_eq]
      exact whiskerRight_actRightBy (D.actAt_mul i)
        (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_left
        (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_right
    simp only [unitTau_eq, unitTauBar_eq, Category.assoc]
    rw [reassoc_of% hl, coLeft_act_assoc D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft,
      reassoc_of% (D.unitWeight_weightLeft_unitWeight i), coRight_natural hr,
      ← act_coRight (D.actAt_mul i), Category.assoc]
  bend_tau_tauBar i := by
    intro p q
    have hc := D.isCentralEnd_psi_inv
    have hp : p = D.psi.hom := actRightBy_mul D.isCentralEnd_psi
    have hq : q = D.psi.inv := actLeftBy_mul hc
    have hL := dualActLeft_mul D.bimodule.mul_actLeft
    rw [hp, hq, unitTau_eq_psi, unitTauBar_eq_psi, D.bendCrossing_whiskerRight,
      D.bendCrossing_whiskerLeft, D.bendCrossingBar_whiskerLeft, D.bendCrossingBar_whiskerRight,
      bendCrossing_act_comp, bendCrossingBar_act_comp,
      bendOutput_coRight D.isRibbon D.symmetric, bendInput_coLeft D.isRibbon D.symmetric]
    change _ = contraction (dualActLeft D.bimodule.actLeft) μ[D.A] ≫ _
    have h1 : coLeft (dualActRight θ (D.actAt i)) ▷ D.A ≫ (α_ D.A (D.Tᘁ : C) D.A).hom ≫
          D.A ◁ dualActLeft D.bimodule.actLeft =
        dualActLeft D.bimodule.actLeft ≫ coLeft (dualActRight θ (D.actAt i)) := by
      rw [coLeft_natural (l := actFirstLeft (dualActRight θ (D.actAt i)) D.A)
        (l' := dualActRight θ (D.actAt i))
        (by simp [actFirstLeft, dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt i)]),
        coLeft_actFirstLeft, Category.assoc]
    have h2 : D.A ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.A (D.Tᘁ : C) D.A).inv ≫
          dualActRight θ (D.actAt i) ▷ D.A =
        dualActRight θ (D.actAt i) ≫ coRight (dualActLeft D.bimodule.actLeft) := by
      rw [coRight_natural (r := actSecondRight (dualActLeft D.bimodule.actLeft) D.A)
        (r' := dualActLeft D.bimodule.actLeft)
        (by simp [actSecondRight, dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt i)]),
        coRight_actSecondRight, Category.assoc]
    have hn : (D.Tᘁ : C) ◁ D.psi.inv ≫ contraction (dualActLeft D.bimodule.actLeft) μ[D.A] =
        contraction (dualActLeft D.bimodule.actLeft) μ[D.A] ≫ (D.Tᘁ : C) ◁ D.psi.inv := by
      simpa using contraction_natural (r := dualActLeft D.bimodule.actLeft)
        (r' := dualActLeft D.bimodule.actLeft) (l := μ[D.A]) (l' := μ[D.A])
        (f := 𝟙 (D.Tᘁ : C)) (g := D.psi.inv) (by simp) hc.mul_left.symm
    rw [h1, h2]
    simp only [Category.assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc,
      inv_hom_whiskerRight_assoc]
    rw [coLeft_act_assoc D.comul_mul (dualActRight_one D.isRibbon (D.actAt_one i))
      (dualActRight_mul D.isRibbon (D.actAt_mul i)), reassoc_of% (act_coRight hL),
      reassoc_of% hn, ← MonoidalCategory.whiskerLeft_comp]
  bend_tauBar_tau i := by
    intro p q
    have hc := D.isCentralEnd_psi_inv
    have hp : p = D.psi.hom := actLeftBy_mul D.isCentralEnd_psi
    have hq : q = D.psi.inv := actRightBy_mul hc
    rw [hp, hq, unitTau_eq_psi, unitTauBar_eq_psi, D.bendCrossing_whiskerRight,
      D.bendCrossing_whiskerLeft, D.bendCrossingBar_whiskerLeft, D.bendCrossingBar_whiskerRight,
      bendCrossing_act_comp, bendCrossingBar_act_comp,
      bendOutput_coRight D.isRibbon D.symmetric, bendInput_coLeft D.isRibbon D.symmetric]
    change _ = contraction μ[D.A] (dualActRight θ (D.actAt i)) ≫ _
    have h1 : coLeft (dualActRight θ (D.actAt i)) ▷ D.A ≫ (α_ D.A (D.Tᘁ : C) D.A).hom ≫
          D.A ◁ dualActLeft D.bimodule.actLeft =
        dualActLeft D.bimodule.actLeft ≫ coLeft (dualActRight θ (D.actAt i)) := by
      rw [coLeft_natural (l := actFirstLeft (dualActRight θ (D.actAt i)) D.A)
        (l' := dualActRight θ (D.actAt i))
        (by simp [actFirstLeft, dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt i)]),
        coLeft_actFirstLeft, Category.assoc]
    have h2 : D.A ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.A (D.Tᘁ : C) D.A).inv ≫
          dualActRight θ (D.actAt i) ▷ D.A =
        dualActRight θ (D.actAt i) ≫ coRight (dualActLeft D.bimodule.actLeft) := by
      rw [coRight_natural (r := actSecondRight (dualActLeft D.bimodule.actLeft) D.A)
        (r' := dualActLeft D.bimodule.actLeft)
        (by simp [actSecondRight, dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt i)]),
        coRight_actSecondRight, Category.assoc]
    have hn : D.psi.inv ▷ (D.Tᘁ : C) ≫ contraction μ[D.A] (dualActRight θ (D.actAt i)) =
        contraction μ[D.A] (dualActRight θ (D.actAt i)) ≫ D.psi.inv ▷ (D.Tᘁ : C) := by
      simpa using contraction_natural (r := μ[D.A]) (r' := μ[D.A])
        (l := dualActRight θ (D.actAt i)) (l' := dualActRight θ (D.actAt i))
        (f := D.psi.inv) (g := 𝟙 (D.Tᘁ : C)) hc.mul_right.symm (by simp)
    rw [h1, h2]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerLeft_hom_inv_assoc,
      whiskerLeft_inv_hom_assoc]
    rw [coRight_act_assoc D.comul_mul (dualActLeft_one D.bimodule.one_actLeft)
      (dualActLeft_mul D.bimodule.mul_actLeft),
      reassoc_of% (act_coLeft (dualActRight_mul D.isRibbon (D.actAt_mul i))),
      reassoc_of% hn, ← comp_whiskerRight]

end SpecialOrbifoldDatum

end DefectTQFT

end
