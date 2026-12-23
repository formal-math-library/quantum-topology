/-
Two nested walls around an element of an object of `C_A` without maps to the unit.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.Rings

/-!
# An element enclosed by a wall and passing a second one

An element of an object of `C_A` that leaves a ring from its first sheet, crosses a second ring
back from the first sheet and crosses it again onto the second sheet leaves nothing behind when
the object has no morphisms to the unit: against any functional it is the trace of two rings on
opposite sheets.

## Main results

* `FieldTheoryResults.Orbifold.ribbonTrace_of_leftLinear`: the trace of a left linear endomorphism of `A`.
* `FieldTheoryResults.Orbifold.one_averageActRight_lineLoop`: after the unit only the right average of a
  loop of a line matters.
* `FieldTheoryResults.Orbifold.ribbonTrace_innerWall_outerWall`: the two walls against a functional.
* `FieldTheoryResults.Orbifold.innerWall_comp_outerWall_eq_zero`: the vanishing.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- The trace of a left linear endomorphism of `A` is its value at the unit under the counit. -/
theorem ribbonTrace_of_leftLinear {E : D.A ⟶ D.A} (hE : μ[D.A] ≫ E = D.A ◁ E ≫ μ[D.A]) :
    TensorCat.ribbonTrace θ E = η[D.A] ≫ E ≫ ε[D.A] := by
  let _ := TensorCat.twistedPairing θ D.A
  refine ((D.isRibbon.leftTrace_eq_ribbonTrace D.A (D.Aᘁ : C) E).symm).trans ?_
  change @ExactPairing.coevaluation C _ _ (D.Aᘁ : C) D.A (TensorCat.twistedPairing θ D.A) ≫
    (D.Aᘁ : C) ◁ E ≫ ε_ D.A (D.Aᘁ : C) = _
  rw [show η_ (D.Aᘁ : C) D.A = TensorCat.coevaluationTwisted θ D.A from
      (ModifiedTrace.coevaluation_comp_braiding_comp_twist D.isRibbon D.A).symm,
    coevaluationTwisted_eq_copairing D.symmetric, Category.assoc, ← whisker_exchange_assoc,
    pairingMapRight_evaluation, ← reassoc_of% hE, Category.assoc, reassoc_of% D.comul_mul]

variable (X : D.CrossingObject)

/-- A functional made left linear has it back under the counit. -/
theorem averageActLeft_counit (φ : X.X ⟶ 𝟙_ C) :
    averageActLeft (Y := D.unitObject) (φ ≫ η[D.A]) ≫ ε[D.A] = φ := by
  have h : D.A ◁ (φ ≫ η[D.A]) ≫ μ[D.A] ≫ ε[D.A] =
      ε[D.A] ▷ X.X ≫ (λ_ X.X).hom ≫ φ := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonObj.mul_one_assoc,
      ← rightUnitor_naturality, whisker_exchange_assoc]
    simp [unitors_inv_equal]
  change ((λ_ X.X).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ X.X ≫ (α_ D.A D.A X.X).hom ≫
    D.A ◁ X.bimodule.actLeft ≫ D.A ◁ (φ ≫ η[D.A]) ≫ μ[D.A]) ≫ ε[D.A] = φ
  simp only [Category.assoc]
  rw [h, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, Category.assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    ComonObj.counit_comul, comp_whiskerRight_assoc]
  simp [reassoc_of% X.bimodule.one_actLeft]

set_option backward.isDefEq.respectTransparency false in
/-- After the unit, and against any functional, only the right average of a loop of a line
matters. -/
theorem one_averageActRight_lineLoop (i : Fin 2) (f : D.unitObject.X ⟶ X.X) (φ : X.X ⟶ 𝟙_ C) :
    η[D.A] ≫ lineLoop i f ≫ φ = η[D.A] ≫ averageActRight (lineLoop i f) ≫ φ := by
  let F := lineLoop i f
  let B := averageActLeft (Y := D.unitObject) (φ ≫ η[D.A])
  have hB : B ≫ ε[D.A] = φ := averageActLeft_counit X φ
  have lin : ∀ G : D.unitObject.X ⟶ X.X,
      D.A ◁ G ≫ X.bimodule.actLeft = D.unitObject.bimodule.actLeft ≫ G →
      μ[D.A] ≫ (G ≫ B) = D.A ◁ (G ≫ B) ≫ μ[D.A] := fun G hG => by
    have h : D.A ◁ B ≫ μ[D.A] = X.bimodule.actLeft ≫ B := averageActLeft_left _
    change μ[D.A] ≫ ((G : D.A ⟶ X.X) ≫ (B : X.X ⟶ D.A)) =
      D.A ◁ ((G : D.A ⟶ X.X) ≫ (B : X.X ⟶ D.A)) ≫ μ[D.A]
    have hG' : D.A ◁ (G : D.A ⟶ X.X) ≫ X.bimodule.actLeft = μ[D.A] ≫ G := hG
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, reassoc_of% hG']
  have hF := lineLoop_left (X := D.unitObject) (Y := X) i f
  have hF' := averageActRight_left (X := D.unitObject) (Y := X) hF
  have hid : (𝟙 D.A : D.A ⟶ D.A) ▷ D.A ≫ D.unitObject.bimodule.actRight =
      D.unitObject.bimodule.actRight ≫ 𝟙 D.A :=
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have tr : ∀ g : D.unitObject.X ⟶ D.unitObject.X,
      TensorCat.ribbonTrace θ (averageActRight g) = TensorCat.ribbonTrace θ g := fun g => by
    have h := ribbonTrace_averageActRight g (B := 𝟙 _) hid
    simpa using h
  have e₁ := ribbonTrace_of_leftLinear (lin _ hF)
  have e₂ := ribbonTrace_of_leftLinear (lin _ hF')
  simp only [Category.assoc] at e₁ e₂
  rw [← hB]
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  refine (ribbonTrace_lineLoop_comp i f B).trans ?_
  rw [← tr (lineLoop i f ≫ averageActRight B), averageActRight_comp _ (averageActRight_right _),
    ← comp_averageActRight _ (averageActRight_right _)]
  exact tr _

/-- The loop around an element read through the ring from the unit. -/
theorem one_lineLoop_element (q : 𝟙_ C ⟶ X.X) :
    η[D.A] ≫ lineLoop (X := D.unitObject) (Y := X) 0
        ((ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft) =
      loop θ ((λ_ D.T).hom ≫ D.bubbleWeight ≫ (ρ_ D.T).inv ≫ D.T ◁ q ≫ X.sigmaBar 0) := by
  have hu : D.unitObject.sigma 0 = D.bimodule.actLeft ≫ coRight (D.actAt 0) := by
    change D.A ◁ D.leftWeight.hom ≫ D.unitTau 0 ≫ (D.sheetWeight 0).hom ▷ D.A = _
    rw [unitTau_eq, Category.assoc, Category.assoc, reassoc_of% D.actLeft_leftWeight,
      ← coRight_natural (D.actAt_sheetWeight 0 0), ← Category.assoc D.leftWeight.hom,
      ← Category.assoc (D.leftWeight.hom ≫ _)]
    have h : (D.leftWeight.hom ≫ D.unitWeight 0) ≫ (D.sheetWeight 0).hom = 𝟙 _ := by
      rw [unitWeight, ← Category.assoc D.leftWeight.hom]
      change ((D.leftWeight.hom ≫ D.leftWeight.inv) ≫ (D.sheetWeight 0).inv) ≫ _ = _
      simp
    rw [h, Category.id_comp]
  have hz : D.T ◁ ((ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft) =
      (ρ_ (D.T ⊗ D.A)).inv ≫ (D.T ⊗ D.A) ◁ q ≫ (α_ D.T D.A X.X).hom ≫
        D.T ◁ X.bimodule.actLeft := by
    monoidal
  have hc : coRight (D.actAt 0) ≫ D.T ◁ ((ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft) =
      (ρ_ D.T).inv ≫ D.T ◁ q ≫ X.above 0 := by
    rw [hz, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, coRight_contraction]
  rw [lineLoop]
  erw [← loop_whiskerRight_comp]
  congr 1
  simp only [throughLine]
  rw [hu]
  change η[D.A] ▷ D.T ≫ D.A ◁ D.bubbleWeight ≫
    ((D.bimodule.actLeft ≫ coRight (D.actAt 0) : D.A ⊗ D.T ⟶ D.T ⊗ D.A) ≫
      D.T ◁ ((ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft) ≫ X.sigmaBar 0) = _
  simp only [Category.assoc]
  rw [reassoc_of% hc, X.above_sigmaBar, ← whisker_exchange_assoc,
    ← Category.assoc (η[D.A] ▷ D.T), D.bimodule.one_actLeft]
  simp only [← leftUnitor_naturality_assoc]

/-- A bimodule map that commutes with a crossing commutes with the crossing back. -/
theorem sigmaBar_comm {Y : D.CrossingObject} (i : Fin 2) {Z : Y.X ⟶ X.X}
    (hl : D.A ◁ Z ≫ X.bimodule.actLeft = Y.bimodule.actLeft ≫ Z)
    (hr : Z ▷ D.A ≫ X.bimodule.actRight = Y.bimodule.actRight ≫ Z)
    (hs : Z ▷ D.T ≫ X.sigma i = Y.sigma i ≫ D.T ◁ Z) :
    Y.sigmaBar i ≫ Z ▷ D.T = D.T ◁ Z ≫ X.sigmaBar i := by
  have hb := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) hr (by simp)
  have ha := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) hl
  rw [tensorHom_id] at hb
  rw [id_tensorHom] at ha
  calc
    _ = Y.sigmaBar i ≫ Y.below ≫ Z ▷ D.T := by rw [Y.sigmaBar_below_assoc]
    _ = Y.sigmaBar i ≫ Z ▷ D.T ≫ X.sigma i ≫ X.sigmaBar i := by
      rw [X.sigma_sigmaBar]; exact congrArg (Y.sigmaBar i ≫ ·) hb.symm
    _ = Y.above i ≫ D.T ◁ Z ≫ X.sigmaBar i := by
      rw [reassoc_of% hs, reassoc_of% Y.sigmaBar_sigma i]
    _ = _ := by rw [← reassoc_of% ha, X.above_sigmaBar]

/-- The unit passes back from a sheet as the coaction. -/
theorem one_sigmaBar_unitObject :
    (ρ_ D.T).inv ≫ D.T ◁ η[D.A] ≫ D.unitObject.sigmaBar 0 = coLeft D.bimodule.actLeft := by
  change (ρ_ D.T).inv ≫ D.T ◁ η[D.A] ≫ (D.sheetWeight 0).hom ▷ D.A ≫ D.unitTauBar 0 ≫
    D.A ◁ D.leftWeight.hom = _
  rw [whisker_exchange_assoc, unitTauBar_eq, Category.assoc, Category.assoc,
    reassoc_of% D.actAt_one 0, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc,
    ← coLeft_natural D.actLeft_leftWeight]
  have h : (D.sheetWeight 0).hom ≫ D.unitWeight 0 ≫ D.leftWeight.hom = 𝟙 _ := by
    rw [D.unitWeight_leftWeight, Iso.hom_inv_id]
  rw [reassoc_of% h]

set_option backward.isDefEq.respectTransparency false in
/-- A ring element passing back from the first sheet and onto the second is the element beside
the line. -/
theorem element_sigmaBar_sigma {Z : D.unitObject.X ⟶ X.X}
    (hl : D.A ◁ Z ≫ X.bimodule.actLeft = D.unitObject.bimodule.actLeft ≫ Z)
    (hr : Z ▷ D.A ≫ X.bimodule.actRight = D.unitObject.bimodule.actRight ≫ Z)
    (hs : Z ▷ D.T ≫ X.sigma 0 = D.unitObject.sigma 0 ≫ D.T ◁ Z) {w : D.T ⟶ D.T}
    (hw : D.A ◁ w ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ w) :
    (ρ_ D.T).inv ≫ D.T ◁ (η[D.A] ≫ Z) ≫ X.sigmaBar 0 ≫ X.X ◁ w ≫ X.sigma 1 =
      (λ_ D.T).inv ≫ (η[D.A] ≫ Z) ▷ D.T ≫ X.X ◁ w ≫ X.sigma 1 := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc]
  erw [← reassoc_of% sigmaBar_comm X 0 hl hr hs]
  change (ρ_ D.T).inv ≫ D.T ◁ η[D.A] ≫ (D.unitObject.sigmaBar 0 : D.T ⊗ D.A ⟶ D.A ⊗ D.T) ≫
    (Z : D.A ⟶ X.X) ▷ D.T ≫ X.X ◁ w ≫ X.sigma 1 = _
  rw [reassoc_of% one_sigmaBar_unitObject (D := D)]
  have hbal : X.bimodule.actRight ▷ D.T ≫ X.X ◁ w ≫ X.sigma 1 =
      (α_ _ _ _).hom ≫ X.X ◁ D.bimodule.actLeft ≫ X.X ◁ w ≫ X.sigma 1 := by
    have hb : X.bimodule.actRight ▷ D.T ≫ X.sigma 1 =
        (α_ _ _ _).hom ≫ X.X ◁ D.bimodule.actLeft ≫ X.sigma 1 := by
      rw [← X.below_sigma 1, reassoc_of% X.below_balanced]
    rw [← whisker_exchange_assoc, hb, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hw, MonoidalCategory.whiskerLeft_comp_assoc]
  have hd : (η[D.A] ≫ Δ[D.A]) ≫ μ[D.A] = η[D.A] := by
    rw [Category.assoc, D.comul_mul, Category.comp_id]
  have hr' : Z ▷ D.A ≫ X.bimodule.actRight = μ[D.A] ≫ Z := hr
  calc
    _ = 𝟙 _ ⊗≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T ⊗≫ (D.A ◁ D.bimodule.actLeft ≫ Z ▷ D.T) ⊗≫
        X.X ◁ w ≫ X.sigma 1 := by
      simp only [coLeft]; monoidal
    _ = 𝟙 _ ⊗≫ ((η[D.A] ≫ Δ[D.A]) ≫ Z ▷ D.A) ▷ D.T ⊗≫
        ((α_ _ _ _).hom ≫ X.X ◁ D.bimodule.actLeft ≫ X.X ◁ w ≫ X.sigma 1) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (((η[D.A] ≫ Δ[D.A]) ≫ μ[D.A]) ≫ Z) ▷ D.T ⊗≫ X.X ◁ w ≫ X.sigma 1 := by
      rw [← hbal, Category.assoc (η[D.A] ≫ Δ[D.A]) μ[D.A], ← hr']; monoidal
    _ = _ := by rw [hd]; monoidal

set_option backward.isDefEq.respectTransparency false in
/-- A weight on the left of the element between the two sheets is one of the region beside it. -/
theorem element_sigmaBar_leftWeight_sigma {Z : D.unitObject.X ⟶ X.X}
    (hl : D.A ◁ Z ≫ X.bimodule.actLeft = D.unitObject.bimodule.actLeft ≫ Z)
    (hr : Z ▷ D.A ≫ X.bimodule.actRight = D.unitObject.bimodule.actRight ≫ Z)
    (hs : Z ▷ D.T ≫ X.sigma 0 = D.unitObject.sigma 0 ≫ D.T ◁ Z) :
    (ρ_ D.T).inv ≫ D.T ◁ (η[D.A] ≫ Z) ≫ X.sigmaBar 0 ≫
        actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫ X.X ◁ D.sheetsWeight ≫
          X.sigma 1 =
      (λ_ D.T).inv ≫ (η[D.A] ≫ Z) ▷ D.T ≫ X.X ◁ (actLeftBy D.bimodule.actLeft
        (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ D.bubbleWeight) ≫ X.sigma 1 := by
  let c := D.psi.hom ≫ D.psi.hom
  have hc : IsCentralEnd c := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  let v := actLeftBy X.bimodule.actLeft c
  let v' := actRightBy X.bimodule.actRight c
  let L := actLeftBy D.bimodule.actLeft c
  have hw : D.A ◁ D.sheetsWeight ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ D.sheetsWeight := by
    simp only [sheetsWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [D.actLeft_sheetWeight, reassoc_of% D.actLeft_sheetWeight 0,
      reassoc_of% D.actLeft_sheetWeight 1, reassoc_of% D.actLeft_sheetWeight 1]
  have h1 : v ▷ D.T ≫ X.sigma 1 = X.sigma 1 ≫ L ▷ X.X := by
    have h := actLeftBy_naturality (X.isCrossing_sigma 1).left.symm c
    rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at h
  have h2 : v' ▷ D.T ≫ X.X ◁ D.sheetsWeight ≫ X.sigma 1 =
      X.X ◁ (L ≫ D.sheetsWeight) ≫ X.sigma 1 := by
    rw [← whisker_exchange_assoc, actRightBy_whiskerRight_comp
      (by rw [← X.below_sigma 1, reassoc_of% X.below_balanced]) c,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← actLeftBy_naturality hw]
  have hz : (η[D.A] ≫ Z) ≫ v = (η[D.A] ≫ Z) ≫ v' := by
    have a := actLeftBy_naturality hl c
    have b := actRightBy_naturality hr c
    simp only [v, v', Category.assoc]
    rw [← a, ← b]
    change η[D.A] ≫ actLeftBy μ[D.A] c ≫ Z = η[D.A] ≫ actRightBy μ[D.A] c ≫ Z
    rw [actLeftBy_mul hc, actRightBy_mul hc]
  have hW : L ≫ D.sheetsWeight = actLeftBy D.bimodule.actLeft
      (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ D.bubbleWeight := by
    have hL : L = D.leftWeight.hom ≫ D.leftWeight.hom :=
      (actLeftBy_comp D.bimodule.mul_actLeft _ D.psi_mul_right).symm
    rw [← Category.assoc D.psi.hom D.psi.hom, ← actLeftBy_comp D.bimodule.mul_actLeft _
      hc.mul_right, show actLeftBy D.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) = L from rfl]
    conv_rhs => rw [Category.assoc, bubbleWeight]; arg 2; rw [hL]
    simp
  have key := element_sigmaBar_sigma X hl hr hs hw
  rw [← whisker_exchange_assoc, h1, reassoc_of% key, ← hW]
  refine congrArg ((λ_ D.T).inv ≫ ·) ?_
  rw [← h1, whisker_exchange_assoc, ← comp_whiskerRight_assoc, hz, comp_whiskerRight_assoc, h2]

set_option backward.isDefEq.respectTransparency false in
/-- A ring on the second sheet back to the unit, read at the counit. -/
theorem lineLoop_counit (h : X.X ⟶ 𝟙_ C) {g : D.A ⟶ D.A} (hg : IsCentralEnd g) :
    lineLoop (X := X) (Y := D.unitObject) 1 (h ≫ η[D.A]) ≫ g ≫ ε[D.A] =
      loop θ (X.X ◁ D.bubbleWeight ≫ X.sigma 1 ≫ D.T ◁ h ≫ (ρ_ D.T).hom ≫
        actLeftBy D.bimodule.actLeft g ≫ (λ_ D.T).inv) := by
  have hs : D.T ◁ η[D.A] ≫ D.unitObject.sigmaBar 1 =
      (ρ_ D.T).hom ≫ coLeft D.bimodule.actLeft := by
    change D.T ◁ η[D.A] ≫ (D.sheetWeight 1).hom ▷ D.A ≫ D.unitTauBar 1 ≫
      D.A ◁ D.leftWeight.hom = _
    rw [whisker_exchange_assoc, unitTauBar_eq, Category.assoc, Category.assoc,
      reassoc_of% D.actAt_one 1, rightUnitor_naturality_assoc,
      ← coLeft_natural D.actLeft_leftWeight]
    have h : (D.sheetWeight 1).hom ≫ D.unitWeight 1 ≫ D.leftWeight.hom = 𝟙 _ := by
      rw [D.unitWeight_leftWeight, Iso.hom_inv_id]
    rw [reassoc_of% h]
  have hq : coLeft D.bimodule.actLeft ≫ (g ≫ ε[D.A]) ▷ D.T =
      actLeftBy D.bimodule.actLeft g ≫ (λ_ D.T).inv := by
    rw [← cancel_mono (λ_ D.T).hom]
    simp only [coLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [whisker_exchange_assoc, leftUnitor_naturality, ← associator_naturality_left_assoc]
    generalize hc : η[D.A] ≫ Δ[D.A] = c
    calc
      _ = (λ_ D.T).inv ≫ (c ≫ (g ≫ ε[D.A]) ▷ D.A ≫ (λ_ D.A).hom) ▷ D.T ≫
          D.bimodule.actLeft := by monoidal
      _ = _ := by subst hc; rw [copairing_counit hg]; rfl
  rw [lineLoop, ← loop_comp_whiskerRight]
  congr 1
  simp only [throughLine, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% hs, hq]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

set_option backward.isDefEq.respectTransparency false in
/-- Against any functional, an element between the two walls is two rings on opposite sheets
read at the counit. -/
theorem ribbonTrace_innerWall_outerWall (q : 𝟙_ C ⟶ X.X) (h : X.X ⟶ 𝟙_ C) :
    TensorCat.ribbonTrace θ
        (loop θ ((λ_ D.T).hom ≫ D.bubbleWeight ≫ (ρ_ D.T).inv ≫ D.T ◁ q ≫ X.sigmaBar 0) ≫
          loopLeft θ (X.sigmaBar 0 ≫
            actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫
              X.X ◁ D.sheetsWeight ≫ X.sigma 1) ≫ h) =
      TensorCat.ribbonTrace θ (η[D.A] ≫
        lineLoop (X := D.unitObject) (Y := X) 0 ((ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft) ≫
          lineLoop (Y := D.unitObject) 1 (h ≫ η[D.A]) ≫
            (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ ε[D.A]) := by
  let g := D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom
  have hg : IsCentralEnd g := D.isCentralEnd_psi_four
  let f : D.unitObject.X ⟶ X.X := (ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft
  have hξ := one_lineLoop_element X q
  rw [← hξ, Category.assoc, one_averageActRight_lineLoop X 0 f]
  let Z := averageActRight (lineLoop (X := D.unitObject) (Y := X) 0 f)
  have hZl := averageActRight_left (lineLoop_left (X := D.unitObject) (Y := X) 0 f)
  have hZr : Z ▷ D.A ≫ X.bimodule.actRight = D.unitObject.bimodule.actRight ≫ Z :=
    averageActRight_right _
  have hZs : Z ▷ D.T ≫ X.sigma 0 = D.unitObject.sigma 0 ≫ D.T ◁ Z := by
    have hs := sigma_zero_enclose_zero (averageActLeft_left f)
    have hZe : enclose 0 (averageActLeft f) = ((D.phi ^ 2 : kˣ) : k) • Z := by
      simp only [Z, enclose, lineLoop_averageActLeft]
    rw [hZe, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul] at hs
    exact smul_right_injective _ (Units.ne_zero _) hs
  have e : TensorCat.ribbonTrace θ ((η[D.A] ≫ Z) ≫ loopLeft θ
      (X.sigmaBar 0 ≫ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫
        X.X ◁ D.sheetsWeight ≫ X.sigma 1) ≫ h) = TensorCat.ribbonTrace θ
        (η[D.A] ≫ Z ≫ lineLoop (Y := D.unitObject) 1 (h ≫ η[D.A]) ≫ g ≫ ε[D.A]) := by
    rw [← loopLeft_comp_whiskerLeft, ← ribbonTrace_whiskerLeft_comp D.isRibbon]
    have hm := congrArg (fun z => (ρ_ D.T).hom ≫ z ≫ D.T ◁ h)
      (element_sigmaBar_leftWeight_sigma X hZl hZr hZs)
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at hm
    simp only [Category.assoc]
    rw [hm, ← Category.assoc (ρ_ D.T).hom, TensorCat.ribbonTrace_comm]
    simp only [Category.assoc]
    rw [← ribbonTrace_loop θ D.isRibbon.1, loop_whiskerRight_comp, lineLoop_counit X h hg,
      Category.assoc]
    congr 1
    congr 2
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [loop_whiskerLeft_comm]
    congr 1
    simp only [Category.assoc]
    rw [← id_tensorHom, ← leftUnitor_inv_naturality]
  simp only [Category.assoc] at e
  rw [show (averageActRight (lineLoop (X := D.unitObject) (Y := X) 0 f)) = Z from rfl, e,
    ← one_averageActRight_lineLoop X 0 f]

set_option backward.isDefEq.respectTransparency false in
/-- **An element enclosed by a wall that passes a second wall vanishes** when the object has no
morphisms to the unit of `C_A`. -/
theorem innerWall_comp_outerWall_eq_zero (hX : ∀ u : X ⟶ D.unitObject, u = 0)
    (q : 𝟙_ C ⟶ X.X) :
    loop θ ((λ_ D.T).hom ≫ D.bubbleWeight ≫ (ρ_ D.T).inv ≫ D.T ◁ q ≫ X.sigmaBar 0) ≫
      loopLeft θ (X.sigmaBar 0 ≫ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫
        X.X ◁ D.sheetsWeight ≫ X.sigma 1) = 0 := by
  let g := D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom
  have hg : IsCentralEnd g := D.isCentralEnd_psi_four
  let f : D.unitObject.X ⟶ X.X := (ρ_ D.A).inv ≫ D.A ◁ q ≫ X.bimodule.actLeft
  refine SpecialOrbifoldDatum.eq_of_ribbonTrace_comp (k := k) θ fun h => ?_
  have key : η[D.A] ≫ lineLoop 0 f ≫ lineLoop (Y := D.unitObject) 1 (h ≫ η[D.A]) ≫ g ≫ ε[D.A] =
      0 := by
    have hsq : D.unitObject.weightSq = g := by
      change actLeftBy μ[D.A] (D.psi.hom ≫ D.psi.hom) ≫ actRightBy μ[D.A] _ = _
      rw [actLeftBy_mul (D.isCentralEnd_psi.comp D.isCentralEnd_psi),
        actRightBy_mul (D.isCentralEnd_psi.comp D.isCentralEnd_psi)]
      simp [g]
    have h0 := ribbonTrace_lineLoop_lineLoop_eq_zero X hX f (h ≫ η[D.A])
    rw [hsq] at h0
    have hl : μ[D.A] ≫ (lineLoop 0 f ≫ lineLoop (Y := D.unitObject) 1 (h ≫ η[D.A]) ≫ g) =
        D.A ◁ (lineLoop 0 f ≫ lineLoop (Y := D.unitObject) 1 (h ≫ η[D.A]) ≫ g) ≫ μ[D.A] := by
      have a1 := lineLoop_left (X := D.unitObject) (Y := X) 0 f
      have a2 := lineLoop_left (X := X) (Y := D.unitObject) 1 (h ≫ η[D.A])
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← hg.mul_left]
      erw [reassoc_of% a2, reassoc_of% a1]
      rfl
    have h1 := (ribbonTrace_of_leftLinear hl).symm.trans h0
    simpa only [Category.assoc] using h1
  rw [Limits.zero_comp, Category.assoc, ribbonTrace_innerWall_outerWall X q h, key]

end FieldTheoryResults.Orbifold

end
