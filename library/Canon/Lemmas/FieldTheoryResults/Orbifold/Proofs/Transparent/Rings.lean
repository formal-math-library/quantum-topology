/-
Two rings of opposite sheets between the unit and an object of `C_A` without maps to the unit.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Enclose
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.UnitObject
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Adjoint

/-!
# Two rings on opposite sheets

A morphism enclosed by a line on one sheet commutes with the crossing of that sheet, so it may
be moved out of an enclosure by a line on that sheet.  For an object without morphisms to the
unit of `C_A` this makes the weighted trace of a ring on the first sheet from the unit followed
by a ring on the second sheet back to it vanish.

## Main results

* `FieldTheoryResults.Orbifold.enclose_comp_left`: naturality of enclosing in one variable, for bimodule
  maps that commute with one crossing.
* `FieldTheoryResults.Orbifold.smul_ribbonTrace_lineLoop_lineLoop`: two rings as one and an average.
* `FieldTheoryResults.Orbifold.ribbonTrace_lineLoop_lineLoop_eq_zero`: the vanishing.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X X' Y : D.CrossingObject}

/-- Averaging on the right commutes with a right linear map after it. -/
theorem averageActRight_comp {Y' : D.CrossingObject} (f : X.X ⟶ Y.X) {v : Y.X ⟶ Y'.X}
    (hv : v ▷ D.A ≫ Y'.bimodule.actRight = Y.bimodule.actRight ≫ v) :
    averageActRight (f ≫ v) = averageActRight f ≫ v := by
  simp only [averageActRight, comp_whiskerRight, Category.assoc]
  rw [hv]

/-- Averaging on the right commutes with a right linear map before it. -/
theorem comp_averageActRight (f : X.X ⟶ Y.X) {u : X'.X ⟶ X.X}
    (hu : u ▷ D.A ≫ X.bimodule.actRight = X'.bimodule.actRight ≫ u) :
    averageActRight (u ≫ f) = u ≫ averageActRight f := by
  simp only [averageActRight, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← hu, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Enclosing by a line on the sheet `i` commutes with bimodule maps below that commute with the
crossing of that sheet. -/
theorem enclose_comp_left (i : Fin 2) {Z : X'.X ⟶ X.X}
    (hr : Z ▷ D.A ≫ X.bimodule.actRight = X'.bimodule.actRight ≫ Z)
    (hs : Z ▷ D.T ≫ X.sigma i = X'.sigma i ≫ D.T ◁ Z) (f : X.X ⟶ Y.X) :
    enclose i (Z ≫ f) = Z ≫ enclose i f := by
  have h : lineLoop i (Z ≫ f) = Z ≫ lineLoop i f := by
    rw [lineLoop, lineLoop, ← loop_whiskerRight_comp]
    congr 1
    simp only [throughLine, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← reassoc_of% hs, ← whisker_exchange_assoc]
  have e : averageActRight (Z ≫ lineLoop i f) = Z ≫ averageActRight (lineLoop i f) :=
    comp_averageActRight _ hr
  simp [enclose, h, e]

/-- Averaging on the left does not change a morphism moved onto a line. -/
theorem throughLine_averageActLeft (i : Fin 2) (f : X.X ⟶ Y.X) :
    throughLine i (averageActLeft f) = throughLine i f := by
  let c := η[D.A] ≫ Δ[D.A]
  have hl : ∀ (Z : D.CrossingObject), D.T ◁ Z.bimodule.actLeft ≫ Z.sigmaBar i =
      (α_ D.T D.A Z.X).inv ≫ D.actAt i ▷ Z.X ≫ Z.sigmaBar i := fun Z => by
    rw [← Z.above_sigmaBar i, CrossingObject.above, reassoc_of%
      D.contraction_actAt_balanced i Z.bimodule.mul_actLeft]
    simp
  have ha : ∀ (Z : D.CrossingObject), Z.above i =
      D.T ◁ ((λ_ Z.X).inv ≫ c ▷ Z.X ≫ (α_ D.A D.A Z.X).hom) ≫ (α_ D.T D.A (D.A ⊗ Z.X)).inv ≫
        (D.actAt i ⊗ₘ Z.bimodule.actLeft) := fun Z => rfl
  have key : D.T ◁ averageActLeft f ≫ Y.sigmaBar i =
      X.above i ≫ D.T ◁ f ≫ Y.sigmaBar i := by
    rw [ha]
    simp only [averageActLeft, c, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl]
    rw [associator_inv_naturality_right_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc, MonoidalCategory.tensorHom_def,
      Category.assoc]
  rw [throughLine, key, X.sigma_above_assoc]
  rfl

/-- Averaging on the left does not change a loop of a line around a morphism. -/
theorem lineLoop_averageActLeft (i : Fin 2) (f : X.X ⟶ Y.X) :
    lineLoop i (averageActLeft f) = lineLoop i f := by
  rw [lineLoop, throughLine_averageActLeft]
  rfl

/-- After a loop of a line only the right average of a morphism matters under the trace. -/
theorem ribbonTrace_lineLoop_comp (i : Fin 2) (f : Y.X ⟶ X.X) (B : X.X ⟶ Y.X) :
    TensorCat.ribbonTrace θ (lineLoop i f ≫ B) =
      TensorCat.ribbonTrace θ (lineLoop i f ≫ averageActRight B) := by
  have e : ∀ G : X.X ⟶ Y.X, TensorCat.ribbonTrace θ (lineLoop i f ≫ G) =
      TensorCat.ribbonTrace θ (D.T ◁ f ≫
        (X.sigmaBar i ≫ G ▷ D.T) ≫ Y.X ◁ D.bubbleWeight ≫ Y.sigma i) := fun G => by
    rw [lineLoop, ← loop_comp_whiskerRight, ribbonTrace_loop θ D.isRibbon.1]
    simp only [throughLine, Category.assoc]
    rw [← Category.assoc (Y.X ◁ D.bubbleWeight), TensorCat.ribbonTrace_comm]
    simp only [Category.assoc]
  have hb : ∀ G : X.X ⟶ Y.X, G ▷ D.T ≫ Y.X ◁ D.bubbleWeight ≫ Y.sigma i =
      X.X ◁ D.bubbleWeight ≫ G ▷ D.T ≫ Y.sigma i := fun G => by rw [whisker_exchange_assoc]
  have hw : X.below ≫ X.X ◁ D.bubbleWeight = X.X ◁ D.bubbleWeight ≫ X.below :=
    (whiskerLeft_comp_contraction D D.actLeft_bubbleWeight).symm
  rw [e, e]
  congr 2
  simp only [Category.assoc]
  conv_lhs => rw [← X.sigmaBar_below i]
  simp only [Category.assoc]
  rw [hb, hb, reassoc_of% hw, below_whiskerRight_sigma]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- Two rings on opposite sheets from the unit and back to it are, under the weighted trace, the
first one and the average of the second. -/
theorem smul_ribbonTrace_lineLoop_lineLoop (f : D.unitObject.X ⟶ X.X)
    (f' : X.X ⟶ D.unitObject.X) :
    ((D.phi ^ 2 : kˣ) : k) • TensorCat.ribbonTrace θ
        (lineLoop 0 f ≫ lineLoop 1 f' ≫ D.unitObject.weightSq) =
      TensorCat.ribbonTrace θ
        (averageActRight (lineLoop 0 f) ≫ (averageMap f').1 ≫ D.unitObject.weightSq) := by
  let c : k := ((D.phi ^ 2 : kˣ) : k)
  have hc : c ≠ 0 := Units.ne_zero _
  let f₀ := averageActLeft f
  let B : X.X ⟶ D.unitObject.X := averageActRight (lineLoop 1 f' ≫ D.unitObject.weightSq)
  have hB : B = averageActRight (lineLoop 1 f') ≫ D.unitObject.weightSq := by
    simp only [B, averageActRight, comp_whiskerRight, Category.assoc]
    rw [D.unitObject.weightSq_actRight]
  -- the ring on the first sheet, made linear on both sides
  let Z := averageActRight (lineLoop 0 f)
  have hZe : c • Z = enclose 0 f₀ := by
    simp only [Z, f₀, enclose, lineLoop_averageActLeft, c]
  have hZr : Z ▷ D.A ≫ X.bimodule.actRight = D.unitObject.bimodule.actRight ≫ Z :=
    averageActRight_right _
  have hZs : Z ▷ D.T ≫ X.sigma 0 = D.unitObject.sigma 0 ≫ D.T ◁ Z := by
    have h := sigma_zero_enclose_zero (averageActLeft_left f)
    rw [show averageActLeft f = f₀ from rfl, ← hZe, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] at h
    exact smul_right_injective _ hc h
  have h1 : TensorCat.ribbonTrace θ (lineLoop 0 f ≫ lineLoop 1 f' ≫ D.unitObject.weightSq) =
      TensorCat.ribbonTrace θ (lineLoop 0 f ≫ averageActRight (lineLoop 1 f') ≫
        D.unitObject.weightSq) := by
    rw [ribbonTrace_lineLoop_comp, ← hB]
  have h2 : Z ≫ averageActRight (lineLoop 1 f') =
      averageActRight (lineLoop 0 f ≫ averageActRight (lineLoop 1 f')) :=
    (averageActRight_comp _ (averageActRight_right _)).symm
  have h3 : TensorCat.ribbonTrace θ (lineLoop 0 f ≫ averageActRight (lineLoop 1 f') ≫
      D.unitObject.weightSq) = TensorCat.ribbonTrace θ
        (Z ≫ averageActRight (lineLoop 1 f') ≫ D.unitObject.weightSq) := by
    rw [← Category.assoc, ← Category.assoc Z, h2,
      ribbonTrace_averageActRight _ D.unitObject.weightSq_actRight]
  have h4 : c • enclose 0 (averageActRight (lineLoop 1 f')) = (averageMap f').1 := by
    change _ = enclose 0 (enclose 1 (averageActLeft f'))
    rw [show enclose 1 (averageActLeft f') = c • averageActRight (lineLoop 1 f') by
      simp only [enclose, lineLoop_averageActLeft, c]]
    simp [enclose, averageActRight, lineLoop, throughLine, loop, smul_smul, mul_comm]
  rw [h1, h3, ← Category.assoc, ← ribbonTrace_enclose 0, enclose_comp_left 0 hZr hZs,
    Category.assoc, ← TensorCat.ribbonTrace_smul, ← Linear.comp_smul, ← Linear.smul_comp, h4]

variable (X) in
/-- **Two rings on opposite sheets vanish**: for an object without morphisms to the unit of
`C_A`, a ring on the first sheet from the unit followed by one on the second sheet back to it
has weighted trace zero. -/
theorem ribbonTrace_lineLoop_lineLoop_eq_zero (hX : ∀ u : X ⟶ D.unitObject, u = 0)
    (f : D.unitObject.X ⟶ X.X) (f' : X.X ⟶ D.unitObject.X) :
    TensorCat.ribbonTrace θ
      (lineLoop 0 f ≫ lineLoop 1 f' ≫ D.unitObject.weightSq) = 0 := by
  refine (smul_eq_zero.1 ((smul_ribbonTrace_lineLoop_lineLoop f f').trans ?_)).resolve_left
    (Units.ne_zero (D.phi ^ 2))
  rw [show (averageMap f').1 = 0 from congrArg Subtype.val (hX (averageMap f')),
    Limits.zero_comp, Limits.comp_zero, ← zero_smul k (0 : D.unitObject.X ⟶ D.unitObject.X),
    TensorCat.ribbonTrace_smul, zero_smul]

end FieldTheoryResults.Orbifold

end
