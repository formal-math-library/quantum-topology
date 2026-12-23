/-
Two loops of lines around a coupon average it into `C_A`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.Rings

/-!
# Loops of lines around coupons

The loop of a line around a morphism absorbs the averages over the actions of `A`.  So two loops
on opposite sheets, followed by the average over the right actions, are a multiple of the average
into `C_A`, whatever the morphism is.  A loop around a coupon between two objects that have
crossings with the line, cut down to objects of `C_A` along maps that commute with the crossings,
is the loop of the line around the coupon cut down.

## Main results

* `FieldTheoryResults.Orbifold.lineLoop_averageActRight`: a loop absorbs averaging on the right.
* `FieldTheoryResults.Orbifold.smul_averageActRight_lineLoop_lineLoop`: two loops and the average.
* `FieldTheoryResults.Orbifold.smul_ribbonTrace_lineLoop_lineLoop_comp`: the same under the trace.
* `FieldTheoryResults.Orbifold.comp_loop_comp`: a loop cut down to objects of `C_A`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The weight of a bubble is linear for both sheets. -/
theorem actAt_bubbleWeight (D : SpecialOrbifoldDatum k θ) (i : Fin 2) :
    D.bubbleWeight ▷ D.A ≫ D.actAt i = D.actAt i ≫ D.bubbleWeight := by
  have h : D.weightLeftInv ▷ D.A ≫ D.actAt i = D.actAt i ≫ D.weightLeftInv := by
    rw [weightLeftInv_eq]
    exact actLeftBy_actRight (D.actLeft_actAt i) _
  simp only [bubbleWeight_eq, weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc]
  rw [D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight,
    reassoc_of% D.actAt_sheetWeight, reassoc_of% h]

variable {D : SpecialOrbifoldDatum k θ} {X Y : D.CrossingObject}

/-- Closing a line on the left, after crossing back, passing a morphism and the weight of a
bubble and crossing, gives a right linear morphism. -/
theorem loopLeft_sigmaBar_sigma_right (i : Fin 2) (B : Y.X ⟶ X.X) :
    loopLeft θ (Y.sigmaBar i ≫ B ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i) ▷ D.A ≫
        X.bimodule.actRight =
      Y.bimodule.actRight ≫
        loopLeft θ (Y.sigmaBar i ≫ B ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i) := by
  let F := Y.sigmaBar i ≫ B ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i
  have hF : actSecondRight Y.bimodule.actRight D.T ≫ F =
      F ▷ D.A ≫ actSecondRight X.bimodule.actRight D.T := by
    simp only [F, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (Y.isCrossingBar_sigmaBar i).right,
      ← actSecondRight_natural_fst_assoc,
      ← actSecondRight_natural_snd_assoc (actAt_bubbleWeight D i),
      (X.isCrossing_sigma i).right]
  simp only [actSecondRight, Category.assoc] at hF
  change loopLeft θ F ▷ D.A ≫ _ = _ ≫ loopLeft θ F
  simp only [loopLeft]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ Y.bimodule.actRight ≫ TensorCat.coevaluationTwisted θ D.T ▷ Y.X) ⊗≫
        (D.Tᘁ : C) ◁ F ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ X.X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (Y.X ⊗ D.A) ⊗≫
        (D.Tᘁ : C) ◁ ((α_ D.T Y.X D.A).hom ≫ D.T ◁ Y.bimodule.actRight ≫ F) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ X.X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (Y.X ⊗ D.A) ⊗≫
        (D.Tᘁ : C) ◁ F ▷ D.A ⊗≫
          (((D.Tᘁ : C) ⊗ D.T) ◁ X.bimodule.actRight ≫ ε_ D.T (D.Tᘁ : C) ▷ X.X) ⊗≫ 𝟙 _ := by
      rw [hF]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The loop of a line absorbs averaging on the right. -/
theorem lineLoop_averageActRight (i : Fin 2) (g : X.X ⟶ Y.X) :
    lineLoop i (averageActRight g) = lineLoop i g := by
  refine eq_of_ribbonTrace_comp (k := k) θ fun B => ?_
  have e : ∀ h : X.X ⟶ Y.X, TensorCat.ribbonTrace θ (lineLoop i h ≫ B) =
      TensorCat.ribbonTrace θ (h ≫
        loopLeft θ (Y.sigmaBar i ≫ B ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i)) := fun h => by
    rw [lineLoop, ← loop_comp_whiskerRight, ribbonTrace_loop θ D.isRibbon.1]
    simp only [throughLine, Category.assoc]
    rw [← Category.assoc (X.X ◁ D.bubbleWeight), TensorCat.ribbonTrace_comm]
    simp only [Category.assoc]
    rw [ribbonTrace_whiskerLeft_comp D.isRibbon]
  have hL := loopLeft_sigmaBar_sigma_right i B
  rw [e, e, ← averageActRight_comp g hL]
  simpa using ribbonTrace_averageActRight
    (g ≫ loopLeft θ (Y.sigmaBar i ≫ B ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i))
    (B := 𝟙 X.X) (by simp)

/-- **Two loops on opposite sheets average a morphism into `C_A`.** -/
theorem smul_averageActRight_lineLoop_lineLoop (f : X.X ⟶ Y.X) :
    ((D.phi ^ 4 : kˣ) : k) • averageActRight (lineLoop 0 (lineLoop 1 f)) =
      (averageMap f).1 := by
  have hl : ∀ (c : k) (h : X.X ⟶ Y.X), lineLoop 0 (c • h) = c • lineLoop 0 h := fun c h => by
    simp [lineLoop, throughLine, loop]
  have ha : ∀ (c : k) (h : X.X ⟶ Y.X), averageActRight (c • h) = c • averageActRight h :=
    fun c h => by simp [averageActRight]
  change _ = enclose 0 (enclose 1 (averageActLeft f))
  rw [enclose, enclose, hl, lineLoop_averageActRight, lineLoop_averageActLeft, ha, smul_smul,
    ← Units.val_mul, ← pow_add]

/-- Against a right linear morphism two loops on opposite sheets have the trace of the average
into `C_A`. -/
theorem smul_ribbonTrace_lineLoop_lineLoop_comp (f : X.X ⟶ Y.X) {B : Y.X ⟶ X.X}
    (hB : B ▷ D.A ≫ X.bimodule.actRight = Y.bimodule.actRight ≫ B) :
    ((D.phi ^ 4 : kˣ) : k) • TensorCat.ribbonTrace θ (lineLoop 0 (lineLoop 1 f) ≫ B) =
      TensorCat.ribbonTrace θ ((averageMap f).1 ≫ B) := by
  have h := ribbonTrace_averageActRight (lineLoop 0 (lineLoop 1 f) ≫ B) (B := 𝟙 X.X) (by simp)
  rw [averageActRight_comp _ hB, Category.comp_id, Category.comp_id] at h
  rw [← h, ← smul_averageActRight_lineLoop_lineLoop, Linear.smul_comp,
    TensorCat.ribbonTrace_smul]

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- A loop around a coupon between objects with crossings, cut down to objects of `C_A` along maps
that commute with the crossings, is the loop of the line around the coupon cut down. -/
theorem comp_loop_comp (i : Fin 2) {N N' : C} {κ : N ⊗ D.T ⟶ D.T ⊗ N}
    {κ' : D.T ⊗ N' ⟶ N' ⊗ D.T} {ι : X.X ⟶ N} {π : N' ⟶ Y.X}
    (hι : ι ▷ D.T ≫ κ = X.sigma i ≫ D.T ◁ ι) (hπ : κ' ≫ π ▷ D.T = D.T ◁ π ≫ Y.sigmaBar i)
    (E : N ⟶ N') :
    ι ≫ loop θ (N ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ≫ π = lineLoop i (ι ≫ E ≫ π) := by
  rw [lineLoop, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  congr 1
  simp only [throughLine, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, reassoc_of% hι, hπ]

end FieldTheoryResults.Orbifold

end
