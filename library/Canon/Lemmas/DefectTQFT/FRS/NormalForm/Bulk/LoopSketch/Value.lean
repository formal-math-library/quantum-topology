/-
A loop around a fragment leaves the value of the chart unchanged.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelValue
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Algebra
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Crossing
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Slabs

/-!
# The value of a loop around a fragment

The windows of both sketches compose to the field with the unit in the middle.  So the two sketches
have the same value.

## Main results

* `DefectTQFT.FRS.readsAs_baseSketch`, `DefectTQFT.FRS.readsAs_loopSketch`: the values.
* `DefectTQFT.FRS.presentedVal_loopSketch_eq`: equal values.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section core

variable {X Y Z W : C} (R : List (C × Bool))

/-- A rectangle with one leg above, before the ribbons at its right. -/
theorem coreHom_none_one (g : 𝟙_ C ⟶ X) :
    (appIso signedObj ([] : List (C × Bool)) R).hom ≫
      ((tensorListIso signedObj ([] : List (C × Bool))).inv ≫ 𝟙 (𝟙_ C) ≫ g ≫ 𝟙 X ≫
        (tensorListIso signedObj [(X, true)]).hom) ▷ listObj signedObj R ≫
      (appIso signedObj [(X, true)] R).inv =
      ((λ_ _).inv ≫ g ▷ listObj signedObj R :
        listObj signedObj R ⟶ X ⊗ listObj signedObj R) := by
  rw [tensorListIso_singleton_hom]
  show (λ_ _).inv ≫ (𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ g ≫ 𝟙 _ ≫ (ρ_ X).inv) ▷ _ ≫
    ((α_ X (𝟙_ C) _).hom ≫ X ◁ (λ_ _).hom) = _
  monoidal

/-- A rectangle with two legs above, before the ribbons at its right. -/
theorem coreHom_none_two (g : 𝟙_ C ⟶ X ⊗ Y) :
    (appIso signedObj ([] : List (C × Bool)) R).hom ≫
      ((tensorListIso signedObj ([] : List (C × Bool))).inv ≫ 𝟙 (𝟙_ C) ≫ g ≫ 𝟙 (X ⊗ Y) ≫
        (tensorListIso signedObj [(X, true), (Y, true)]).hom) ▷ listObj signedObj R ≫
      (appIso signedObj [(X, true), (Y, true)] R).inv =
      ((λ_ _).inv ≫ g ▷ listObj signedObj R ≫ (α_ X Y _).hom :
        listObj signedObj R ⟶ X ⊗ (Y ⊗ listObj signedObj R)) := by
  rw [(tensorListIso_small X Y).2.2.1]
  show (λ_ _).inv ≫ (𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ g ≫ 𝟙 _ ≫ X ◁ (ρ_ Y).inv) ▷ _ ≫
    ((α_ X (Y ⊗ 𝟙_ C) _).hom ≫ X ◁ ((α_ Y (𝟙_ C) _).hom ≫ Y ◁ (λ_ _).hom)) = _
  monoidal

/-- A rectangle with two legs below, before the ribbons at its right. -/
theorem coreHom_two_none (g : X ⊗ Y ⟶ 𝟙_ C) :
    (appIso signedObj [(X, true), (Y, true)] R).hom ≫
      ((tensorListIso signedObj [(X, true), (Y, true)]).inv ≫ 𝟙 (X ⊗ Y) ≫ g ≫ 𝟙 (𝟙_ C) ≫
        (tensorListIso signedObj ([] : List (C × Bool))).hom) ▷ listObj signedObj R ≫
      (appIso signedObj ([] : List (C × Bool)) R).inv =
      ((α_ X Y _).inv ≫ g ▷ listObj signedObj R ≫ (λ_ _).hom :
        X ⊗ (Y ⊗ listObj signedObj R) ⟶ listObj signedObj R) := by
  rw [(tensorListIso_small X Y).2.2.2]
  show (X ◁ (Y ◁ (λ_ _).inv ≫ (α_ Y (𝟙_ C) _).inv) ≫ (α_ X (Y ⊗ 𝟙_ C) _).inv) ≫
    (X ◁ (ρ_ Y).hom ≫ 𝟙 _ ≫ g ≫ 𝟙 _ ≫ 𝟙 (𝟙_ C)) ▷ _ ≫ (λ_ _).hom = _
  monoidal

/-- A rectangle with three legs below and one above, before the ribbons at its right. -/
theorem coreHom_three_one (g : X ⊗ (Y ⊗ Z) ⟶ W) :
    (appIso signedObj [(X, true), (Y, true), (Z, true)] R).hom ≫
      ((tensorListIso signedObj [(X, true), (Y, true), (Z, true)]).inv ≫ 𝟙 (X ⊗ (Y ⊗ Z)) ≫ g ≫
        𝟙 W ≫ (tensorListIso signedObj [(W, true)]).hom) ▷ listObj signedObj R ≫
      (appIso signedObj [(W, true)] R).inv =
      ((𝟙 _ : X ⊗ (Y ⊗ (Z ⊗ listObj signedObj R)) ⟶ _) ⊗≫ g ▷ listObj signedObj R :
        X ⊗ (Y ⊗ (Z ⊗ listObj signedObj R)) ⟶ W ⊗ listObj signedObj R) := by
  rw [tensorListIso_three_inv, tensorListIso_singleton_hom]
  show ((X ◁ (Y ◁ (Z ◁ (λ_ _).inv ≫ (α_ Z (𝟙_ C) _).inv) ≫ (α_ Y _ _).inv)) ≫
      (α_ X _ _).inv) ≫ (X ◁ Y ◁ (ρ_ Z).hom ≫ 𝟙 _ ≫ g ≫ 𝟙 _ ≫ (ρ_ W).inv) ▷ _ ≫
    ((α_ W (𝟙_ C) _).hom ≫ W ◁ (λ_ _).hom) = _
  monoidal

/-- A rectangle with four legs above, before the ribbons at its right. -/
theorem coreHom_none_four (g : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ W))) :
    (appIso signedObj ([] : List (C × Bool)) R).hom ≫
      ((tensorListIso signedObj ([] : List (C × Bool))).inv ≫ 𝟙 (𝟙_ C) ≫ g ≫
        𝟙 (X ⊗ (Y ⊗ (Z ⊗ W))) ≫
        (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).hom) ▷
          listObj signedObj R ≫
      (appIso signedObj [(X, true), (Y, true), (Z, true), (W, true)] R).inv =
      ((λ_ _).inv ≫ g ▷ listObj signedObj R ≫ (α_ X _ _).hom ≫
          X ◁ ((α_ Y _ _).hom ≫ Y ◁ (α_ Z W _).hom) :
        listObj signedObj R ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ listObj signedObj R)))) := by
  show (λ_ _).inv ≫ (𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ g ≫ 𝟙 _ ≫
      (𝟙 _ ≫ X ◁ (𝟙 _ ≫ Y ◁ (𝟙 _ ≫ Z ◁ ((ρ_ W).inv ≫ W ◁ 𝟙 (𝟙_ C)))))) ▷ _ ≫
    ((α_ X _ _).hom ≫ X ◁ ((α_ Y _ _).hom ≫ Y ◁ ((α_ Z _ _).hom ≫ Z ◁ ((α_ W (𝟙_ C) _).hom ≫
      W ◁ (λ_ _).hom)))) = _
  monoidal

end core

variable (A : C) [FrobeniusObj A] {U V : C}

section slabHom

variable (f : (U ⊗ A) ⊗ V ⟶ A)

/-- The window of the pair without the loop. -/
theorem slabHom_basePair :
    (baseSketch A f).slabHom .pair BaseCoupon.pair.passing.1 BaseCoupon.pair.passing.2 =
      (U ◁ ((λ_ _).inv ≫ copairing A ▷ (V ⊗ 𝟙_ C) ≫ (α_ A A _).hom) :
        U ⊗ (V ⊗ 𝟙_ C) ⟶ U ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C)))) := by
  show listWhiskerLeft signedObj [(U, true)] _ = _
  refine (congrArg _ (coreHom_none_two [(V, true)] (copairing A))).trans ?_
  rfl

/-- The window of the vertex with one leg without the loop. -/
theorem slabHom_baseStub :
    (baseSketch A f).slabHom .stub BaseCoupon.stub.passing.1
        BaseCoupon.stub.passing.2 =
      (U ◁ A ◁ A ◁ ((λ_ _).inv ≫ fan A 0 ▷ (V ⊗ 𝟙_ C)) :
        U ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C))) ⟶
          U ⊗ (A ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C))))) := by
  show listWhiskerLeft signedObj [(U, true), (A, true), (A, true)] _ = _
  refine (congrArg _ (coreHom_none_one [(V, true)] (fan A 0))).trans ?_
  rfl

/-- The window of its edge without the loop. -/
theorem slabHom_baseStubEdge :
    (baseSketch A f).slabHom .stubEdge BaseCoupon.stubEdge.passing.1
        BaseCoupon.stubEdge.passing.2 =
      (U ◁ A ◁ ((α_ A A _).inv ≫ pairing A ▷ (V ⊗ 𝟙_ C) ≫ (λ_ _).hom) :
        U ⊗ (A ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C)))) ⟶
          U ⊗ (A ⊗ (V ⊗ 𝟙_ C))) := by
  show listWhiskerLeft signedObj [(U, true), (A, true)] _ = _
  refine (congrArg _ (coreHom_two_none [(V, true)] (pairing A))).trans ?_
  rfl

/-- The window of the field without the loop. -/
theorem slabHom_baseField :
    (baseSketch A f).slabHom .field BaseCoupon.field.passing.1
        BaseCoupon.field.passing.2 =
      ((𝟙 _ : U ⊗ (A ⊗ (V ⊗ 𝟙_ C)) ⟶ _) ⊗≫ ((α_ U A V).inv ≫ f) ▷ 𝟙_ C :
        U ⊗ (A ⊗ (V ⊗ 𝟙_ C)) ⟶
          A ⊗ 𝟙_ C) := by
  show listWhiskerLeft signedObj ([] : List (C × Bool)) _ = _
  refine (congrArg _ (coreHom_three_one ([] : List (C × Bool)) ((α_ U A V).inv ≫ f))).trans ?_
  rfl

/-- The window of the pair of the loop. -/
theorem slabHom_loopPair :
    (loopSketch A f).slabHom .loopPair LoopCoupon.loopPair.passing.1
        LoopCoupon.loopPair.passing.2 =
      (U ◁ ((λ_ _).inv ≫ (fan A 1 : 𝟙_ C ⟶ A ⊗ A) ▷ (V ⊗ 𝟙_ C) ≫ (α_ A A _).hom) :
        U ⊗ (V ⊗ 𝟙_ C) ⟶
          U ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C)))) := by
  show listWhiskerLeft signedObj [(U, true)] _ = _
  refine (congrArg _ (coreHom_none_two [(V, true)] (fan A 1))).trans ?_
  rfl

/-- The window of the pair inside the loop. -/
theorem slabHom_pairInLoop :
    (loopSketch A f).slabHom (.base .pair) (LoopCoupon.base .pair).passing.1
        (LoopCoupon.base .pair).passing.2 =
      (A ◁ U ◁ ((λ_ _).inv ≫ copairing A ▷ (V ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ A A _).hom) :
        A ⊗ (U ⊗ (V ⊗ (A ⊗ 𝟙_ C))) ⟶
          A ⊗ (U ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))))) := by
  show listWhiskerLeft signedObj [(A, true), (U, true)] _ = _
  refine (congrArg _ (coreHom_none_two [(V, true), (A, true)] (copairing A))).trans ?_
  rfl

/-- The window of the vertex with one leg inside the loop. -/
theorem slabHom_stubInLoop :
    (loopSketch A f).slabHom (.base .stub) (LoopCoupon.base .stub).passing.1
        (LoopCoupon.base .stub).passing.2 =
      (A ◁ U ◁ A ◁ A ◁ ((λ_ _).inv ≫ fan A 0 ▷ (V ⊗ (A ⊗ 𝟙_ C))) :
        A ⊗ (U ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))))) ⟶
          A ⊗ (U ⊗ (A ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))))))) := by
  show listWhiskerLeft signedObj [(A, true), (U, true), (A, true), (A, true)] _ = _
  refine (congrArg _ (coreHom_none_one [(V, true), (A, true)] (fan A 0))).trans ?_
  rfl

/-- The window of its edge inside the loop. -/
theorem slabHom_stubEdgeInLoop :
    (loopSketch A f).slabHom (.base .stubEdge) (LoopCoupon.base .stubEdge).passing.1
        (LoopCoupon.base .stubEdge).passing.2 =
      (A ◁ U ◁ A ◁ ((α_ A A _).inv ≫ pairing A ▷ (V ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom) :
        A ⊗ (U ⊗ (A ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))))) ⟶
          A ⊗ (U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))))) := by
  show listWhiskerLeft signedObj [(A, true), (U, true), (A, true)] _ = _
  refine (congrArg _ (coreHom_two_none [(V, true), (A, true)] (pairing A))).trans ?_
  rfl

/-- The window of the field inside the loop. -/
theorem slabHom_fieldInLoop :
    (loopSketch A f).slabHom (.base .field) (LoopCoupon.base .field).passing.1
        (LoopCoupon.base .field).passing.2 =
      (A ◁ ((𝟙 _ : U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))) ⟶ _) ⊗≫ ((α_ U A V).inv ≫ f) ▷ (A ⊗ 𝟙_ C)) :
        A ⊗ (U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))) ⟶
          A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) := by
  show listWhiskerLeft signedObj [(A, true)] _ = _
  refine (congrArg _ (coreHom_three_one [(A, true)] ((α_ U A V).inv ≫ f))).trans ?_
  rfl

/-- The window of the vertex with four legs. -/
theorem slabHom_loopFan :
    (loopSketch A f).slabHom .fan LoopCoupon.fan.passing.1
        LoopCoupon.fan.passing.2 =
      (A ◁ A ◁ ((λ_ _).inv ≫ (copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A])) ▷ (A ⊗ 𝟙_ C) ≫
          (α_ A _ _).hom ≫ A ◁ ((α_ A _ _).hom ≫ A ◁ (α_ A A _).hom)) :
        A ⊗ (A ⊗ (A ⊗ 𝟙_ C)) ⟶
          A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))))) := by
  show listWhiskerLeft signedObj [(A, true), (A, true)] _ = _
  refine (congrArg _ ((coreHom_none_four [(A, true)] (fan A 3)).trans
    (congrArg (fun g : 𝟙_ C ⟶ A ⊗ (A ⊗ (A ⊗ A)) => (λ_ (A ⊗ 𝟙_ C)).inv ≫ g ▷ (A ⊗ 𝟙_ C) ≫
      (α_ A _ _).hom ≫ A ◁ ((α_ A _ _).hom ≫ A ◁ (α_ A A _).hom)) (fan_three A)))).trans ?_
  rfl

/-- The window of the edge at the exit. -/
theorem slabHom_edgeExit :
    (loopSketch A f).slabHom .edgeExit LoopCoupon.edgeExit.passing.1
        LoopCoupon.edgeExit.passing.2 =
      (A ◁ ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))) ⟶
          A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) := by
  show listWhiskerLeft signedObj [(A, true)] _ = _
  refine (congrArg _ (coreHom_two_none [(A, true), (A, true), (A, true), (A, true)]
    (pairing A))).trans ?_
  rfl

/-- The window of the edge at the right side. -/
theorem slabHom_edgeRight :
    (loopSketch A f).slabHom .edgeRight LoopCoupon.edgeRight.passing.1
        LoopCoupon.edgeRight.passing.2 =
      (A ◁ A ◁ A ◁ ((α_ A A _).inv ≫ pairing A ▷ 𝟙_ C ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) ⟶
          A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) := by
  show listWhiskerLeft signedObj [(A, true), (A, true), (A, true)] _ = _
  refine (congrArg _ (coreHom_two_none ([] : List (C × Bool)) (pairing A))).trans ?_
  rfl

/-- The window of the edge at the left side. -/
theorem slabHom_edgeLeft :
    (loopSketch A f).slabHom .edgeLeft LoopCoupon.edgeLeft.passing.1
        LoopCoupon.edgeLeft.passing.2 =
      ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ 𝟙_ C) ≫ (λ_ _).hom :
        A ⊗ (A ⊗ (A ⊗ 𝟙_ C)) ⟶
          A ⊗ 𝟙_ C) := by
  show listWhiskerLeft signedObj ([] : List (C × Bool)) _ = _
  refine (congrArg _ (coreHom_two_none [(A, true)] (pairing A))).trans ?_
  rfl

end slabHom

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The windows without the loop compose to the field.** -/
theorem readsAs_baseSketch (f : (U ⊗ A) ⊗ V ⟶ A) (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ}
    (ha : e a = 1 - 6 * chartEps) (hb : e b = 17 / 5) :
    ((baseSketch A f).precomp e he).ReadsAs hθ a b
      (w := [(U, true), (V, true)]) (w' := [(A, true)])
      (U ◁ (ρ_ V).hom ≫ bareField A f ≫ (ρ_ A).inv : U ⊗ (V ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C) := by
  set S := (baseSketch A f).precomp e he
  have key : ∀ c : BaseCoupon, S.ReadsAs hθ (e.symm c.window.1) (e.symm c.window.2)
      (S.slabHom c c.passing.1 c.passing.2) := fun c => by
    have e1 := e.apply_symm_apply c.window.1
    have e2 := e.apply_symm_apply c.window.2
    refine GraphSketch.IsCouponSlab.readsAs hθ
      (GraphSketch.IsCouponSlab.precomp (by rw [e1, e2]; exact isCouponSlab_baseSketch A f c))
      ((baseSketch A f).isWindow_precomp ?_)
    rw [e1, e2]
    exact isWindow_baseSketch A f c.window_mem.1 c.window_mem.2.1 c.window_mem.2.2
  have win : ∀ q ∈ loopLevels, 1 - 6 * chartEps < q → S.IsWindow a (e.symm q) := fun q hq hlt =>
    (baseSketch A f).isWindow_precomp (by
      rw [ha, e.apply_symm_apply]
      exact isWindow_baseSketch A f (by simp [loopLevels]) hq hlt)
  have hb' : b = e.symm (17 / 5) := by rw [← hb, e.symm_apply_apply]
  have ha' : a = e.symm (1 - 6 * chartEps) := by rw [← ha, e.symm_apply_apply]
  subst hb' ha'
  have := chartEps_pos
  have := chartEps_le
  have h1 := key .pair
  have h2 := h1.comp hθ (key .stub)
    (win _ BaseCoupon.stub.window_mem.2.1 (by simp only [BaseCoupon.window]; linarith))
  have h3 := h2.comp hθ (key .stubEdge)
    (win _ BaseCoupon.stubEdge.window_mem.2.1 (by simp only [BaseCoupon.window]; linarith))
  have h4 := h3.comp hθ (key .field)
    (win _ BaseCoupon.field.window_mem.2.1 (by simp only [BaseCoupon.window]; linarith))
  refine cast (congrArg (fun φ => S.ReadsAs hθ _ (e.symm (17 / 5)) φ) ?_) h4
  calc _ = U ◁ (ρ_ V).hom ≫
        ((𝟙 _ : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ copairing A ▷ V ⊗≫
          U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ V ⊗≫ ((α_ U A V).inv ≫ f) ⊗≫ 𝟙 A) ≫
        (ρ_ A).inv := by
        show (((baseSketch A f).slabHom .pair BaseCoupon.pair.passing.1
            BaseCoupon.pair.passing.2 ≫ (baseSketch A f).slabHom .stub BaseCoupon.stub.passing.1
            BaseCoupon.stub.passing.2) ≫
          (baseSketch A f).slabHom .stubEdge BaseCoupon.stubEdge.passing.1
            BaseCoupon.stubEdge.passing.2) ≫ (baseSketch A f).slabHom .field
            BaseCoupon.field.passing.1 BaseCoupon.field.passing.2 = _
        rw [slabHom_basePair, slabHom_baseStub, slabHom_baseStubEdge, slabHom_baseField,
          show fan A 0 = η[A] from Category.comp_id _]
        monoidal
    _ = _ := by rw [baseFragment_eq A f]

/-- **The windows with the loop compose to the field**, for a special algebra and a morphism of
bimodules. -/
theorem readsAs_loopSketch (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (f : (U ⊗ A) ⊗ V ⟶ A)
    (hl : A ◁ f ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actLeft ≫ f)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ}
    (ha : e a = 1 - 6 * chartEps) (hb : e b = 17 / 5) :
    ((loopSketch A f).precomp e he).ReadsAs hθ a b
      (w := [(U, true), (V, true)]) (w' := [(A, true)])
      (U ◁ (ρ_ V).hom ≫ bareField A f ≫ (ρ_ A).inv : U ⊗ (V ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C) := by
  set S := (loopSketch A f).precomp e he
  have key : ∀ c : LoopCoupon, S.ReadsAs hθ (e.symm c.window.1) (e.symm c.window.2)
      (S.slabHom c c.passing.1 c.passing.2) := fun c => by
    have e1 := e.apply_symm_apply c.window.1
    have e2 := e.apply_symm_apply c.window.2
    refine GraphSketch.IsCouponSlab.readsAs hθ
      (GraphSketch.IsCouponSlab.precomp (by rw [e1, e2]; exact isCouponSlab_loopSketch A f c))
      ((loopSketch A f).isWindow_precomp ?_)
    rw [e1, e2]
    exact isWindow_loopSketch A f c.window_mem.1 c.window_mem.2.1 c.window_mem.2.2.1
  have win : ∀ q ∈ loopLevels, 1 - 6 * chartEps < q → S.IsWindow a (e.symm q) := fun q hq hlt =>
    (loopSketch A f).isWindow_precomp (by
      rw [ha, e.apply_symm_apply]
      exact isWindow_loopSketch A f (by simp [loopLevels]) hq hlt)
  have hb' : b = e.symm (17 / 5) := by rw [← hb, e.symm_apply_apply]
  have ha' : a = e.symm (1 - 6 * chartEps) := by rw [← ha, e.symm_apply_apply]
  subst hb' ha'
  have := chartEps_pos
  have := chartEps_le
  have h1 := key .loopPair
  have h2 := h1.comp hθ (readsAs_loopCrossing hθ A f e he (e.apply_symm_apply _)
      (e.apply_symm_apply (LoopCoupon.base .pair).window.1))
    (win _ (LoopCoupon.base .pair).window_mem.1 (by simp only [LoopCoupon.window]; linarith))
  have h3 := h2.comp hθ (key (.base .pair))
    (win _ (LoopCoupon.base .pair).window_mem.2.1 (by simp only [LoopCoupon.window]; linarith))
  have h4 := h3.comp hθ (key (.base .stub))
    (win _ (LoopCoupon.base .stub).window_mem.2.1
      (by simp only [LoopCoupon.window, BaseCoupon.window]; linarith))
  have h5 := h4.comp hθ (key (.base .stubEdge))
    (win _ (LoopCoupon.base .stubEdge).window_mem.2.1
      (by simp only [LoopCoupon.window, BaseCoupon.window]; linarith))
  have h6 := h5.comp hθ (key (.base .field))
    (win _ (LoopCoupon.base .field).window_mem.2.1 (by simp only [LoopCoupon.window]; linarith))
  have h7 := h6.comp hθ (key .fan)
    (win _ LoopCoupon.fan.window_mem.2.1 (by simp only [LoopCoupon.window]; linarith))
  have h8 := h7.comp hθ (key .edgeExit)
    (win _ LoopCoupon.edgeExit.window_mem.2.1 (by simp only [LoopCoupon.window]; linarith))
  have h9 := h8.comp hθ (key .edgeRight)
    (win _ LoopCoupon.edgeRight.window_mem.2.1 (by simp only [LoopCoupon.window]; linarith))
  have h10 := h9.comp hθ (key .edgeLeft)
    (win _ LoopCoupon.edgeLeft.window_mem.2.1 (by simp only [LoopCoupon.window]; linarith))
  refine cast (congrArg (fun φ => S.ReadsAs hθ _ (e.symm (17 / 5)) φ) ?_) h10
  calc _ = U ◁ (ρ_ V).hom ≫
        ((𝟙 _ : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ copairing A ▷ V ⊗≫
          ((β_ U A).hom ⊗ₘ (β_ A V).hom) ⊗≫
          A ◁ U ◁ copairing A ▷ (V ⊗ A) ⊗≫
          A ◁ U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ (V ⊗ A) ⊗≫
          A ◁ ((α_ U A V).inv ≫ f) ▷ A ⊗≫
          A ◁ A ◁ (copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A])) ▷ A ⊗≫
          A ◁ pairing A ▷ ((A ⊗ A ⊗ A) ⊗ A) ⊗≫ A ◁ A ◁ A ◁ pairing A ⊗≫ pairing A ▷ A ⊗≫
            𝟙 A) ≫
        (ρ_ A).inv := by
        show (((((((((loopSketch A f).slabHom .loopPair LoopCoupon.loopPair.passing.1
            LoopCoupon.loopPair.passing.2 ≫
          ((α_ U A (A ⊗ (V ⊗ 𝟙_ C))).inv ≫ (U ⊗ A) ◁ (A ◁ (ρ_ V).hom) ≫
            ((β_ U A).hom ⊗ₘ (β_ A V).hom) ≫ (A ⊗ U) ◁ (V ◁ (ρ_ A).inv) ≫
            (α_ A U (V ⊗ (A ⊗ 𝟙_ C))).hom)) ≫
          (loopSketch A f).slabHom (.base .pair) (LoopCoupon.base .pair).passing.1
            (LoopCoupon.base .pair).passing.2) ≫
          (loopSketch A f).slabHom (.base .stub) (LoopCoupon.base .stub).passing.1
            (LoopCoupon.base .stub).passing.2) ≫
          (loopSketch A f).slabHom (.base .stubEdge) (LoopCoupon.base .stubEdge).passing.1
            (LoopCoupon.base .stubEdge).passing.2) ≫
          (loopSketch A f).slabHom (.base .field) (LoopCoupon.base .field).passing.1
            (LoopCoupon.base .field).passing.2) ≫
          (loopSketch A f).slabHom .fan LoopCoupon.fan.passing.1 LoopCoupon.fan.passing.2) ≫
          (loopSketch A f).slabHom .edgeExit LoopCoupon.edgeExit.passing.1
            LoopCoupon.edgeExit.passing.2) ≫
          (loopSketch A f).slabHom .edgeRight LoopCoupon.edgeRight.passing.1
            LoopCoupon.edgeRight.passing.2) ≫
          (loopSketch A f).slabHom .edgeLeft LoopCoupon.edgeLeft.passing.1
            LoopCoupon.edgeLeft.passing.2 = _
        rw [slabHom_loopPair, slabHom_pairInLoop, slabHom_stubInLoop, slabHom_stubEdgeInLoop,
          slabHom_fieldInLoop, slabHom_loopFan, slabHom_edgeExit, slabHom_edgeRight,
          slabHom_edgeLeft, show fan A 0 = η[A] from Category.comp_id _, fan_one]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by rw [loopFragment_eq A θ hμΔ f hl hr]

variable {A} in
include hθ in
/-- **The loop leaves the value unchanged**, over any rescaled heights. -/
theorem presentedVal_loopSketch_eq (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (f : (U ⊗ A) ⊗ V ⟶ A)
    (hl : A ◁ f ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actLeft ≫ f)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ} (ha : e a = 1 - 6 * chartEps)
    (hb : e b = 17 / 5)
    (h₀ : ((baseSketch A f).precomp e he).IsWindow a b)
    (h₁ : ((loopSketch A f).precomp e he).IsWindow a b)
    {B B' : Boundary C} (hB : B.IsCentred) (hB' : B'.IsCentred)
    (hBp : B.pts = (((baseSketch A f).precomp e he).row a h₀.low).pts)
    (hBp' : B'.pts = (((baseSketch A f).precomp e he).row b h₀.high).pts)
    {d₀ d₁ : Diagram B B'}
    (hd₀ : d₀.figure = (((baseSketch A f).precomp e he).diagram h₀).figure)
    (hd₁ : d₁.figure = (((loopSketch A f).precomp e he).diagram h₁).figure) :
    d₀.presentedVal hθ hB hB' = d₁.presentedVal hθ hB hB' := by
  obtain ⟨p₀, q₀, hv₀⟩ := (readsAs_baseSketch A hθ f e he ha hb).presentedVal_eq hθ hB hB' h₀
    hBp hBp' hd₀
  have hlow : ∀ t, e t = 1 - 6 * chartEps → ∀ (i : ((baseSketch A f).precomp e he).IsCut t)
      (j : ((loopSketch A f).precomp e he).IsCut t),
      (((baseSketch A f).precomp e he).row t i).pts =
        (((loopSketch A f).precomp e he).row t j).pts := by
    intro t ht i j
    rw [GraphSketch.row_precomp _ ht i (isCut_baseSketch A f (by simp [loopLevels])),
      GraphSketch.row_precomp _ ht j (isCut_loopSketch A f (by simp [loopLevels]))]
    exact (row_loopSketch_low A f).symm
  have hhigh : ∀ t, e t = 17 / 5 → ∀ (i : ((baseSketch A f).precomp e he).IsCut t)
      (j : ((loopSketch A f).precomp e he).IsCut t),
      (((baseSketch A f).precomp e he).row t i).pts =
        (((loopSketch A f).precomp e he).row t j).pts := by
    intro t ht i j
    rw [GraphSketch.row_precomp _ ht i (isCut_baseSketch A f (by simp [loopLevels])),
      GraphSketch.row_precomp _ ht j (isCut_loopSketch A f (by simp [loopLevels]))]
    exact (row_loopSketch_high A f).symm
  obtain ⟨p₁, q₁, hv₁⟩ := (readsAs_loopSketch A hθ hμΔ f hl hr e he ha hb).presentedVal_eq hθ hB
    hB' h₁ (hBp.trans (hlow a ha _ _)) (hBp'.trans (hhigh b hb _ _)) hd₁
  rw [hv₀, hv₁]

end DefectTQFT.FRS

end
