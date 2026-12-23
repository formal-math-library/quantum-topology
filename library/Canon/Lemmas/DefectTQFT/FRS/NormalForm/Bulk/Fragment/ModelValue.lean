/-
The fragment with one exit has the value of the field alone.
-/
import Canon.Lemmas.DefectTQFT.FRS.BulkLoop
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelSlabs

/-!
# The value of the fragment with one exit

The eight windows of the fragment with one exit compose to the crossing of `A` over `V`, followed
by the field with the unit in the middle and the product with the crossed leg.  For a morphism of
right modules this is the field alone.

## Main results

* `DefectTQFT.FRS.exitFragment_eq`: the algebra.
* `DefectTQFT.FRS.presentedVal_exitSketch_eq`: equal values.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [FrobeniusObj A] {U V : C}

/-- **The algebra of the fragment with one exit.** -/
theorem exitFragment_eq (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    (𝟙 _ : U ⊗ (A ⊗ V) ⟶ U ⊗ (A ⊗ V)) ⊗≫ U ◁ (β_ A V).hom ⊗≫
      U ◁ copairing A ▷ (V ⊗ A) ⊗≫
      U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ (V ⊗ A) ⊗≫
      ((α_ U A V).inv ≫ f) ▷ A ⊗≫
      A ◁ tripod A ▷ A ⊗≫ pairing A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A =
      (α_ U A V).inv ≫ f := by
  have hcap : copairing A ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ pairing A) ≫ (ρ_ A).hom = η[A] := by
    rw [copairing, pairing, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc, Category.assoc,
      ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]
  have hmul : A ◁ tripod A ▷ A ⊗≫ pairing A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A =
      (𝟙 _ : A ⊗ (𝟙_ C ⊗ A) ⟶ _) ⊗≫ μ[A] ⊗≫ 𝟙 A := by
    rw [tripod]
    calc _ = 𝟙 _ ⊗≫ A ◁ copairing A ▷ A ⊗≫ ((A ⊗ A) ◁ (Δ[A] ▷ A) ≫
            pairing A ▷ ((A ⊗ A) ⊗ A)) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A) ▷ A ⊗≫
            Δ[A] ▷ A ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A) ⊗≫ 𝟙 A := by
          rw [whiskerLeft_copairing_pairing]
          monoidal
      _ = _ := by
          rw [comul_whiskerRight_pairing]
          monoidal
  calc _ = 𝟙 _ ⊗≫ U ◁ (β_ A V).hom ⊗≫
        U ◁ (copairing A ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ pairing A) ≫ (ρ_ A).hom) ▷ V ▷ A ⊗≫
        ((α_ U A V).inv ≫ f) ▷ A ⊗≫
        (A ◁ tripod A ▷ A ⊗≫ pairing A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A) := by
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (β_ A V).hom ⊗≫ (bareField A f ▷ A ≫ μ[A]) ⊗≫ 𝟙 A := by
        rw [hcap, hmul, bareField]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((β_ A V).hom ≫ (β_ A V).inv) ⊗≫ ((α_ U A V).inv ≫ f) ⊗≫ 𝟙 A := by
        rw [bareField_whiskerRight_mul A f hr]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

variable [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The comparison of the two products of one letter and of two. -/
theorem tensorListIso_small (X Y : C) :
    (tensorListIso signedObj [(X, true)]).hom = ((ρ_ X).inv : X ⟶ X ⊗ 𝟙_ C) ∧
    (tensorListIso signedObj [(X, true)]).inv = ((ρ_ X).hom : X ⊗ 𝟙_ C ⟶ X) ∧
    (tensorListIso signedObj [(X, true), (Y, true)]).hom =
      (X ◁ (ρ_ Y).inv : X ⊗ Y ⟶ X ⊗ (Y ⊗ 𝟙_ C)) ∧
    (tensorListIso signedObj [(X, true), (Y, true)]).inv =
      (X ◁ (ρ_ Y).hom : X ⊗ (Y ⊗ 𝟙_ C) ⟶ X ⊗ Y) := by
  have h1 : (tensorListIso signedObj [(X, true)]).hom = ((ρ_ X).inv : X ⟶ X ⊗ 𝟙_ C) :=
    tensorListIso_singleton_hom signedObj (X, true)
  have h2 : (tensorListIso signedObj [(X, true), (Y, true)]).hom =
      (X ◁ (ρ_ Y).inv : X ⊗ Y ⟶ X ⊗ (Y ⊗ 𝟙_ C)) := by
    show 𝟙 _ ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ 𝟙 (𝟙_ C)) = _
    simp
  refine ⟨h1, Iso.inv_ext ?_, h2, Iso.inv_ext ?_⟩
  · rw [h1]
    exact (ρ_ X).inv_hom_id
  · rw [h2]
    show X ◁ (ρ_ Y).inv ≫ X ◁ (ρ_ Y).hom = 𝟙 (X ⊗ Y)
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [FrobeniusObj A] in
/-- The inverse comparison of the two products of three letters. -/
theorem tensorListIso_three_inv (X Y Z : C) :
    (tensorListIso signedObj [(X, true), (Y, true), (Z, true)]).inv =
      (X ◁ Y ◁ (ρ_ Z).hom : X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C)) ⟶ X ⊗ (Y ⊗ Z)) := by
  refine Iso.inv_ext ?_
  rw [tensorListIso_three]
  show X ◁ Y ◁ (ρ_ Z).inv ≫ X ◁ Y ◁ (ρ_ Z).hom = 𝟙 (X ⊗ (Y ⊗ Z))
  simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

omit [FrobeniusObj A] in
/-- **The window of the field alone reads as the field.** -/
theorem readsAs_bareSketch (f : (U ⊗ A) ⊗ V ⟶ A) (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ}
    (ha : e a = 1 - 6 * chartEps) (hb : e b = 11 / 2) :
    ((bareSketch A f).precomp e he).ReadsAs hθ a b
      (w := [(U, true), (A, true), (V, true)]) (w' := [(A, true)])
      (U ◁ A ◁ (ρ_ V).hom ≫ ((α_ U A V).inv ≫ f) ≫ (ρ_ A).inv :
        U ⊗ (A ⊗ (V ⊗ 𝟙_ C)) ⟶ A ⊗ 𝟙_ C) := by
  have H : ((bareSketch A f).precomp e he).IsCouponSlab a b () [] [] :=
    GraphSketch.IsCouponSlab.precomp (by rw [ha, hb]; exact isCouponSlab_bareSketch A f)
  have hw : ((bareSketch A f).precomp e he).IsWindow a b :=
    (bareSketch A f).isWindow_precomp (by rw [ha, hb]; exact isWindow_bareSketch A f)
  refine cast (congrArg (fun φ => ((bareSketch A f).precomp e he).ReadsAs hθ a b φ) ?_)
    (H.readsAs hθ hw)
  show (appIso signedObj [(U, true), (A, true), (V, true)] []).hom ≫
    ((tensorListIso signedObj [(U, true), (A, true), (V, true)]).inv ≫ 𝟙 _ ≫
      ((α_ U A V).inv ≫ f) ≫ 𝟙 _ ≫ (tensorListIso signedObj [(A, true)]).hom) ▷ 𝟙_ C ≫
      (appIso signedObj [(A, true)] []).inv = _
  rw [tensorListIso_three_inv, (tensorListIso_small A A).1]
  show ((U ◁ (A ◁ (V ◁ (λ_ (𝟙_ C)).inv ≫ (α_ V (𝟙_ C) (𝟙_ C)).inv) ≫ (α_ A _ (𝟙_ C)).inv)) ≫
      (α_ U _ (𝟙_ C)).inv) ≫ _ ≫ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom) = _
  monoidal

section slabHom

variable (f : (U ⊗ A) ⊗ V ⟶ A)

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- The window of the pair. -/
theorem slabHom_pair :
    (exitSketch A f).slabHom .pair ExitCoupon.pair.passing.1 ExitCoupon.pair.passing.2 =
      (U ◁ ((λ_ _).inv ≫ copairing A ▷ (V ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ A A _).hom) :
        U ⊗ (V ⊗ (A ⊗ 𝟙_ C)) ⟶ U ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))))) := by
  show U ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ copairing A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true)]).hom) ▷ (V ⊗ (A ⊗ 𝟙_ C)) ≫
    ((α_ A (A ⊗ 𝟙_ C) (V ⊗ (A ⊗ 𝟙_ C))).hom ≫
      A ◁ ((α_ A (𝟙_ C) (V ⊗ (A ⊗ 𝟙_ C))).hom ≫ A ◁ (λ_ (V ⊗ (A ⊗ 𝟙_ C))).hom))) = _
  rw [(tensorListIso_small A A).2.2.1]
  monoidal

/-- The window of the vertex with one leg. -/
theorem slabHom_stub :
    (exitSketch A f).slabHom .stub ExitCoupon.stub.passing.1 ExitCoupon.stub.passing.2 =
      (U ◁ A ◁ A ◁ ((λ_ _).inv ≫ η[A] ▷ (V ⊗ (A ⊗ 𝟙_ C))) :
        U ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))) ⟶ U ⊗ (A ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))))) := by
  show U ◁ A ◁ A ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ fan A 0 ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true)]).hom) ▷ (V ⊗ (A ⊗ 𝟙_ C)) ≫
    ((α_ A (𝟙_ C) (V ⊗ (A ⊗ 𝟙_ C))).hom ≫ A ◁ (λ_ (V ⊗ (A ⊗ 𝟙_ C))).hom)) = _
  rw [(tensorListIso_small A A).1, show fan A 0 = η[A] from Category.comp_id _]
  monoidal

/-- The window of the edge of the vertex with one leg. -/
theorem slabHom_stubEdge :
    (exitSketch A f).slabHom .stubEdge ExitCoupon.stubEdge.passing.1
        ExitCoupon.stubEdge.passing.2 =
      (U ◁ A ◁ ((α_ A A _).inv ≫ pairing A ▷ (V ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom) :
        U ⊗ (A ⊗ (A ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))))) ⟶ U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))) := by
  show U ◁ A ◁ ((A ◁ (A ◁ (λ_ (V ⊗ (A ⊗ 𝟙_ C))).inv ≫
      (α_ A (𝟙_ C) (V ⊗ (A ⊗ 𝟙_ C))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (V ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

/-- The window of the field. -/
theorem slabHom_field :
    (exitSketch A f).slabHom .field ExitCoupon.field.passing.1 ExitCoupon.field.passing.2 =
      ((𝟙 _ : U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))) ⟶ _) ⊗≫ ((α_ U A V).inv ≫ f) ▷ (A ⊗ 𝟙_ C) :
        U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  show ((U ◁ (A ◁ (V ◁ (λ_ (A ⊗ 𝟙_ C)).inv ≫ (α_ V (𝟙_ C) (A ⊗ 𝟙_ C)).inv) ≫
      (α_ A _ (A ⊗ 𝟙_ C)).inv)) ≫ (α_ U _ (A ⊗ 𝟙_ C)).inv) ≫
    ((tensorListIso signedObj [(U, true), (A, true), (V, true)]).inv ≫ 𝟙 _ ≫
      ((α_ U A V).inv ≫ f) ≫ 𝟙 _ ≫ (tensorListIso signedObj [(A, true)]).hom) ▷ (A ⊗ 𝟙_ C) ≫
    ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom) = _
  rw [tensorListIso_three_inv, (tensorListIso_small A A).1]
  monoidal

/-- The window of the vertex. -/
theorem slabHom_fan :
    (exitSketch A f).slabHom .fan ExitCoupon.fan.passing.1 ExitCoupon.fan.passing.2 =
      (A ◁ ((λ_ _).inv ≫ tripod A ▷ (A ⊗ 𝟙_ C) ≫ (α_ A (A ⊗ A) _).hom ≫ A ◁ (α_ A A _).hom) :
        A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) := by
  show A ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ fan A 2 ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ (A ⊗ 𝟙_ C) ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (A ⊗ 𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom)))) = _
  rw [tensorListIso_three, fan_two]
  monoidal

/-- The window of the left edge. -/
theorem slabHom_leftEdge :
    (exitSketch A f).slabHom .leftEdge ExitCoupon.leftEdge.passing.1
        ExitCoupon.leftEdge.passing.2 =
      ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) ⟶ A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) := by
  show (A ◁ (A ◁ (λ_ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv ≫
      (α_ A (𝟙_ C) (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

/-- The window of the right edge. -/
theorem slabHom_rightEdge :
    (exitSketch A f).slabHom .rightEdge ExitCoupon.rightEdge.passing.1
        ExitCoupon.rightEdge.passing.2 =
      (A ◁ ((α_ A A _).inv ≫ pairing A ▷ 𝟙_ C ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ 𝟙_ C)) ⟶ A ⊗ 𝟙_ C) := by
  show A ◁ ((A ◁ (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      𝟙_ C ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

end slabHom

/-- **The windows of the fragment with one exit compose to the field.** -/
theorem readsAs_exitSketch (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ}
    (ha : e a = 1 - 6 * chartEps) (hb : e b = 11 / 2) :
    ((exitSketch A f).precomp e he).ReadsAs hθ a b
      (w := [(U, true), (A, true), (V, true)]) (w' := [(A, true)])
      (U ◁ A ◁ (ρ_ V).hom ≫ ((α_ U A V).inv ≫ f) ≫ (ρ_ A).inv :
        U ⊗ (A ⊗ (V ⊗ 𝟙_ C)) ⟶ A ⊗ 𝟙_ C) := by
  set S := (exitSketch A f).precomp e he
  have key : ∀ c : ExitCoupon, S.ReadsAs hθ (e.symm c.window.1) (e.symm c.window.2)
      (S.slabHom c c.passing.1 c.passing.2) := fun c => by
    have e1 := e.apply_symm_apply c.window.1
    have e2 := e.apply_symm_apply c.window.2
    refine GraphSketch.IsCouponSlab.readsAs hθ
      (GraphSketch.IsCouponSlab.precomp (by rw [e1, e2]; exact isCouponSlab_exitSketch A f c))
      ((exitSketch A f).isWindow_precomp ?_)
    rw [e1, e2]
    exact isWindow_exitSketch A f c.window_mem.1 c.window_mem.2.1 c.window_mem.2.2.1
  have win : ∀ q ∈ exitLevels, 1 - 6 * chartEps < q → S.IsWindow a (e.symm q) := fun q hq hlt =>
    (exitSketch A f).isWindow_precomp (by
      rw [ha, e.apply_symm_apply]
      exact isWindow_exitSketch A f (by simp [exitLevels]) hq hlt)
  have hb' : b = e.symm (11 / 2) := by rw [← hb, e.symm_apply_apply]
  subst hb'
  have := chartEps_pos
  have := chartEps_le
  have h1 : S.ReadsAs hθ a (e.symm ExitCoupon.pair.window.1) _ :=
    readsAs_crossing hθ A f e he ha (e.apply_symm_apply _)
  have h2 := h1.comp hθ (key .pair)
    (win _ ExitCoupon.pair.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  have h3 := h2.comp hθ (key .stub)
    (win _ ExitCoupon.stub.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  have h4 := h3.comp hθ (key .stubEdge)
    (win _ ExitCoupon.stubEdge.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  have h5 := h4.comp hθ (key .field)
    (win _ ExitCoupon.field.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  have h6 := h5.comp hθ (key .fan)
    (win _ ExitCoupon.fan.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  have h7 := h6.comp hθ (key .leftEdge)
    (win _ ExitCoupon.leftEdge.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  have h8 := h7.comp hθ (key .rightEdge)
    (win _ ExitCoupon.rightEdge.window_mem.2.1 (by simp only [ExitCoupon.window]; linarith))
  refine cast (congrArg (fun φ => S.ReadsAs hθ a (e.symm (11 / 2)) φ) ?_) h8
  calc _ = U ◁ A ◁ (ρ_ V).hom ≫
        ((𝟙 _ : U ⊗ (A ⊗ V) ⟶ U ⊗ (A ⊗ V)) ⊗≫ U ◁ (β_ A V).hom ⊗≫
          U ◁ copairing A ▷ (V ⊗ A) ⊗≫
          U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ (V ⊗ A) ⊗≫
          ((α_ U A V).inv ≫ f) ▷ A ⊗≫
          A ◁ tripod A ▷ A ⊗≫ pairing A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A) ≫
        (ρ_ A).inv := by
        show ((((((((U ◁ A ◁ (ρ_ V).hom ≫ U ◁ (β_ A V).hom ≫ U ◁ V ◁ (ρ_ A).inv) ≫
          (exitSketch A f).slabHom .pair ExitCoupon.pair.passing.1
            ExitCoupon.pair.passing.2) ≫ (exitSketch A f).slabHom .stub ExitCoupon.stub.passing.1
            ExitCoupon.stub.passing.2) ≫
          (exitSketch A f).slabHom .stubEdge ExitCoupon.stubEdge.passing.1
            ExitCoupon.stubEdge.passing.2) ≫ (exitSketch A f).slabHom .field
              ExitCoupon.field.passing.1
            ExitCoupon.field.passing.2) ≫
          (exitSketch A f).slabHom .fan ExitCoupon.fan.passing.1
            ExitCoupon.fan.passing.2) ≫ (exitSketch A f).slabHom .leftEdge
              ExitCoupon.leftEdge.passing.1
            ExitCoupon.leftEdge.passing.2) ≫
          (exitSketch A f).slabHom .rightEdge ExitCoupon.rightEdge.passing.1
            ExitCoupon.rightEdge.passing.2) = _
        rw [slabHom_pair, slabHom_stub, slabHom_stubEdge, slabHom_field, slabHom_fan,
          slabHom_leftEdge, slabHom_rightEdge]
        monoidal
    _ = _ := by rw [exitFragment_eq A f hr]

variable {A} in
include hθ in
/-- **The fragment with one exit has the value of the field alone**, over any rescaled heights. -/
theorem presentedVal_exitSketch_eq (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ} (ha : e a = 1 - 6 * chartEps)
    (hb : e b = 11 / 2)
    (h₀ : ((bareSketch A f).precomp e he).IsWindow a b)
    (h₁ : ((exitSketch A f).precomp e he).IsWindow a b)
    {B B' : Boundary C} (hB : B.IsCentred) (hB' : B'.IsCentred)
    (hBp : B.pts = (((bareSketch A f).precomp e he).row a h₀.low).pts)
    (hBp' : B'.pts = (((bareSketch A f).precomp e he).row b h₀.high).pts)
    {d₀ d₁ : Diagram B B'}
    (hd₀ : d₀.figure = (((bareSketch A f).precomp e he).diagram h₀).figure)
    (hd₁ : d₁.figure = (((exitSketch A f).precomp e he).diagram h₁).figure) :
    d₀.presentedVal hθ hB hB' = d₁.presentedVal hθ hB hB' := by
  obtain ⟨p₀, q₀, hv₀⟩ := (readsAs_bareSketch A hθ f e he ha hb).presentedVal_eq hθ hB hB' h₀
    hBp hBp' hd₀
  have hlow : ∀ t, e t = 1 - 6 * chartEps → ∀ (i : ((bareSketch A f).precomp e he).IsCut t)
      (j : ((exitSketch A f).precomp e he).IsCut t),
      (((bareSketch A f).precomp e he).row t i).pts =
        (((exitSketch A f).precomp e he).row t j).pts := by
    intro t ht i j
    rw [GraphSketch.row_precomp _ ht i (isCut_bareSketch A f (Or.inl rfl)),
      GraphSketch.row_precomp _ ht j (isCut_exitSketch A f (by simp [exitLevels]))]
    exact (row_exitSketch_low A f).symm
  have hhigh : ∀ t, e t = 11 / 2 → ∀ (i : ((bareSketch A f).precomp e he).IsCut t)
      (j : ((exitSketch A f).precomp e he).IsCut t),
      (((bareSketch A f).precomp e he).row t i).pts =
        (((exitSketch A f).precomp e he).row t j).pts := by
    intro t ht i j
    rw [GraphSketch.row_precomp _ ht i (isCut_bareSketch A f (Or.inr rfl)),
      GraphSketch.row_precomp _ ht j (isCut_exitSketch A f (by simp [exitLevels]))]
    exact (row_exitSketch_high A f).symm
  obtain ⟨p₁, q₁, hv₁⟩ := (readsAs_exitSketch A hθ f hr e he ha hb).presentedVal_eq hθ hB hB' h₁
    (hBp.trans (hlow a ha _ _)) (hBp'.trans (hhigh b hb _ _)) hd₁
  rw [hv₀, hv₁]

end DefectTQFT.FRS

end
