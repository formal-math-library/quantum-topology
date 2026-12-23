/-
The value of the sketch of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Crossings
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Ring
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Algebra

/-!
# The value of the sketch of the ring

The eight windows of the sketch compose to the ring about the line of `V'`, brought over the line
of `V`.

## Main results

* `DefectTQFT.FRS.readsAs_ringSketch`: the value between the levels `-1` and `259 / 16`.
-/

open CategoryTheory MonoidalCategory ComonObj RibbonGraphB
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] (V V' : C)

section slabHom

/-- The window of the lower vertex. -/
theorem slabHom_ringLowFan :
    (ringSketch A V V').slabHom .lowFan RingCoupon.lowFan.passing.1 RingCoupon.lowFan.passing.2 =
      (V ◁ ((λ_ _).inv ≫ tripod A ▷ (V' ⊗ 𝟙_ C) ≫ (α_ A (A ⊗ A) _).hom ≫
          A ◁ (α_ A A _).hom) :
        V ⊗ (V' ⊗ 𝟙_ C) ⟶ V ⊗ (A ⊗ (A ⊗ (A ⊗ (V' ⊗ 𝟙_ C))))) := by
  show V ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ fan A 2 ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ (V' ⊗ 𝟙_ C) ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (V' ⊗ 𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (V' ⊗ 𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (V' ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (V' ⊗ 𝟙_ C)).hom)))) = _
  rw [tensorListIso_three, fan_two]
  monoidal

/-- The window of the upper vertex. -/
theorem slabHom_ringUpFan :
    (ringSketch A V V').slabHom .upFan RingCoupon.upFan.passing.1 RingCoupon.upFan.passing.2 =
      (V ◁ A ◁ V' ◁ A ◁ ((λ_ _).inv ≫ tripod A ▷ (A ⊗ 𝟙_ C) ≫ (α_ A (A ⊗ A) _).hom ≫
          A ◁ (α_ A A _).hom) :
        V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) ⟶
          V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))))) := by
  show V ◁ A ◁ V' ◁ A ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ fan A 2 ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ (A ⊗ 𝟙_ C) ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (A ⊗ 𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom)))) = _
  rw [tensorListIso_three, fan_two]
  monoidal

/-- The window of the left edge. -/
theorem slabHom_ringEdgeLeft :
    (ringSketch A V V').slabHom .edgeLeft RingCoupon.edgeLeft.passing.1
        RingCoupon.edgeLeft.passing.2 =
      (V ◁ A ◁ V' ◁ ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom) :
        V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))))) ⟶
          V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))) := by
  show V ◁ A ◁ V' ◁ ((A ◁ (A ◁ (λ_ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv ≫
      (α_ A (𝟙_ C) (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

/-- The window of the right edge. -/
theorem slabHom_ringEdgeRight :
    (ringSketch A V V').slabHom .edgeRight RingCoupon.edgeRight.passing.1
        RingCoupon.edgeRight.passing.2 =
      (V ◁ A ◁ V' ◁ A ◁ ((α_ A A _).inv ≫ pairing A ▷ 𝟙_ C ≫ (λ_ _).hom) :
        V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) ⟶ V ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) := by
  show V ◁ A ◁ V' ◁ A ◁ ((A ◁ (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      𝟙_ C ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

end slabHom

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The sketch of the ring reads as the ring, brought over the line of `V`.** -/
theorem readsAs_ringSketch :
    (ringSketch A V V').ReadsAs hθ (-1) (259 / 16) (w := [(V, true), (V', true)])
      (w' := [(A, true), (V, true), (V', true), (A, true)])
      (V ◁ ((ρ_ V').hom ≫ ringStrand A V') ≫ (α_ V A (V' ⊗ A)).inv ≫
          (β_ A V).inv ▷ (V' ⊗ A) ≫ (α_ A V (V' ⊗ A)).hom ≫ A ◁ V ◁ V' ◁ (ρ_ A).inv :
        V ⊗ (V' ⊗ 𝟙_ C) ⟶ A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) := by
  set S := ringSketch A V V'
  have key : ∀ c : RingCoupon, S.ReadsAs hθ c.window.1 c.window.2
      (S.slabHom c c.passing.1 c.passing.2) := fun c =>
    GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_ringSketch A V V' c)
      (isWindow_ringSketch A V V' c.window_mem.1 c.window_mem.2.1 c.window_mem.2.2)
  have win : ∀ q ∈ ringLevels, -1 < q → S.IsWindow (-1) q := fun q hq hlt =>
    isWindow_ringSketch A V V' (by simp [ringLevels]) hq hlt
  have h1 : S.ReadsAs hθ (-1) 3 _ := key .lowFan
  have h2 := h1.comp hθ (readsAs_rightOverCore A V V' hθ)
    (win 5 (by simp [ringLevels]) (by norm_num))
  have h3 := h2.comp hθ (readsAs_middleOverLeft A V V' hθ)
    (win 7 (by simp [ringLevels]) (by norm_num))
  have h4 := h3.comp hθ (readsAs_coreOverLeft A V V' hθ)
    (win 9 (by simp [ringLevels]) (by norm_num))
  have h5 := h4.comp hθ (key .upFan) (win (21 / 2) (by simp [ringLevels]) (by norm_num))
  have h6 := h5.comp hθ (key .edgeLeft) (win 12 (by simp [ringLevels]) (by norm_num))
  have h7 := h6.comp hθ (key .edgeRight) (win (27 / 2) (by simp [ringLevels]) (by norm_num))
  have h8 : S.ReadsAs hθ (-1) (259 / 16) _ := h7.comp hθ (readsAs_middleOverLine A V V' hθ)
    (win (259 / 16) (by simp [ringLevels]) (by norm_num))
  refine cast (congrArg (fun φ => S.ReadsAs hθ (-1) (259 / 16) φ) ?_) h8
  show (((((((ringSketch A V V').slabHom .lowFan RingCoupon.lowFan.passing.1
      RingCoupon.lowFan.passing.2 ≫
    (V ◁ A ◁ A ◁ ((α_ A V' _).inv ≫ (β_ A V').hom ▷ 𝟙_ C ≫ (α_ V' A _).hom) :
      V ⊗ (A ⊗ (A ⊗ (A ⊗ (V' ⊗ 𝟙_ C)))) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))))) ≫
    (V ◁ ((α_ A A _).inv ≫ (β_ A A).inv ▷ (V' ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ A A _).hom) :
      V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))))) ≫
    (V ◁ A ◁ ((α_ A V' _).inv ≫ (β_ V' A).inv ▷ (A ⊗ 𝟙_ C) ≫ (α_ V' A _).hom) :
      V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) ⟶ V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))) ≫
    (ringSketch A V V').slabHom .upFan RingCoupon.upFan.passing.1 RingCoupon.upFan.passing.2) ≫
    (ringSketch A V V').slabHom .edgeLeft RingCoupon.edgeLeft.passing.1
      RingCoupon.edgeLeft.passing.2) ≫
    (ringSketch A V V').slabHom .edgeRight RingCoupon.edgeRight.passing.1
      RingCoupon.edgeRight.passing.2) ≫
    ((α_ V A _).inv ≫ (β_ A V).inv ▷ (V' ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ A V _).hom :
      V ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) = _
  rw [slabHom_ringLowFan, slabHom_ringUpFan, slabHom_ringEdgeLeft, slabHom_ringEdgeRight]
  rw [ringStrand, show tripod A = copairing A ≫ A ◁ Δ[A] from rfl]
  calc _ = (𝟙 _ : V ⊗ (V' ⊗ 𝟙_ C) ⟶ _) ⊗≫ V ◁ ((copairing A ≫ A ◁ Δ[A]) ▷ V' ⊗≫
        (A ⊗ A) ◁ (β_ A V').hom ⊗≫
        (β_ A A).inv ▷ (V' ⊗ A) ⊗≫ A ◁ ((β_ V' A).inv ▷ A ⊗≫ V' ◁
        (A ◁ vertexMorphism A ▷ A ⊗≫ edgeMorphism A ▷ (A ⊗ A ⊗ A) ⊗≫
          A ◁ edgeMorphism A ⊗≫ 𝟙 A))) ⊗≫ (β_ A V).inv ▷ (V' ⊗ A) ⊗≫
        𝟙 (A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) := by
        rw [show edgeMorphism A = pairing A from rfl,
          show vertexMorphism A = copairing A ≫ A ◁ Δ[A] from rfl]
        monoidal
    _ = _ := by
        rw [whiskerLeft_vertex_pairings]
        monoidal

end DefectTQFT.FRS

end
