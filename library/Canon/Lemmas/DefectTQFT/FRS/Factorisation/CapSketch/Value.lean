/-
The value of the sketch of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Crossing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Algebra

/-!
# The value of a cap

The windows of the sketch of a cap compose to the algebra of the pieces of a cap, so for a
morphism of right modules the sketch reads as the field with the unit in the middle.

## Main results

* `DefectTQFT.FRS.readsAs_capSketch`: the value, over any rescaled heights.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {U V : C}

section slabHom

variable (f : (U ⊗ A) ⊗ V ⟶ A)

/-- The window of the pair. -/
theorem slabHom_capPair :
    (capSketch A f).slabHom .pair CapCoupon.pair.passing.1 CapCoupon.pair.passing.2 =
      (U ◁ V ◁ ((λ_ _).inv ≫ copairing A ▷ 𝟙_ C ≫ (α_ A A _).hom) :
        U ⊗ (V ⊗ 𝟙_ C) ⟶ U ⊗ (V ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) := by
  show U ◁ V ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ copairing A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (A ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom))) = _
  rw [(tensorListIso_small A A).2.2.1]
  monoidal

/-- The window of the field. -/
theorem slabHom_capField :
    (capSketch A f).slabHom .field CapCoupon.field.passing.1 CapCoupon.field.passing.2 =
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
theorem slabHom_capFan :
    (capSketch A f).slabHom .fan CapCoupon.fan.passing.1 CapCoupon.fan.passing.2 =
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
theorem slabHom_capEdgeLeft :
    (capSketch A f).slabHom .edgeLeft CapCoupon.edgeLeft.passing.1
        CapCoupon.edgeLeft.passing.2 =
      ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) ⟶ A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) := by
  show (A ◁ (A ◁ (λ_ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv ≫
      (α_ A (𝟙_ C) (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

/-- The window of the right edge. -/
theorem slabHom_capEdgeRight :
    (capSketch A f).slabHom .edgeRight CapCoupon.edgeRight.passing.1
        CapCoupon.edgeRight.passing.2 =
      (A ◁ ((α_ A A _).inv ≫ pairing A ▷ 𝟙_ C ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ 𝟙_ C)) ⟶ A ⊗ 𝟙_ C) := by
  show A ◁ ((A ◁ (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      𝟙_ C ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

end slabHom

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The sketch of a cap reads as the field with the unit in the middle.** -/
theorem readsAs_capSketch (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    (capSketch A f).ReadsAs hθ (1 / 4) 7 (w := [(U, true), (V, true)]) (w' := [(A, true)])
      (U ◁ (ρ_ V).hom ≫ bareField A f ≫ (ρ_ A).inv : U ⊗ (V ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C) := by
  set S := capSketch A f
  have key : ∀ c : CapCoupon, S.ReadsAs hθ c.window.1 c.window.2
      (S.slabHom c c.passing.1 c.passing.2) := fun c =>
    GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_capSketch A f c)
      (isWindow_capSketch A f c.window_mem.1 c.window_mem.2.1 c.window_mem.2.2)
  have win : ∀ q ∈ capLevels, 1 / 4 < q → S.IsWindow (1 / 4) q := fun q hq hlt =>
    isWindow_capSketch A f (by simp [capLevels]) hq hlt
  have h1 : S.ReadsAs hθ (1 / 4) (7 / 4) _ := key .pair
  have h2 := h1.comp hθ (readsAs_capCrossing A hθ f)
    (win (11 / 4) (by simp [capLevels]) (by norm_num))
  have h3 := h2.comp hθ (key .field) (win (9 / 2) (by simp [capLevels]) (by norm_num))
  have h4 := h3.comp hθ (key .fan) (win (53 / 10) (by simp [capLevels]) (by norm_num))
  have h5 := h4.comp hθ (key .edgeLeft) (win (57 / 10) (by simp [capLevels]) (by norm_num))
  have h6 : S.ReadsAs hθ (1 / 4) 7 _ :=
    h5.comp hθ (key .edgeRight) (win 7 (by simp [capLevels]) (by norm_num))
  refine cast (congrArg (fun φ => S.ReadsAs hθ (1 / 4) 7 φ) ?_) h6
  show ((((((capSketch A f).slabHom .pair CapCoupon.pair.passing.1 CapCoupon.pair.passing.2 ≫
      (U ◁ ((α_ V A _).inv ≫ (β_ A V).inv ▷ (A ⊗ 𝟙_ C) ≫ (α_ A V _).hom) :
        U ⊗ (V ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ⟶ U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C))))) ≫
    (capSketch A f).slabHom .field CapCoupon.field.passing.1 CapCoupon.field.passing.2) ≫
    (capSketch A f).slabHom .fan CapCoupon.fan.passing.1 CapCoupon.fan.passing.2) ≫
    (capSketch A f).slabHom .edgeLeft CapCoupon.edgeLeft.passing.1
      CapCoupon.edgeLeft.passing.2) ≫
    (capSketch A f).slabHom .edgeRight CapCoupon.edgeRight.passing.1
      CapCoupon.edgeRight.passing.2) = _
  rw [slabHom_capPair, slabHom_capField, slabHom_capFan, slabHom_capEdgeLeft,
    slabHom_capEdgeRight]
  calc _ = U ◁ (ρ_ V).hom ≫ ((𝟙 (U ⊗ V) : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ V ◁ copairing A ⊗≫
        U ◁ (β_ A V).inv ▷ A ⊗≫ ((α_ U A V).inv ≫ f) ▷ A ⊗≫ A ◁ vertexMorphism A ▷ A ⊗≫
        edgeMorphism A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ edgeMorphism A ⊗≫ 𝟙 A) ≫ (ρ_ A).inv := by
        rw [show vertexMorphism A = tripod A from rfl, show edgeMorphism A = pairing A from rfl]
        monoidal
    _ = _ := by rw [capFragment_eq hμΔ f hr]

end DefectTQFT.FRS

end
