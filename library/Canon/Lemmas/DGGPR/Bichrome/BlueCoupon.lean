import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# Blue graphs with one coupon

A coupon on a closed blue strand has the modified trace of its endomorphism as a value.

## Main results

* `DGGPR.exists_isGraphValueAt_blue`
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- A coupon `f` on a closed blue strand of a projective colour has the value `t(f)`. -/
theorem exists_isGraphValueAt_blue [Nontrivial C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V) (f : V ⟶ V) :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      (∀ r, ∃ W, G.colouring.ribbon r = BichromeColour.blue W) ∧
        IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ f) := by
  let T : RibbonDiagramB C (.of (V, true)) (.of (V, true)) := .coupon _ _ f
  obtain ⟨G₀, hG₀⟩ := ((RibbonDiagramB.isDrawn_id _).comp T.isDrawn).closure
  let κ : Fin 0 → Fin G₀.graph.ribbons := Fin.elim0
  have hκ : ∀ j, G₀.graph.annular (κ j) = true := fun j => j.elim0
  have hr : ∀ r, r ∉ Set.range κ := fun r ⟨j, _⟩ => j.elim0
  refine ⟨redAlong G₀ hκ, fun r => ⟨_, (if_neg (hr r) : redColour _ κ r = _)⟩,
    (isGraphValueAt_iff_isCutValueAt (fun j => j.elim0) hκ (isRedAlong_redAlong G₀ hκ)
      (isBichrome_redAlong i G₀ hκ) V _).2 ⟨1, ht, hΛ, hV, fun _ => T, (λ_ V).hom ≫ f,
        fun X => ⟨G₀, (Diagram.isRecolouring_zero_iff G₀ G₀ _ X).2 rfl, G₀, hG₀, .refl G₀⟩,
        fun X => Iso.inv_hom_id_assoc (λ_ V) _, ?_⟩⟩
  show t ⟨V, hV⟩ ((λ_ V).inv ≫ (𝟙 (𝟙_ C) ▷ V) ≫ (λ_ V).hom ≫ f) = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact congrArg _ (Iso.inv_hom_id_assoc (λ_ V) _)

end DGGPR
