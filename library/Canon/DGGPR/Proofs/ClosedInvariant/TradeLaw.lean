/-
The law of a surgery trade beside a projective strand.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.DGGPR.Proofs.ClosedInvariant.LabelArrow
import Canon.DGGPR.Proofs.ClosedInvariant.TradeRead
import Canon.Lyubashenko.Proofs.Bichrome.TradeCoupon

/-!
# The law of a surgery trade

Beside a projective strand there is a coupon that takes the place of surgery on a strand of a
colour whose leg is an epimorphism: between closed connected cobordisms of a trade the values
differ by `D⁻¹` and a power of `D / dm`.

## Main results

* `DGGPR.Spanning.exists_traded_coupon`: the coupon, coloured as in a graph in space.
* `DGGPR.Spanning.IsInvariantExtension.exists_trade_law`: the law.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Limits RibbonGraphB Set Function
open Canon Canon.SlicedTangle TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome
open RibbonSkein.OtherBridge (labelArrow labelColour)

noncomputable section

universe v

namespace DGGPR.Spanning

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [IsAlgClosed k] in
/-- The coupon that takes the place of a red loop beside a projective strand, as the colour of a
coupon on the row. -/
theorem exists_traded_coupon (hC : IsFiniteTensorCategory k C) (hθ : IsRibbon θ) {G : C}
    (hepi : Epi (toRightCoendLeg i G)) {p : C × Bool} (hp : Projective p.1) (Λ : 𝟙_ C ⟶ F) :
    letI := toOtherRibbonCategory θ hθ
    ∃ (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)))
      (hbox : Box C [p] [(G, false), (G, true), p]) (box : Box C [(G, true), p] [(G, true), p]),
      Same [(⟨[], .coupon hbox, []⟩ : Sl C), legS (toRightCoendLeg i) [] [p] false G]
          [pointS [] [p] Λ] ∧
        Same [(⟨[], .cup (G, false), [p]⟩ : Sl C), ⟨[(G, false)], .coupon box, []⟩]
          [(⟨[], .coupon hbox, []⟩ : Sl C)] ∧
        labelArrow (⟨[(G, true), p], [(G, true), p], box⟩ : CouponLabel C (CouponColour C)) =
          Arrow.mk
            ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).hom ≫ f ≫
              (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).inv)
      := by
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  let _ := toOtherRibbonCategory θ hθ
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : Projective (Lyubashenko.Contraction.lineObj [p]) := projective_lineObj hp
  obtain ⟨hbox, box, h1, h2⟩ := exists_tradeCoupon (j := toRightCoendLeg i) G Λ p true
  obtain ⟨f, hf⟩ := exists_labelArrow_eq (G, true) p box
  exact ⟨f, hbox, box, h1, h2, hf⟩

/-- **The law of a trade.**  Beside a projective strand some coupon takes the place of surgery on
a strand whose leg is an epimorphism: the values differ by `D⁻¹` and a power of `D / dm`. -/
theorem IsInvariantExtension.exists_trade_law (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) {G : C} (hepi : Epi (toRightCoendLeg i G))
    (p : C × Bool) (hp : Projective p.1) :
    letI := toOtherRibbonCategory θ hθ
    ∃ (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))) (c δ : k),
      ∀ (V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
        (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
        (ψ : V.toBordismB.carrier → W.toBordismB.carrier)
        (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier) (U : Set (ℝ × ℝ × ℝ))
        (graph rest : BordismFigure C V.toBordismB.carrier),
      IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
        graph rest →
      (∀ u ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, u) ∈ coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, u) ∉ coreCircle (τ 0)) →
      V.IsAdmissible → W.IsAdmissible →
      ConnectedSpace V.toBordismB.carrier → ConnectedSpace W.toBordismB.carrier →
      ∃ (Z₀ : Type) (_ : TopologicalSpace Z₀) (e : Z₀ → V.toBordismB.carrier)
        (θ₀ : Fin 1 → Circle × ℂ → Z₀) (hθ₀ : IsEmbeddedTubeFamily θ₀) (n : ℕ)
        (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ),
        Continuous e ∧ Injective e ∧ (∀ j q, e (θ₀ j q) = τ j q) ∧ A.IsSymm ∧
        (∀ u, hθ₀.values u ∈ linkingRelation A) ∧
        Z W = c * δ ^ (W.weight - V.weight -
          (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁)) * Z V := by
  obtain ⟨f, hbox, box, hh, hf, harrow⟩ := exists_traded_coupon hC hθ hepi hp Λ
  refine ⟨f, D⁻¹, D / dm, fun V W τ σ ψ χ U graph rest h hleft hVa hWa hVc _ => ?_⟩
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨M, fV, hV⟩ := exists_closedModel V.toBordismB
  have read := hZ.reading_of_trade hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht hp hh hf harrow h
    hleft hVa M fV hV
  obtain ⟨hθ₀, l, A, hA, hvals, hval⟩ := hZ.eq_mul_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm
    hd hD ht h hWa M fV hV read
  exact ⟨M.carrier, inferInstance, fV.symm, fun j => fV ∘ τ j, hθ₀, l, A, fV.symm.continuous,
    fV.symm.injective, fun j q => fV.symm_apply_apply _, hA, hvals, hval⟩

end DGGPR.Spanning

end
