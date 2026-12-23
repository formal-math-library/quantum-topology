/-
The Kirby colour as the coupon of a trade.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyLoop
import Canon.Lyubashenko.Proofs.Bichrome.TradeCoupon

/-!
# The Kirby colour as the coupon of a trade

If an object has the colours `S a` as retracts, its endomorphism `∑ d a • (π a ≫ ι a)`, beside any
strand, bends to an element that goes to the combination of arcs and legs with the weights `d a`:
it is a coupon that takes the place of surgery along a strand of that object.

## Main results

* `DefectTQFT.RT.exists_kirbyBox`: the bent element and the coupon.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko.Contraction
open RibbonSkein.OtherBridge (labelArrow)

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {F : C}

/-- The left minimum beside a strand, bent with a morphism on its second strand and closed by the
leg. -/
theorem evalPath_cup_coupon_leg (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (G : C) (p : TangleEnd C)
    (g : G ⟶ G)
    (h : IsPath [p] [(⟨[], .cup (G, false), [p]⟩ : Sl C),
      ⟨[(G, false)], .coupon (show Box C [(G, true), p] [(G, true), p] from g ▷ lineObj [p]), []⟩,
      legS j [] [p] false G] [(F, true), p]) :
    evalPath id boxMap _ h =
      (λ_ (lineObj [p])).inv ≫ (leftCoevaluation G ≫ (Gᘁ : C) ◁ g ≫ j G) ▷ lineObj [p] := by
  change 𝟙 (endsObject id [p]) ≫ Slice.eval id boxMap ⟨[], .cup (G, false), [p]⟩ ≫
      𝟙 (endsObject id [(G, false), (G, true), p]) ≫
      Slice.eval id boxMap
        ⟨[(G, false)],
          .coupon (show Box C [(G, true), p] [(G, true), p] from g ▷ lineObj [p]), []⟩ ≫
      𝟙 (endsObject id [(G, false), (G, true), p]) ≫
      Slice.eval id boxMap (legS j [] [p] false G) ≫ 𝟙 (endsObject id [(F, true), p]) = _
  simp only [legS, legBox, boxMap, Slice.eval, padEnds, Generator.eval, cupMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    Canon.tensorList_cons, Canon.tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, pairIso,
    pairLine]
  dsimp [endObject, TangleEnd.flip, signedObject]
  simp only [whiskerLeftIso_hom]
  generalize (bif p.2 then p.1 else (p.1ᘁ : C)) = P
  monoidal

end DefectTQFT.RT

namespace DefectTQFT.RT

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

omit [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The little arc is the left coevaluation of the ribbon category. -/
theorem arcMorphism_eq_leftCoevaluation (hθ : TensorCat.IsRibbon θ) (X : C) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    arcMorphism θ X = leftCoevaluation X := by
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  rw [leftCoevaluation_eq, arcMorphism_eq]
  show (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ θ.inv.app X = _
  exact Category.assoc _ _ _

/-- **The coupon of the Kirby colour.**  Beside any strand the endomorphism
`∑ d a • (π a ≫ ι a)` of an object with retracts `S a` bends to an element that goes to the
combination of the arcs and legs of the `S a` with the weights `d a`. -/
theorem exists_kirbyBox (hθ : TensorCat.IsRibbon θ) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {A : Type*} [Fintype A] (S : A → C) (d : A → k) {G : C} (π : ∀ a, G ⟶ S a)
    (ι : ∀ a, S a ⟶ G) (hιπ : ∀ a, ι a ≫ π a = 𝟙 _) (p : C × Bool) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∃ (hbox : Box C [p] [(G, false), (G, true), p]) (box : Box C [(G, true), p] [(G, true), p]),
      Same [(⟨[], .coupon hbox, []⟩ : Sl C),
          legS (TensorCat.toRightCoendLeg i) [] [p] false G]
        [pointS [] [p] (kirbyPoint θ i S d)] ∧
      Same [(⟨[], .cup (G, false), [p]⟩ : Sl C), ⟨[(G, false)], .coupon box, []⟩]
        [(⟨[], .coupon hbox, []⟩ : Sl C)] ∧
      labelArrow (⟨[(G, true), p], [(G, true), p], box⟩ : CouponLabel C (CouponColour C)) =
        Arrow.mk
          ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).hom ≫
            ((∑ a, d a • (π a ≫ ι a)) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj p)) ≫
            (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).inv) := by
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  set g := ∑ a, d a • (π a ≫ ι a) with hg
  let box : Box C [(G, true), p] [(G, true), p] := g ▷ Lyubashenko.Contraction.lineObj [p]
  have pc : IsPath [p] [(⟨[], .cup (G, false), [p]⟩ : Sl C), ⟨[(G, false)], .coupon box, []⟩]
      [(G, false), (G, true), p] := ⟨rfl, rfl, rfl⟩
  let hbox : Box C [p] [(G, false), (G, true), p] := evalPath id boxMap _ pc
  refine ⟨hbox, box, ?_, ?_, ?_⟩
  · have ph : IsPath [p] [(⟨[], .coupon hbox, []⟩ : Sl C)] [(G, false), (G, true), p] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have pl : IsPath [(G, false), (G, true), p] [legS (TensorCat.toRightCoendLeg i) [] [p] false G]
        [(F, true), p] := ⟨rfl, rfl⟩
    have pt : IsPath [p] [pointS [] [p] (kirbyPoint θ i S d)] [(F, true), p] := ⟨rfl, rfl⟩
    refine ⟨[p], [(F, true), p], ph.append pl, pt, ?_⟩
    refine (evalPath_append id boxMap ph pl (ph.append pl)).trans ?_
    rw [Lyubashenko.Bichrome.evalPath_coupon hbox ph]
    refine (evalPath_append id boxMap pc pl (pc.append pl)).symm.trans ?_
    refine (evalPath_cup_coupon_leg (TensorCat.toRightCoendLeg i) G p g (pc.append pl)).trans ?_
    have key : leftCoevaluation G ≫ (Gᘁ : C) ◁ g ≫ TensorCat.toRightCoendLeg i G =
        kirbyPoint θ i S d := by
      simp only [hg, kirbyPoint, arcMorphism_eq_leftCoevaluation hθ, whiskerLeft_sum,
        MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum,
        Linear.smul_comp, Linear.comp_smul, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      refine Finset.sum_congr rfl fun a _ => congrArg (d a • ·) ?_
      have hd := (TensorCat.isRightDualCoend_toRightCoendLeg hF).dinatural
      rw [← hd (ι a), whisker_exchange_assoc, ← reassoc_of% (leftCoevaluation_naturality (ι a)),
        ← MonoidalCategory.whiskerLeft_comp_assoc, hιπ, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    rw [key]
    change _ = 𝟙 (endsObject id [p]) ≫ Slice.eval id boxMap (pointS [] [p] (kirbyPoint θ i S d)) ≫
      𝟙 (endsObject id [(F, true), p])
    simp only [pointS, boxMap, Slice.eval, padEnds, Generator.eval,
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
      Canon.tensorList_cons, Canon.tensorList_nil, tensorListAppendIso_cons,
      tensorListAppendIso_nil, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip, signedObject]
    generalize (bif p.2 then p.1 else (p.1ᘁ : C)) = P
    monoidal
  · have ph : IsPath [p] [(⟨[], .coupon hbox, []⟩ : Sl C)] [(G, false), (G, true), p] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    exact ⟨_, _, pc, ph, (Lyubashenko.Bichrome.evalPath_coupon hbox ph).symm⟩
  · refine congrArg Arrow.mk ?_
    obtain ⟨P, b⟩ := p
    cases b
    all_goals
      show ((Iso.refl _ ⊗ᵢ (Iso.refl _ ≪≫ (ρ_ _).symm)).hom ≫ g ▷ (_ ⊗ 𝟙_ C) ≫
          (Iso.refl _ ⊗ᵢ (Iso.refl _ ≪≫ (ρ_ _).symm)).inv) =
        (Iso.refl _ ≪≫ (Iso.refl _ ⊗ᵢ Iso.refl _)).hom ≫ (g ⊗ₘ 𝟙 _) ≫
          (Iso.refl _ ≪≫ (Iso.refl _ ⊗ᵢ Iso.refl _)).inv
      simp [tensorHom_id]

end DefectTQFT.RT

end
