/-
The colours of the two coupons of a modification under a ribbon functor.
-/
import Canon.Bridge.Proofs.CGP.Picture.ShownLabel
import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.Manifold.RibbonGraphCover
import Canon.RibbonDiagram.Figure

/-!
# The colours of a modification

The two morphisms of a modification colour two coupons whose translations along a ribbon functor
compose to the identity.  The labels of a drawing translated along the functor are the translated
labels of its colours, and a substitution of colours substitutes what a graph covers.

## Main results

* `CGP.Bridge.RibbonTransfer.exists_bigonColours`: the two coupons.
* `CGP.Bridge.RibbonTransfer.labelling_eq_mapColours`: the translated labels.
* `CGP.ModelBox.strandsAlong_substitute`, `CGP.ModelBox.couponsAlong_substitute`.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace CGP.Bridge.RibbonTransfer

open Canon Canon.SlicedTangle
open RibbonSkein.OtherBridge (lineObjIso lineObj_eq lineObjIso_hom labelColour labelArrow)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided] (D : RibbonTransfer Φ)

/-- Translation takes mutually inverse colours on one side to mutually inverse colours. -/
theorem translateCoupon_comp_eq_id {s t : List (TangleEnd C)} {k : CouponColour C s t}
    {l : CouponColour C t s} (h : k ≫ l = 𝟙 _) :
    D.translateCoupon k ≫ D.translateCoupon l = 𝟙 _ := by
  simp [translateCoupon, mapCoupon, ← Functor.map_comp_assoc, h]

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
/-- A colour rebracketed and back. -/
private theorem conj_conj {A A' P Q X Y : C} (r₁ : A ≅ P) (l₁ : A ≅ X) (r₂ : A' ≅ Q)
    (l₂ : A' ≅ Y) (f : P ⟶ Q) : l₁.hom ≫ ((r₁.symm ≪≫ l₁).inv ≫ f ≫ (r₂.symm ≪≫ l₂).hom) ≫ l₂.inv =
      r₁.hom ≫ f ≫ r₂.inv := by
  simp

/-- **The two coupons of a modification.** -/
theorem exists_bigonColours {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P) (h : f ≫ g = 𝟙 P) :
    ∃ (k : CouponColour C [(P, true)] [(V, true), (W, true)])
      (l : CouponColour C [(V, true), (W, true)] [(P, true)]),
      k ≫ l = 𝟙 _ ∧ D.translateCoupon k ≫ D.translateCoupon l = 𝟙 _ ∧
      labelArrow (CouponLabel.mk _ _ k) = Arrow.mk
        ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
          (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
            (FreeMonoidalCategory.of (W, true)))).inv) ∧
      labelArrow (CouponLabel.mk _ _ l) = Arrow.mk ((RibbonDiagramB.rowIso
        ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))).hom ≫
          g ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).inv) := by
  let eP : P ≅ endsObject (id : C → C) [(P, true)] :=
    (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).symm ≪≫ lineObjIso [(P, true)]
  let eVW : V ⊗ W ≅ endsObject (id : C → C) [(V, true), (W, true)] :=
    (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
      (FreeMonoidalCategory.of (W, true)))).symm ≪≫ lineObjIso [(V, true), (W, true)]
  have hkl : (eP.inv ≫ f ≫ eVW.hom) ≫ eVW.inv ≫ g ≫ eP.hom = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.inv_hom_id]
  refine ⟨eP.inv ≫ f ≫ eVW.hom, eVW.inv ≫ g ≫ eP.hom, hkl,
    D.translateCoupon_comp_eq_id hkl, congrArg Arrow.mk ?_, congrArg Arrow.mk ?_⟩
  · exact conj_conj _ (lineObjIso [(P, true)]) _ (lineObjIso [(V, true), (W, true)]) f
  · exact conj_conj _ (lineObjIso [(V, true), (W, true)]) _ (lineObjIso [(P, true)]) g

/-- **The labels of a colouring, translated, are the translations of its labels.** -/
theorem labelling_eq_mapColours {A B : RibbonGraphB.Boundary C} (Δ : RibbonGraphB.Diagram A B)
    (c : Fin Δ.graph.coupons) :
    (D.labelling Δ.colouring).lab c =
      (Δ.colourLabelling.lab c).mapColours Φ.obj D.translateCoupon := by
  refine congrArg (fun f : CouponColour C (Δ.ends c false) (Δ.ends c true) =>
    (⟨_, _, D.translateCoupon f⟩ : Canon.CouponLabel C' (CouponColour C'))) ?_
  show _ = RibbonGraphB.Diagram.endsColour Δ c
  have h : ∀ s : List (TangleEnd C), (lineObjIso s).inv =
      (RibbonGraphB.endsTensorIso s).inv ≫ eqToHom (lineObj_eq s).symm := fun s => by
    rw [Iso.inv_ext (f := lineObjIso s)]
    simp [lineObjIso_hom]
  rw [RibbonGraphB.Diagram.endsColour, lineObjIso_hom, h]
  simp
  rfl

end CGP.Bridge.RibbonTransfer

namespace CGP.ModelBox

variable {κ κ' : Type*} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type*}
  {Coupon' : List (Canon.TangleEnd κ') → List (Canon.TangleEnd κ') → Type*} {f : κ → κ'}
  {g : ∀ {s t : List (Canon.TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id))}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A substitution of colours substitutes what a graph covers. -/
theorem strandsAlong_substitute (G : Canon.ClosedEmbeddedRibbonGraph κ Coupon I M) (U : Set M) :
    (G.substitute f g).1.strandsAlong I id U =
      Prod.map f id '' G.1.strandsAlong I id U := by
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    rcases e with i | i
    · exact ⟨_, ⟨Sum.inl i, t, ht, hU, rfl⟩, rfl⟩
    · exact ⟨_, ⟨Sum.inr i, t, ht, hU, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, t, ht, hU, rfl⟩, rfl⟩
    rcases e with i | i
    · exact ⟨Sum.inl i, t, ht, hU, rfl⟩
    · exact ⟨Sum.inr i, t, ht, hU, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A substitution of colours substitutes the labels of the coupons. -/
theorem couponsAlong_substitute (G : Canon.ClosedEmbeddedRibbonGraph κ Coupon I M) :
    (G.substitute f g).1.couponsAlong id =
      Prod.map (Canon.CouponLabel.mapColours f g) id '' G.1.couponsAlong id := by
  rw [Canon.EmbeddedRibbonGraph.couponsAlong, Canon.EmbeddedRibbonGraph.couponsAlong,
    ← Set.range_comp]
  rfl

end CGP.ModelBox

end
