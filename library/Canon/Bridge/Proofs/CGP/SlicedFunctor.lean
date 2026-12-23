import Canon.Bridge.Proofs.CGP.SlicedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours

/-!
# Sliced diagrams under a ribbon functor

A braided functor that keeps the twist and the duals carries the evaluation of a sliced diagram to
the evaluation of the diagram with translated colours and coupons.

## Main definitions and results

* `CGP.Bridge.RibbonTransfer`: a braided functor that keeps twist and duals.
* `CGP.Bridge.RibbonTransfer.mapDiagram`: the translated diagram.
* `CGP.Bridge.RibbonTransfer.endsIso_hom_comp_evalPath`: evaluation commutes with translation.
* `CGP.Bridge.RibbonTransfer.isRenormalizedValue_mapDiagram`: so do renormalised values.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory

noncomputable section

namespace CGP.Bridge

open Canon Canon.SlicedTangle
open Functor.OplaxMonoidal (δ η)
open Canon.RenormalizedInvariant (couponColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']

/-- A braided functor of ribbon categories that keeps the twist, with an identification of the
image of a dual with the dual of the image under which the pairings correspond. -/
structure RibbonTransfer (Φ : C ⥤ C') [Φ.Braided] where
  /-- The image of a dual is the dual of the image. -/
  dual (X : C) : Φ.obj Xᘁ ≅ (Φ.obj X)ᘁ
  map_coevaluation (X : C) : Φ.map (η_ X Xᘁ) ≫ δ Φ X Xᘁ ≫ Φ.obj X ◁ (dual X).hom =
    η Φ ≫ η_ (Φ.obj X) (Φ.obj X)ᘁ
  map_evaluation (X : C) : Φ.map (ε_ X Xᘁ) ≫ η Φ =
    δ Φ Xᘁ X ≫ (dual X).hom ▷ Φ.obj X ≫ ε_ (Φ.obj X) (Φ.obj X)ᘁ
  map_twist (X : C) : Φ.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (Φ.obj X)).hom

namespace RibbonTransfer

variable {Φ : C ⥤ C'} [Φ.Braided] (D : RibbonTransfer Φ)

/-- The image of the object of an end. -/
def endIso : ∀ a : TangleEnd C, Φ.obj (endObject id a) ≅ endObject Φ.obj a
  | (_, true) => Iso.refl _
  | (X, false) => D.dual X

/-- The image of the object of a line. -/
def endsIso : ∀ s : List (TangleEnd C), Φ.obj (endsObject id s) ≅ endsObject Φ.obj s
  | [] => (Functor.Monoidal.εIso Φ).symm
  | a :: s => (Functor.Monoidal.μIso Φ _ _).symm ≪≫ (D.endIso a ⊗ᵢ endsIso s)

/-- The identifications respect the rebracketing of a concatenation. -/
theorem map_appendIso (r : List (TangleEnd C)) : ∀ s : List (TangleEnd C),
    Φ.map (tensorListAppendIso (endObject id) s r).hom ≫ δ Φ (endsObject id s) (endsObject id r) ≫
        ((D.endsIso s).hom ⊗ₘ (D.endsIso r).hom) =
      (D.endsIso (s ++ r)).hom ≫ (tensorListAppendIso (endObject Φ.obj) s r).hom
  | [] => by
    show Φ.map (λ_ (endsObject id r)).inv ≫ δ Φ (𝟙_ C) (endsObject id r) ≫
      (η Φ ⊗ₘ (D.endsIso r).hom) = (D.endsIso r).hom ≫ (λ_ (endsObject Φ.obj r)).inv
    exact RibbonDiagramB.OtherBridge.map_inv_comp_eq Φ (λ_ _) (λ_ _) _ _
      (RibbonDiagramB.OtherBridge.map_leftUnitor_comp_delta Φ _)
  | a :: s => by
    show Φ.map (endObject id a ◁ (tensorListAppendIso (endObject id) s r).hom ≫
        (α_ (endObject id a) (endsObject id s) (endsObject id r)).inv) ≫
          δ Φ (endObject id a ⊗ endsObject id s) (endsObject id r) ≫
        ((δ Φ (endObject id a) (endsObject id s) ≫ ((D.endIso a).hom ⊗ₘ (D.endsIso s).hom)) ⊗ₘ
          (D.endsIso r).hom) =
      (δ Φ (endObject id a) (endsObject id (s ++ r)) ≫
          ((D.endIso a).hom ⊗ₘ (D.endsIso (s ++ r)).hom)) ≫
        endObject Φ.obj a ◁ (tensorListAppendIso (endObject Φ.obj) s r).hom ≫
          (α_ (endObject Φ.obj a) (endsObject Φ.obj s) (endsObject Φ.obj r)).inv
    rw [Functor.map_comp, Category.assoc,
      RibbonDiagramB.OtherBridge.map_inv_comp_eq Φ (α_ _ _ _) (α_ _ _ _) _ _
        (RibbonDiagramB.OtherBridge.map_associator_comp_delta Φ _ _ _), ← Category.assoc]
    rw [RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _ _ _ _ _ (map_appendIso r s),
      Category.assoc]

/-- A coupon with its colour carried by the functor. -/
abbrev mapCoupon : ∀ ⦃s t : List (TangleEnd C)⦄,
    CouponColour C s t → (endsObject Φ.obj s ⟶ endsObject Φ.obj t) :=
  fun s t f => (D.endsIso s).inv ≫
    Φ.map (f : endsObject (id : C → C) s ⟶ endsObject (id : C → C) t) ≫ (D.endsIso t).hom

/-- The functor respects crossings. -/
theorem map_crossingMap (a b : TangleEnd C) (o : Bool) :
    Φ.map (crossingMap id a b o) ≫ δ Φ _ _ ≫ ((D.endIso b).hom ⊗ₘ (D.endIso a).hom) =
      (δ Φ _ _ ≫ ((D.endIso a).hom ⊗ₘ (D.endIso b).hom)) ≫ crossingMap Φ.obj a b o := by
  have hβ : ∀ x y : C, Functor.LaxMonoidal.μ Φ x y ≫ Φ.map (β_ x y).hom =
      (β_ (Φ.obj x) (Φ.obj y)).hom ≫ Functor.LaxMonoidal.μ Φ y x :=
    fun x y => (Functor.LaxBraided.braided x y)
  cases o
  · exact RibbonDiagramB.OtherBridge.map_inv_comp_eq Φ (β_ _ _) (β_ _ _) _ _
      (RibbonDiagramB.OtherBridge.map_braiding_comp_delta Φ hβ _ _)
  · exact RibbonDiagramB.OtherBridge.map_braiding_comp_delta Φ hβ _ _

/-- The functor respects minima. -/
theorem map_cupMap : ∀ a : TangleEnd C,
    Φ.map (cupMap id a) ≫ δ Φ _ _ ≫ ((D.endIso a).hom ⊗ₘ (D.endIso a.flip).hom) =
      η Φ ≫ cupMap Φ.obj a
  | (X, true) => by
    show Φ.map (η_ X Xᘁ) ≫ δ Φ X Xᘁ ≫ (𝟙 (Φ.obj X) ⊗ₘ (D.dual X).hom) = _
    rw [id_tensorHom]
    exact D.map_coevaluation X
  | (X, false) => by
    show Φ.map (η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ (RibbonCategory.twist X).hom) ≫ δ Φ Xᘁ X ≫
        ((D.dual X).hom ⊗ₘ 𝟙 (Φ.obj X)) =
      η Φ ≫ η_ (Φ.obj X) (Φ.obj X)ᘁ ≫ (β_ (Φ.obj X) (Φ.obj X)ᘁ).hom ≫
        (Φ.obj X)ᘁ ◁ (RibbonCategory.twist (Φ.obj X)).hom
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _
        (RibbonCategory.twist (Φ.obj X)).hom _ (𝟙 (Φ.obj X)) _
        (by rw [Category.comp_id, Category.id_comp, D.map_twist]), Category.assoc (δ Φ Xᘁ X),
      reassoc_of% (RibbonDiagramB.OtherBridge.map_braiding_comp_delta Φ
        (fun x y => Functor.LaxBraided.braided x y) (𝟙 (Φ.obj X)) (D.dual X).hom),
      id_tensorHom, reassoc_of% (D.map_coevaluation X)]

/-- The functor respects maxima. -/
theorem map_capMap : ∀ a : TangleEnd C,
    Φ.map (capMap id a) ≫ η Φ =
      (δ Φ _ _ ≫ ((D.endIso a).hom ⊗ₘ (D.endIso a.flip).hom)) ≫ capMap Φ.obj a
  | (X, false) => by
    show Φ.map (ε_ X Xᘁ) ≫ η Φ =
      (δ Φ Xᘁ X ≫ ((D.dual X).hom ⊗ₘ 𝟙 (Φ.obj X))) ≫ ε_ (Φ.obj X) (Φ.obj X)ᘁ
    rw [tensorHom_id, Category.assoc]
    exact D.map_evaluation X
  | (X, true) => by
    show Φ.map ((RibbonCategory.twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ≫ η Φ =
      (δ Φ X Xᘁ ≫ (𝟙 (Φ.obj X) ⊗ₘ (D.dual X).hom)) ≫
        (RibbonCategory.twist (Φ.obj X)).hom ▷ (Φ.obj X)ᘁ ≫
          (β_ (Φ.obj X) (Φ.obj X)ᘁ).hom ≫ ε_ (Φ.obj X) (Φ.obj X)ᘁ
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, D.map_evaluation,
      ← tensorHom_id (D.dual X).hom,
      reassoc_of% (RibbonDiagramB.OtherBridge.map_braiding_comp_delta Φ
        (fun x y => Functor.LaxBraided.braided x y) (𝟙 (Φ.obj X)) (D.dual X).hom),
      reassoc_of% (RibbonDiagramB.OtherBridge.map_whiskerRight_comp_delta Φ
        (RibbonCategory.twist X).hom (RibbonCategory.twist (Φ.obj X)).hom (D.dual X).hom
        (𝟙 (Φ.obj X)) (𝟙 (Φ.obj X)) (by rw [Category.comp_id, Category.id_comp, D.map_twist]))]
    simp only [Category.assoc]

/-- An elementary tangle commutes with the translation. -/
theorem map_generatorEval : ∀ g : Generator C (CouponColour C),
    Φ.map (g.eval id couponColour) ≫ (D.endsIso g.tgt).hom =
      (D.endsIso g.src).hom ≫ g.eval Φ.obj D.mapCoupon
  | .coupon box => by
    show Φ.map _ ≫ _ = (D.endsIso _).hom ≫ (D.endsIso _).inv ≫ Φ.map _ ≫ _
    rw [Iso.hom_inv_id_assoc]
    rfl
  | .crossing a b o => by
    have h₁ := RibbonDiagramB.OtherBridge.map_rightUnitor_comp_delta Φ (D.endIso b).hom
    have h₂ := RibbonDiagramB.OtherBridge.map_inv_comp_eq Φ (ρ_ _) (ρ_ _) _ _
      (RibbonDiagramB.OtherBridge.map_rightUnitor_comp_delta Φ (D.endIso a).hom)
    show Φ.map (endObject id a ◁ (ρ_ (endObject id b)).hom ≫ crossingMap id a b o ≫
        endObject id b ◁ (ρ_ (endObject id a)).inv) ≫
        δ Φ _ _ ≫ ((D.endIso b).hom ⊗ₘ (δ Φ _ (𝟙_ C) ≫ ((D.endIso a).hom ⊗ₘ η Φ))) =
      (δ Φ _ _ ≫ ((D.endIso a).hom ⊗ₘ (δ Φ _ (𝟙_ C) ≫ ((D.endIso b).hom ⊗ₘ η Φ)))) ≫ _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _ _ _ _ _ h₂, Category.assoc (δ Φ _ _),
      reassoc_of% (D.map_crossingMap a b o),
      reassoc_of% (RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _ _
        (D.endIso a).hom _ _ h₁)]
    simp only [Generator.eval]
    exact (Category.assoc _ _ _).symm
  | .cup a => by
    have h₂ := RibbonDiagramB.OtherBridge.map_inv_comp_eq Φ (ρ_ _) (ρ_ _) _ _
      (RibbonDiagramB.OtherBridge.map_rightUnitor_comp_delta Φ (D.endIso a.flip).hom)
    show Φ.map (cupMap id a ≫ endObject id a ◁ (ρ_ (endObject id a.flip)).inv) ≫
        δ Φ _ _ ≫ ((D.endIso a).hom ⊗ₘ (δ Φ _ (𝟙_ C) ≫ ((D.endIso a.flip).hom ⊗ₘ η Φ))) =
      η Φ ≫ _
    rw [Functor.map_comp, Category.assoc,
      RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _ _ _ _ _ h₂, Category.assoc (δ Φ _ _),
      reassoc_of% (D.map_cupMap a)]
    rfl
  | .cap a => by
    have h₁ := RibbonDiagramB.OtherBridge.map_rightUnitor_comp_delta Φ (D.endIso a.flip).hom
    show Φ.map (endObject id a ◁ (ρ_ (endObject id a.flip)).hom ≫ capMap id a) ≫ η Φ =
      (δ Φ _ _ ≫ ((D.endIso a).hom ⊗ₘ (δ Φ _ (𝟙_ C) ≫ ((D.endIso a.flip).hom ⊗ₘ η Φ)))) ≫ _
    rw [Functor.map_comp, Category.assoc, D.map_capMap a, Category.assoc (δ Φ _ _),
      reassoc_of% (RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _ _
        (D.endIso a).hom _ _ h₁)]
    simp only [Generator.eval]
    exact (Category.assoc _ _ _).symm

/-- Padding commutes with the translation. -/
theorem map_padEnds (r : List (TangleEnd C)) {s t : List (TangleEnd C)}
    (f : endsObject (id : C → C) s ⟶ endsObject id t)
    (f' : endsObject Φ.obj s ⟶ endsObject Φ.obj t)
    (h : Φ.map f ≫ (D.endsIso t).hom = (D.endsIso s).hom ≫ f') :
    ∀ l : List (TangleEnd C), Φ.map (padEnds id l r f) ≫ (D.endsIso (l ++ (t ++ r))).hom =
      (D.endsIso (l ++ (s ++ r))).hom ≫ padEnds Φ.obj l r f'
  | [] => by
    rw [padEnds_nil, padEnds_nil]
    have ht := RibbonDiagramB.OtherBridge.map_inv_comp_eq Φ
      (tensorListAppendIso (endObject id) t r) (tensorListAppendIso (endObject Φ.obj) t r)
      (D.endsIso (t ++ r)).hom
      (δ Φ (endsObject id t) (endsObject id r) ≫ ((D.endsIso t).hom ⊗ₘ (D.endsIso r).hom))
      (D.map_appendIso r t)
    show Φ.map (_ ≫ _ ≫ _) ≫ (D.endsIso (t ++ r)).hom = (D.endsIso (s ++ r)).hom ≫ _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ht,
      Category.assoc (δ Φ _ _),
      reassoc_of% (RibbonDiagramB.OtherBridge.map_whiskerRight_comp_delta Φ _ _
        (D.endsIso r).hom _ _ h), reassoc_of% (D.map_appendIso r s)]
  | a :: l => by
    rw [padEnds_cons, padEnds_cons]
    exact RibbonDiagramB.OtherBridge.map_whiskerLeft_comp_delta Φ _ _ (D.endIso a).hom _ _
      (map_padEnds r f f' h l)

/-- Evaluation commutes with the translation of colours by the functor. -/
theorem endsIso_hom_comp_evalPath :
    ∀ {s t : List (TangleEnd C)} {w : List (Slice C (CouponColour C))} (h : IsPath s w t),
    Φ.map (evalPath id couponColour w h) ≫ (D.endsIso t).hom =
      (D.endsIso s).hom ≫ evalPath Φ.obj D.mapCoupon w h
  | s, t, [], h => by
    obtain rfl : s = t := h
    simp [evalPath]
  | _, _, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    simp only [evalPath, eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc,
      endsIso_hom_comp_evalPath h']
    rw [reassoc_of% (show Φ.map (x.eval id couponColour) ≫ (D.endsIso x.tgt).hom =
      (D.endsIso x.src).hom ≫ x.eval Φ.obj D.mapCoupon from
        D.map_padEnds x.right _ _ (D.map_generatorEval x.gen) x.left)]

/-- The coupon with the colour carried by the functor, read on the translated line. -/
abbrev translateCoupon : ∀ {s t : List (TangleEnd C)}, CouponColour C s t →
    CouponColour C' (s.map (Prod.map Φ.obj _root_.id)) (t.map (Prod.map Φ.obj _root_.id)) :=
  fun {s t} f => eqToHom (endsObject_map_comp (_root_.id : C' → C') Φ.obj s) ≫ D.mapCoupon f ≫
    eqToHom (endsObject_map_comp (_root_.id : C' → C') Φ.obj t).symm

/-- The diagram with colours and coupons carried by the functor. -/
abbrev mapDiagram {s t : List (TangleEnd C)} (T : SlicedTangle C (CouponColour C) s t) :
    SlicedTangle C' (CouponColour C') (s.map (Prod.map Φ.obj _root_.id))
      (t.map (Prod.map Φ.obj _root_.id)) :=
  T.mapColours Φ.obj D.translateCoupon

/-- Evaluation of the translated diagram. -/
theorem evalPath_mapDiagram {s t : List (TangleEnd C)} (T : SlicedTangle C (CouponColour C) s t) :
    Φ.map (T.eval id couponColour) ≫ (D.endsIso t).hom =
      (D.endsIso s).hom ≫ eqToHom (endsObject_map_comp (_root_.id : C' → C') Φ.obj s).symm ≫
        (D.mapDiagram T).eval id couponColour ≫
          eqToHom (endsObject_map_comp (_root_.id : C' → C') Φ.obj t) := by
  have h : pullCoupon (_root_.id : C' → C') Φ.obj couponColour D.translateCoupon = D.mapCoupon := by
    funext s t f
    simp only [pullCoupon, translateCoupon, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  refine (D.endsIso_hom_comp_evalPath T.isPath).trans (congrArg (_ ≫ ·) ?_)
  rw [← h]
  exact evalPath_mapColours (_root_.id : C' → C') Φ.obj couponColour D.translateCoupon T.isPath

omit [BraidedCategory C] [RibbonCategory C] [BraidedCategory C'] [RibbonCategory C'] in
/-- Translation commutes with closing up. -/
theorem slices_mapColours_closeUp {σ : C → C'}
    {g : ∀ {s t : List (TangleEnd C)}, CouponColour C s t →
      CouponColour C' (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id))}
    {V : C} (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]) :
    (T.closeUp.mapColours σ g).slices =
      (SlicedTangle.closeUp (T.mapColours σ g)).slices := by
  simp only [SlicedTangle.closeUp, SlicedTangle.mapColours, SlicedTangle.comp,
    SlicedTangle.whiskerRight, ofGenerator, List.map_append, map_mapColours_whisker]
  rfl

omit [MonoidalCategory C'] [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C'] in
/-- An endomorphism read through two compatible identifications. -/
theorem eq_of_conj {V X X₁ : C'} {f : V ⟶ V} {i : X ≅ V} {j : X₁ ≅ V} {a : X₁ ⟶ X₁} {p : X ⟶ X}
    {c : X ⟶ X₁} (hc : c ≫ j.hom = i.hom) (h : p ≫ c = c ≫ a)
    (hf : p ≫ i.hom = i.hom ≫ f) : f = j.inv ≫ a ≫ j.hom := by
  rw [Iso.eq_inv_comp]
  have : IsIso c := by
    rw [show c = i.hom ≫ j.inv by rw [← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    infer_instance
  rw [← cancel_epi c, ← reassoc_of% h, hc, reassoc_of% hc, hf]

variable {k : Type*} [CommRing k] [Preadditive C] [Linear k C] [Preadditive C'] [Linear k C']

/-- Renormalised values are carried to renormalised values of the translated diagram. -/
theorem isRenormalizedValue_mapDiagram {I : ObjectProperty C} {I' : ObjectProperty C'}
    {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)} {t' : ∀ P : C', I' P → ((P ⟶ P) →ₗ[k] k)}
    (hI : ∀ V, I V → I' (Φ.obj V))
    (ht : ∀ V (h : I V) (f : V ⟶ V), t' (Φ.obj V) (hI V h) (Φ.map f) = t V h f)
    {d : ClosedRibbonGraphDiagram C} {x : k} (hx : Canon.IsRenormalizedValue k I t d x) :
    Canon.IsRenormalizedValue k I' t' (D.mapDiagram d) x := by
  obtain ⟨V, hV, T, hT, rfl⟩ := hx
  refine ⟨Φ.obj V, hI V hV, D.mapDiagram T, ?_, ?_⟩
  · have h : (SlicedTangle.closeUp (D.mapDiagram T)) = D.mapDiagram T.closeUp :=
      SlicedTangle.ext (slices_mapColours_closeUp T).symm
    refine cast (congrArg (fun X => SlicedTangle.Equivalent X (D.mapDiagram d)) h.symm) ?_
    exact SlicedTangle.Equivalent.mapColours _ _ hT
  · rw [← ht V hV]
    refine congrArg (t' _ _) ?_
    have h := D.evalPath_mapDiagram T
    have hr := RibbonDiagramB.OtherBridge.map_rightUnitor_comp_delta Φ (𝟙 (Φ.obj V))
    refine eq_of_conj (i := Φ.mapIso (ρ_ V)) (j := tensorListSingletonIso (endObject id) (Φ.obj V, true))
      (c := (D.endsIso [(V, true)]).hom)
      (p := Φ.map (T.eval id couponColour)) ?_ (h.trans ?_) ?_
    · exact hr.symm.trans (Category.comp_id _)
    · exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
    · show Φ.map (T.eval id couponColour) ≫ Φ.map (ρ_ V).hom = Φ.map (ρ_ V).hom ≫ Φ.map _
      refine (Φ.map_comp _ _).symm.trans (Eq.trans (congrArg Φ.map ?_) (Φ.map_comp _ _))
      refine Eq.symm ?_
      exact Iso.hom_inv_id_assoc (ρ_ V) _

end RibbonTransfer

end CGP.Bridge
