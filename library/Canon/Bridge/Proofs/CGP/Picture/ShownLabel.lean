import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.Skein.Ribbon.Combinatorics
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution

/-!
# Labels of a closed graph under a ribbon functor

The colouring of the abstract graph of a closed graph by curves and squares gives the labels of
the graph back, carried by the functor.

## Main results

* `RibbonSkein.OtherBridge.baseEnds_colouringOf`
* `CGP.Bridge.RibbonTransfer.labelling_colouringOf`
-/

universe v v' u u'

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour TangleEnd endObject endsObject)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The product of a line of ends in terms of the objects of the ends. -/
theorem lineObj_eq (s : List (TangleEnd V)) :
    lineObj s = RibbonGraphB.tensorList (s.map (endObject id)) :=
  congrArg RibbonGraphB.tensorList (List.map_congr_left fun a _ => (endObject_id_eq a).symm)

omit [RightRigidCategory V] in
private theorem eqToHom_tensorHom {a a' X X' Y : V} (h : a = a') (h' : X = X')
    (H : a ⊗ X = a' ⊗ X') (g : X ⟶ Y) (e : X' ⟶ Y) (hg : g = eqToHom h' ≫ e) :
    (eqToHom h ⊗ₘ g) = eqToHom H ≫ a' ◁ e := by
  subst h h' hg
  simp

/-- Dropping the last unit, in the two forms. -/
theorem lineObjIso_hom : ∀ s : List (TangleEnd V),
    (lineObjIso s).hom = eqToHom (lineObj_eq s) ≫ (RibbonGraphB.endsTensorIso s).hom
  | [] => (Category.id_comp _).symm
  | [_] => rfl
  | a :: b :: s => eqToHom_tensorHom (endObject_id_eq a).symm (lineObj_eq (b :: s)) _ _ _ (lineObjIso_hom (b :: s))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)

/-- The leg at a place has the end of the place. -/
theorem end_legBase (c : Fin T.1.numCoupons) (p : (T.1.label c).Port) :
    (ribbonColour T (legBase T c p).1, (graphOf T).upward (legBase T c p) !p.isRight) =
      (T.1.label c).portEnd p := by
  obtain ⟨i, b, hib⟩ : ∃ i b, T.1.endpoint.symm (Sum.inl ⟨c, p⟩) = (i, b) := ⟨_, _, rfl⟩
  obtain ⟨hcol, hdir, -⟩ := T.1.attached i b c p ((Equiv.symm_apply_eq _).1 hib).symm
  have hb : legBase T c p = (ribbonIndex T (Sum.inr i), decide (b = 1)) := by
    simp [legBase, hib]
  rw [hb, hdir]
  refine Prod.ext ((ribbonColour_ribbonIndex T _).trans hcol) ?_
  rcases p with j | j <;>
    simp [RibbonGraphB.upward, graphOf, Canon.CouponLabel.arrives, Canon.CouponLabel.portEnd]

/-- The ends at the bases of a coupon are the lines of its label. -/
theorem baseEnds_colouringOf (c : Fin T.1.numCoupons) (top : Bool) :
    (graphOf T).baseEnds (colouringOf T).ribbon c top =
      if top then (T.1.label c).top else (T.1.label c).bottom := by
  cases top
  · refine ((List.map_ofFn).trans ?_).trans (List.ofFn_get (T.1.label c).bottom)
    exact congrArg List.ofFn (funext fun j => end_legBase T c (Sum.inl j))
  · refine ((List.map_ofFn).trans ?_).trans (List.ofFn_get (T.1.label c).top)
    exact congrArg List.ofFn (funext fun j => end_legBase T c (Sum.inr j))

end RibbonSkein.OtherBridge

namespace CGP.Bridge.RibbonTransfer

open Canon Canon.SlicedTangle
open RibbonSkein.OtherBridge (graphOf colouringOf lineObj_eq lineObjIso_hom labelColour
  baseEnds_colouringOf arrow_colouringOf)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided] (D : RibbonTransfer Φ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The labels of the colouring of a closed graph are its labels, carried by the functor.** -/
theorem labelling_colouringOf (T : ClosedEmbeddedRibbonGraph C (CouponColour C) I M)
    (c : Fin T.1.numCoupons) :
    (D.labelling (colouringOf T)).lab c =
      (T.1.label c).mapColours Φ.obj D.translateCoupon := by
  refine (D.boxLabel_eq (hX := (graphOf T).baseColour_eq _ c false)
    (hY := (graphOf T).baseColour_eq _ c true) (hX' := lineObj_eq (T.1.label c).bottom)
    (hY' := lineObj_eq (T.1.label c).top) (baseEnds_colouringOf T c false)
    (baseEnds_colouringOf T c true) (arrow_colouringOf T c)).trans ?_
  refine congrArg (fun f : CouponColour C (T.1.label c).bottom (T.1.label c).top =>
    (⟨_, _, D.translateCoupon f⟩ : Canon.CouponLabel C' (CouponColour C'))) ?_
  show _ ≫ _ ≫ labelColour (T.1.label c) ≫ _ ≫ _ = _
  rw [labelColour, lineObjIso_hom]
  have h : (RibbonSkein.OtherBridge.lineObjIso (T.1.label c).top).inv =
      (RibbonGraphB.endsTensorIso (T.1.label c).top).inv ≫
        eqToHom (lineObj_eq (T.1.label c).top).symm := by
    rw [Iso.inv_ext (f := RibbonSkein.OtherBridge.lineObjIso (T.1.label c).top)]
    simp [lineObjIso_hom]
  rw [h]
  simp

end CGP.Bridge.RibbonTransfer

end
