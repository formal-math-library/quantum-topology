import Canon.DGGPR.StateSpace.Proofs.GraphValue.CouponLabels
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Dinatural
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.FamilyWords
import Canon.Lyubashenko.Proofs.Bichrome.Families

/-!
# The labels of coupons as families

The label of a coupon coloured with families of morphisms has the labels of the members, so it is
the family of a coupon with a colour for every cycle.

## Main results

* `DGGPR.labelling_lab_eq_mapColours`
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open Canon Canon.SlicedTangle CGP.Bridge Lyubashenko.Bichrome

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {n : ℕ}

theorem mk_app_endsTensorIso (x : Discrete (Fin n → C)) : ∀ s : List (TangleEnd (C ⊕ Fin n)),
    Arrow.mk ((endsTensorIso (s.map (Prod.map (cycleFamily C n) _root_.id))).hom.app x) =
        Arrow.mk (endsTensorIso (s.map (Prod.map (Sum.elim _root_.id x.as) _root_.id))).hom ∧
      Arrow.mk ((endsTensorIso (s.map (Prod.map (cycleFamily C n) _root_.id))).inv.app x) =
        Arrow.mk (endsTensorIso (s.map (Prod.map (Sum.elim _root_.id x.as) _root_.id))).inv
  | [] => ⟨rfl, rfl⟩
  | [(c, o)] => by
    obtain _ | _ := c <;> obtain _ | _ := o <;> exact ⟨rfl, rfl⟩
  | a :: b :: s => (mk_app_endsTensorIso x (b :: s)).imp
      (congrArg₂ (fun (P : C) (f : Arrow C) => Arrow.mk (P ◁ f.hom)) (obj_endObject x a))
      (congrArg₂ (fun (P : C) (f : Arrow C) => Arrow.mk (P ◁ f.hom)) (obj_endObject x a))

theorem mk_app_familyBox (x : Discrete (Fin n → C)) {s t : List (TangleEnd (C ⊕ Fin n))}
    (f : CycleBox F n s t) : Arrow.mk ((familyBox i f :
      endsObject _root_.id (s.map (Prod.map (cycleFamily C n) _root_.id)) ⟶
        endsObject _root_.id (t.map (Prod.map (cycleFamily C n) _root_.id))).app x) =
      Arrow.mk (fillBox i x.as f : endsObject _root_.id _ ⟶ endsObject _root_.id _) :=
  Arrow.ext (obj_endsObject x s) (obj_endsObject x t) rfl

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- The morphism of a coupon with a given label. -/
theorem mk_coupon_of_lab_eq {Γ : RibbonGraphB} {K : Γ.Colouring C} {c : Fin Γ.coupons}
    {s t : List (TangleEnd C)} {f : endsObject _root_.id s ⟶ endsObject _root_.id t}
    (h : ((idTransfer C).labelling K).lab c = CouponLabel.mk (Coupon := CouponColour C) s t f) :
    Arrow.mk (K.coupon c) = Arrow.mk ((endsTensorIso s).hom ≫ f ≫ (endsTensorIso t).inv) := by
  refine (idTransfer C).arrow_eq_of_boxLabel_eq Function.bijective_id
    (hX := Γ.baseColour_eq K.ribbon c false) (hY := Γ.baseColour_eq K.ribbon c true)
    (s' := s) (t' := t) (hX' := rfl) (hY' := rfl) (h.trans ?_)
  refine Eq.trans ?_ (translateCoupon_idTransfer _).symm
  exact congrArg (CouponLabel.mk (Coupon := CouponColour C) _ _) (by simp)

/-- **The label of a coupon of families** has those of its members. -/
theorem labelling_lab_eq_mapColours {l : CouponLabel (C ⊕ Fin n) (CycleBox F n)}
    {Γ : RibbonGraphB} {K : Γ.Colouring (LabelColour (Fin n) C)} {c : Fin Γ.coupons}
    (hb : Γ.baseEnds K.ribbon c false = l.bottom.map (Prod.map (cycleFamily C n) _root_.id))
    (ht : Γ.baseEnds K.ribbon c true = l.top.map (Prod.map (cycleFamily C n) _root_.id))
    (h : ∀ x : Fin n → C, ∃ K' : Γ.Colouring C, l.mapColours (Sum.elim _root_.id x) (fillBox i x) =
      ((idTransfer C).labelling K').lab c ∧
      Arrow.mk (K'.coupon c) = Arrow.mk ((K.coupon c).app ⟨x⟩)) :
    ((idTransfer (LabelColour (Fin n) C)).labelling K).lab c =
      l.mapColours (cycleFamily C n) (familyBox i) := by
  obtain ⟨s, t, f⟩ := l
  refine (AreCycles.labelling_lab_eq_mk (f := (endsTensorIso _).hom ≫ familyBox i f ≫
    (endsTensorIso _).inv) hb ht (discreteArrow_ext fun x => ?_)).trans
      (congrArg (CouponLabel.mk (Coupon := CouponColour (LabelColour (Fin n) C)) _ _) (by simp))
  obtain ⟨K', hK, hx⟩ := h x.as
  refine hx.symm.trans (Eq.trans ?_ (mk_comp_congr (mk_app_endsTensorIso x s).1
    (mk_comp_congr (mk_app_familyBox x f) (mk_app_endsTensorIso x t).2)).symm)
  exact mk_coupon_of_lab_eq hK.symm

end DGGPR

end
