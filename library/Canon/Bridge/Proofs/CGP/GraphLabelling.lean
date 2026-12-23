import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.CGP.SlicedFunctor

/-!
# The labels of a coloured graph under a ribbon functor

A colouring of a ribbon graph in a category of one library gives colours and coupon labels in the
sense of the other: a ribbon gets the image of its colour, and a coupon the ends of its legs with
its morphism, rebracketed and carried by the functor.

## Main definitions and results

* `RibbonGraphB.endsTensorIso`: the two products of a row of ends are isomorphic.
* `CGP.Bridge.RibbonTransfer.labelling`: the colours and labels of a colouring.
* `CGP.Bridge.RibbonTransfer.labelling_lab_eq`: the label depends only on the ends and the arrow.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonGraphB

open Canon (TangleEnd endObject endsObject)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The product of a row of ends without a final unit is the product with a final unit. -/
def endsTensorIso : ∀ s : List (TangleEnd C),
    tensorList (s.map (endObject id)) ≅ endsObject id s
  | [] => Iso.refl _
  | [_] => (ρ_ _).symm
  | a :: b :: s => whiskerLeftIso (endObject id a) (endsTensorIso (b :: s))

/-- The ends at a base of a coupon. -/
def baseEnds (Γ : RibbonGraphB) {κ : Type u'} (col : Fin Γ.ribbons → κ) (c : Fin Γ.coupons)
    (top : Bool) : List (TangleEnd κ) :=
  (Γ.legs c top).map fun b => (col b.1, Γ.upward b !top)

/-- The object of a base of a coupon is the product of its ends. -/
theorem baseColour_eq (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) :
    Γ.baseColour col c top = tensorList ((Γ.baseEnds col c top).map (endObject id)) := by
  rw [baseColour, baseEnds, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  show Γ.legColour col (!top) b = _
  rw [legColour, Function.comp_apply]
  cases Γ.upward b !top <;> rfl

end RibbonGraphB

namespace CGP.Bridge

open Canon Canon.SlicedTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided]

namespace RibbonTransfer

variable (D : RibbonTransfer Φ)

/-- The label of a coupon with given ends and a morphism of their products. -/
def boxLabel (s t : List (TangleEnd C)) {X Y : C}
    (hX : X = RibbonGraphB.tensorList (s.map (endObject id)))
    (hY : Y = RibbonGraphB.tensorList (t.map (endObject id))) (f : X ⟶ Y) :
    Canon.CouponLabel C' (CouponColour C') :=
  ⟨s.map (Prod.map Φ.obj id), t.map (Prod.map Φ.obj id), D.translateCoupon
    ((RibbonGraphB.endsTensorIso s).inv ≫ eqToHom hX.symm ≫ f ≫ eqToHom hY ≫
      (RibbonGraphB.endsTensorIso t).hom)⟩

/-- The label depends only on the ends and the arrow. -/
theorem boxLabel_eq {s t s' t' : List (TangleEnd C)} {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {hX : X = RibbonGraphB.tensorList (s.map (endObject id))}
    {hY : Y = RibbonGraphB.tensorList (t.map (endObject id))}
    {hX' : X' = RibbonGraphB.tensorList (s'.map (endObject id))}
    {hY' : Y' = RibbonGraphB.tensorList (t'.map (endObject id))}
    (hs : s = s') (ht : t = t') (hf : Arrow.mk f = Arrow.mk f') :
    D.boxLabel s t hX hY f = D.boxLabel s' t' hX' hY' f' := by
  subst hs ht hX hY hX' hY'
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff f f').1 hf
  obtain rfl : f = f' := by simpa using h
  rfl

/-- **The colours and labels of a colouring, carried by the functor.** -/
def labelling {Γ : RibbonGraphB} (K : Γ.Colouring C) :
    Γ.Labelling C' (CouponColour C') where
  col r := Φ.obj (K.ribbon r)
  lab c := D.boxLabel (Γ.baseEnds K.ribbon c false) (Γ.baseEnds K.ribbon c true)
    (Γ.baseColour_eq K.ribbon c false) (Γ.baseColour_eq K.ribbon c true) (K.coupon c)
  bottom_eq _ := List.map_map.trans rfl
  top_eq _ := List.map_map.trans rfl

/-- Coupons with the same ends and the same arrow have the same label. -/
theorem labelling_lab_eq {Γ Γ' : RibbonGraphB} (K : Γ.Colouring C) (K' : Γ'.Colouring C)
    {c : Fin Γ.coupons} {c' : Fin Γ'.coupons}
    (he : ∀ top, Γ.baseEnds K.ribbon c top = Γ'.baseEnds K'.ribbon c' top)
    (hf : Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c')) :
    (D.labelling K).lab c = (D.labelling K').lab c' :=
  D.boxLabel_eq (hX := Γ.baseColour_eq K.ribbon c false)
    (hX' := Γ'.baseColour_eq K'.ribbon c' false) (he false) (he true) hf

end RibbonTransfer

end CGP.Bridge
