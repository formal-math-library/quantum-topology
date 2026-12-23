import Canon.RibbonDiagram.Basic
import Canon.RibbonGraph.Graph
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# The colour of a coupon of a line of ends

A coupon of a sliced diagram or of an embedded ribbon graph is coloured by a morphism between the
tensor products of its lines of ends, which end in the unit object. The colour of a coupon of a
ribbon diagram is a morphism between the products bracketed to the right, without that unit.

## Main definitions

* `RibbonSkein.OtherBridge.lineObj`: the product of the objects of a line of ends.
* `RibbonSkein.OtherBridge.lineObjIso`: it is isomorphic to `Canon.endsObject id`.
* `RibbonSkein.OtherBridge.labelArrow`: the colour of a coupon, as an arrow.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd CouponColour CouponLabel endObject endsObject)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- An end stands for the object of its signed colour. -/
theorem endObject_id_eq : ∀ a : TangleEnd V, endObject (id : V → V) a = RibbonDiagramB.signedObj a
  | (_, true) => rfl
  | (_, false) => rfl

/-- The product, bracketed to the right, of the objects of a line of ends. -/
def lineObj (s : List (TangleEnd V)) : V :=
  RibbonGraphB.tensorList (s.map RibbonDiagramB.signedObj)

/-- Dropping the last unit from the object of a line of ends. -/
def lineObjIso : ∀ s : List (TangleEnd V), lineObj s ≅ endsObject (id : V → V) s
  | [] => Iso.refl (𝟙_ V)
  | [a] => eqToIso (endObject_id_eq a).symm ≪≫ (ρ_ (endObject (id : V → V) a)).symm
  | a :: b :: s => eqToIso (endObject_id_eq a).symm ⊗ᵢ lineObjIso (b :: s)

/-- The colour of a coupon with the label `l`, between the products without last units. -/
def labelColour (l : CouponLabel V (CouponColour V)) : lineObj l.bottom ⟶ lineObj l.top :=
  (lineObjIso l.bottom).hom ≫ l.box ≫ (lineObjIso l.top).inv

/-- The colour of a coupon with the label `l`, as an arrow. -/
def labelArrow (l : CouponLabel V (CouponColour V)) : Arrow V :=
  Arrow.mk (labelColour l)

end RibbonSkein.OtherBridge
