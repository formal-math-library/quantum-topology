/-
Link components of a combinatorial link diagram, as a type.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Perm.InvolutionPair
import Mathlib.Data.Fintype.Sum

/-!
# Components of a combinatorial link diagram

Following a diagram along its arcs and straight across its crossings separates it into the
components of the link that it draws.  `Canon.Diagram.Basic` counts them
(`Diagram.PD.numComponentsB`); here they form a finite type, so that other notions can refer to a
single component: its orientation, its crossings with itself or with another component.

## Main definitions

* `Diagram.PD.Component`: the components of the link drawn by a diagram.
* `Diagram.PD.componentOf`: the component through a dart.
* `Diagram.PD.loopComponent`: the component that is a given simple closed curve without crossings.
-/

namespace Diagram

namespace PD

/-- Two darts lie on one component of the link when one is reached from the other by passing
along arcs and across crossings to the opposite dart, any number of times. -/
def componentSetoid (D : PD) : Setoid D.Dart :=
  Relation.EqvGen.setoid fun d d' => d' = D.edge d ∨ d' = D.opp d

/-- Whether two darts lie on one component is decided by following the strand through the first
dart, in the direction in which it leaves its crossing there, all the way around: the two darts
lie on one component exactly when this walk passes through the second dart or through the other
end of its arc. -/
instance instDecidableRelComponentSetoid (D : PD) : DecidableRel D.componentSetoid.r :=
  fun d d' =>
    decidable_of_iff ((D.oppPerm * D.edgePerm).SameCycle d d' ∨
        (D.oppPerm * D.edgePerm).SameCycle d (D.edgePerm d'))
      (InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.oppPerm) D.edge_edge
        D.opp_opp d d')

/-- The components of the link drawn by a diagram.  Connecting the arcs of the diagram across
each crossing, from every dart to the opposite one, separates the darts into classes, one for
each component that passes through a crossing; the remaining components are the `D.loops` simple
closed curves without crossings.

See more: hass-lagarias-pippenger-complexity p.8
See more: cdm-vassiliev-book p.20
Convention: these are the components of the link that the source describes, and each of the `D.loops` components without crossings is a component of its own. -/
def Component (D : PD) : Type :=
  Quotient D.componentSetoid ⊕ Fin D.loops

instance instDecidableEqComponent (D : PD) : DecidableEq D.Component :=
  show DecidableEq (_ ⊕ _) from fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => decidable_of_iff (a = b) Sum.inl_injective.eq_iff.symm
    | Sum.inr i, Sum.inr j => decidable_of_iff (i = j) Sum.inr_injective.eq_iff.symm
    | Sum.inl _, Sum.inr _ => isFalse Sum.inl_ne_inr
    | Sum.inr _, Sum.inl _ => isFalse Sum.inr_ne_inl

instance instFintypeComponent (D : PD) : Fintype D.Component :=
  inferInstanceAs (Fintype (_ ⊕ _))

/-- The component of the link that passes through the dart `d`. -/
def componentOf (D : PD) (d : D.Dart) : D.Component :=
  Sum.inl (Quotient.mk D.componentSetoid d)

/-- The component that is the `k`-th simple closed curve without crossings. -/
def loopComponent (D : PD) (k : Fin D.loops) : D.Component :=
  Sum.inr k

end PD

end Diagram
