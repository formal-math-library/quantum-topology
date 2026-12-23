/-
Iterated connected sums of link diagrams.
-/
import Canon.Lemmas.Diagram.ConnectSum

/-!
# Iterated connected sums of diagrams

The connected sum of two link diagrams cuts an arc of each and joins the loose ends crosswise,
the diagrams lying on the two sides of a circle that meets the sum in two points.

## Main definitions

* `Diagram.PD.IsConnectedSumOf P D`: `D` is an iterated diagrammatic connected sum of diagrams
  with the property `P`.
-/

namespace Diagram

namespace PD

/-- `D.IsConnectedSumOf P`: the diagram `D` is a diagrammatic connected sum of finitely many, at
least one, diagrams with the property `P`.  Up to relabelling, either `D` itself has the property,
or `D` is the connected sum `Diagram.PD.connectSum` along an arc of each of two diagrams that are
such sums.

See more: standard textbooks
Convention: diagrams are taken up to relabelling (isotopy on the sphere), at the base and at each step; an arc to cut ends at crossings, so a crossing-free circle, which would add nothing to a connected diagram, is never cut; codes are undirected and both ways of joining are allowed. -/
inductive IsConnectedSumOf (P : PD → Prop) : PD → Prop
  /-- A diagram that is, up to relabelling, one with the property is a sum of one diagram. -/
  | of {D D' : PD} (h : P D') (e : D.Iso D') : IsConnectedSumOf P D
  /-- A diagram that is a connected sum of two sums is a sum. -/
  | sum {D D₁ D₂ : PD} (a : D₁.Dart) (b : D₂.Dart) (h₁ : IsConnectedSumOf P D₁)
      (h₂ : IsConnectedSumOf P D₂) (h : D.Iso (D₁.connectSum a D₂ b)) : IsConnectedSumOf P D

end PD

end Diagram
