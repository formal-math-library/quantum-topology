/-
Twist regions of a link diagram and two-edge loops of its all-A state graph.
-/
import Canon.Diagram.Isthmus
import Canon.Diagram.StateGraph
import Mathlib.Logic.Relation

/-!
# Twist regions and two-edge loops

A twist region of a link diagram is a maximal chain of crossings strung together by bigons, a
crossing that lies on no bigon being a twist region by itself.  Futer, Kalfagianni and Purcell
compute the guts of the all-`A` state surface exactly for diagrams in which any two parallel
edges of the all-`A` state graph come from one twist region.  Alternating diagrams that are
twist reduced have this property; not every prime, reduced, alternating diagram has it.

## Main definitions

* `Diagram.PD.SameTwistRegion D c c'`: the crossings are joined by a chain of bigons.
* `Diagram.PD.TwoEdgeLoopsInTwistRegions D`: crossings whose edges of the all-`A` state graph
  have the same two ends lie in one twist region.
-/

namespace Diagram

namespace PD

/-- The crossings `c` and `c'` are the corners of a bigon: a boundary walk of a region passes
through a corner at `c`, then through one at `c'`, and then returns to the first corner. -/
def BoundBigon (D : PD) (c c' : D.Crossing) : Prop :=
  ∃ d : D.Dart, d.1 = c ∧ (D.nextCorner d).1 = c' ∧ D.nextCorner (D.nextCorner d) = d

instance (D : PD) (c c' : D.Crossing) : Decidable (D.BoundBigon c c') := by
  unfold BoundBigon
  infer_instance

/-- The crossings `c` and `c'` belong to the same twist region: a chain of bigons of the diagram,
each sharing a crossing with the next, leads from the one to the other.  The twist regions are
the classes of this relation, so a crossing on no bigon is a twist region by itself.

See more: purcell-hyperbolic-knot-theory p.21
See more: fkp-guts-surfaces-colored p.13
Convention: the relation whose classes are the twist regions; bigons are read off the code by the boundary walks of the regions; every bigon counts, alternating or not, where the source restricts to alternating ones; twist equivalence by curves is not meant. -/
def SameTwistRegion (D : PD) (c c' : D.Crossing) : Prop :=
  Relation.EqvGen D.BoundBigon c c'

/-- Every two-edge loop of the all-`A` state graph has its edges in one twist region: two
crossings that join the same two state circles are joined by a chain of bigons.

See more: fkp-guts-surfaces-colored p.86
See more: fkp-guts-surfaces-colored p.14
Convention: the all-A state is the constant state `false`; a single edge, and two crossings with edges between different pairs of circles, ask nothing; two loops at one circle count as parallel, which does not happen for A-adequate diagrams. -/
def TwoEdgeLoopsInTwistRegions (D : PD) : Prop :=
  ∀ (c c' : Fin D.numCrossings) (u v : D.Circle fun _ => false),
    (D.stateGraph fun _ => false).IsLink c u v →
      (D.stateGraph fun _ => false).IsLink c' u v → D.SameTwistRegion c c'

end PD

end Diagram
