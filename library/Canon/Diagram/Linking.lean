/-
Linking numbers of the components of an oriented combinatorial link diagram.
-/
import Canon.Diagram.Component
import Canon.Diagram.Linking.Graph
import Canon.Lemmas.FurtherTheory.GraphDiagram.LinkDiagram

/-!
# Linking numbers read off a diagram

For an oriented link diagram the linking number of two components is a signed count of the
crossings at which the first passes over the second.  The same count for one component and itself
is the writhe of that component, which is its self-linking number in the blackboard framing; the
two together form the linking matrix of the diagram.

The linking matrix is defined for a regular planar projection of a link together with a graph, with
a row and a column for every edge of the two: `FurtherTheory.GraphPD.linkingMatrix` in
`Canon/Diagram/Linking/Graph.lean`.  A link diagram is such a projection with the empty graph, and
its edges are the components of the link.

## Main definitions

* `Diagram.PD.overComponent`, `Diagram.PD.underComponent`: the components of the two strands at a
  crossing.
* `Diagram.PD.linking`: the linking number of two components of an oriented diagram.
* `FurtherTheory.GraphPD.ofLink`: an oriented link diagram as a projection of the link together with
  the empty graph.
* `Diagram.PD.linkingMatrix`: the linking matrix of an oriented diagram with its blackboard
  framing.
-/

namespace FurtherTheory.GraphPD

/-- An oriented link diagram as a regular planar projection of the link together with the empty
graph: the crossings and arcs are those of the diagram, there are no vertices, and the edges are the
components of the link. -/
def ofLink (D : Diagram.PD) (o : D.Orientation) : GraphPD D.Component where
  numCrossings := D.numCrossings
  numTips := 0
  turn := 1
  arc := Equiv.sumCongr D.edgePerm 1
  arc_arc := by
    rintro (d | i)
    · exact congrArg Sum.inl (D.edge_edge d)
    · exact i.elim0
  planar := isPlanar_ofLink D
  oddOver := D.oddOver
  out := Sum.elim o.out fun i => i.elim0
  out_arc := by
    rintro (d | i)
    · exact o.out_edge d
    · exact i.elim0
  out_opp c i := o.out_opp (c, i)
  edge := Sum.elim D.componentOf fun i => i.elim0
  edge_eq_iff := by
    rintro (d | i) (e | j)
    · exact (Sum.inl_injective.eq_iff.trans Quotient.eq).trans (eqvGen_ofLink_iff D d e).symm
    all_goals first | exact i.elim0 | exact j.elim0

end FurtherTheory.GraphPD

namespace Diagram

namespace PD

/-- The component of the link to which the overcrossing strand at the crossing `c` belongs. -/
def overComponent (D : PD) (c : D.Crossing) : D.Component :=
  D.componentOf (c, if D.oddOver c then 1 else 0)

/-- The component of the link to which the undercrossing strand at the crossing `c` belongs. -/
def underComponent (D : PD) (c : D.Crossing) : D.Component :=
  D.componentOf (c, if D.oddOver c then 0 else 1)

/-- The linking number of the components `a` and `b` of an oriented diagram: the sum of the local
writhes of the crossings at which `a` passes over `b`.  The crossings at which `b` passes over `a`
give the same sum, so that the linking number is also half the sum over all the crossings between
the two components.

See more: cdm-vassiliev-book p.43
See more: beke-hayden-tour-dimension-four p.7
Convention: only the crossings at which a passes over b are counted; this is the linking number and is symmetric in a and b; for a = b the sum is the writhe of the component a, its self-linking number in the blackboard framing. -/
def linking (D : PD) (o : D.Orientation) (a b : D.Component) : ℤ :=
  ∑ c ∈ Finset.univ.filter fun c => D.overComponent c = a ∧ D.underComponent c = b, D.sign o c

/-- The linking matrix of an oriented diagram with its blackboard framing.

The linking matrix of a link `L` together with a graph `T` is read off a regular planar projection
of `L ∪ T`: it has a row and a column for every component of `L` and every edge of `T`, and the
entry in the row of `i` and the column of `j` is the signed number of the crossings at which `j` is
above `i` (`FurtherTheory.GraphPD.linkingMatrix`).  An oriented link diagram is such a projection
with `T` empty, and this is its linking matrix.  The entry for two different components is their
linking number, and the diagonal entry at a component is its framing, the writhe of that component.

See more: costantino-geer-patureau-surgery-non-semisimple p.10
See more: beke-hayden-tour-dimension-four p.7
See more: cdm-vassiliev-book p.44
Convention: the entry in row a and column b counts the crossings at which b passes over a (the lk_ij of the source: e_j above e_i); the framing is the blackboard framing, so a diagonal entry is the writhe of its component; the matrix is symmetric; for L alone (for L ∪ T: `FurtherTheory.GraphPD.linkingMatrix`). -/
def linkingMatrix (D : PD) (o : D.Orientation) : Matrix D.Component D.Component ℤ :=
  (FurtherTheory.GraphPD.ofLink D o).linkingMatrix

end PD

end Diagram
