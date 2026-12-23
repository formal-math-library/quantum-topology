import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Twist
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.Constant

/-!
# Planar diagrams without twists

A planar diagram without Morse points needs no twist arcs.

## Main definitions

* `ComplementaryLemmas.NoTwist.emptyTwist`: the twist graphic without arcs.
* `ComplementaryLemmas.NoTwist.swapCharts`: two sheets of opposite signs that two charts name in opposite
  orders.

## Main results

* `ComplementaryLemmas.NoTwist.isTwistAdapted`: the planar diagram fits the twist graphic without arcs.
-/

open Set GenericMap

noncomputable section

namespace ComplementaryLemmas.NoTwist

/-- The twist graphic without arcs beside a graphic without Morse points. -/
def emptyTwist {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (h : Ψ.morse = ∅) : TwistGraphic Ψ where
  Arc := Empty
  arc := Empty.elim
  turn := ∅
  crossing := ∅
  arc_subset := fun a => a.elim
  point_subset := by simp
  isConnected := fun a => a.elim
  isLocalGraph := fun a => a.elim
  closure_subset := fun a => a.elim
  disjoint_point := fun a => a.elim
  disjoint_foldCrossing := fun a => a.elim
  transverse_fold := fun a => a.elim
  transverse_arc := fun a => a.elim
  no_triple := fun a => (a 0).elim
  turn_model := by simp
  crossing_model := by simp
  existsUnique_morse := fun p hp => (Finset.notMem_empty p (h ▸ hp)).elim
  morse_side := fun _ a => a.elim

/-- The twist graphic without arcs has no points. -/
theorem emptyTwist_locus {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (h : Ψ.morse = ∅) :
    (emptyTwist h).locus = ∅ := by
  refine subset_empty_iff.1 ?_
  rintro y ((h | h) | h)
  · exact (mem_iUnion.1 h).choose.elim
  · exact (Finset.notMem_empty y h).elim
  · exact (Finset.notMem_empty y h).elim

variable {D : PlanarDiagram (Icc 0 1)}

/-- A planar diagram without Morse points needs no twist arcs and no special edges. -/
theorem isTwistAdapted (hD : D.IsBoundaryAdapted) (h : D.graphic.morse = ∅) :
    D.IsTwistAdapted (emptyTwist h) fun _ => ∅ := by
  refine ⟨hD, ?_, ?_, ?_, fun a => a.elim, fun p => ?_, fun p => ?_⟩
  · exact emptyTwist_locus h ▸ empty_disjoint _
  · exact emptyTwist_locus h ▸ empty_disjoint _
  · refine disjoint_left.2 fun y hy _ => ?_
    rcases hy with h | h <;> exact Finset.notMem_empty y h
  · exact (Finset.notMem_empty p.1 (h ▸ p.2)).elim
  · exact (Finset.notMem_empty p.1 (h ▸ p.2)).elim

/-- Without special edges the wall is the chambering graph. -/
theorem wall_empty : (D.chambering.wall fun _ => ∅) = D.chambering.skeleton 1 := by
  simp [ChamberingGraph.wall]

/-- The oriented planar diagram of a positive and a negative sheet over the square, which is taken
twice as a chart: the sheet `b` of the chart `i` is positive if `b = i`. -/
def swapCharts : OrientedPlanarDiagram (Icc 0 1) where
  toPlanarDiagram := SwapCharts.diagram
  sign := SwapCharts.sign fun i b => if b = i then 1 else -1
  sign_glue := SwapCharts.sign_glue _ (by decide)
  sign_incl := SwapCharts.sign_incl _
  sign_fold := SwapCharts.sign_fold _

end ComplementaryLemmas.NoTwist
