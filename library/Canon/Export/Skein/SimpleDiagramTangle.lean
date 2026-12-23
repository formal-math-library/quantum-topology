import Canon.Skein.Muller
import Canon.Skein.SimpleMulticurveClass
import Canon.Skein.VerticalBand
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tangles over simple diagrams of a marked surface

A simple diagram on a marked surface stands for a tangle: its curves are lifted to the thickened
surface with vertical framing, at any heights.

## Main definition

* `Export.IsSimpleDiagramTangle`: the tangle stands vertically over a simple diagram.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S}

open Classical in
/-- The `M`-tangle `T` is a **tangle over the crossingless simple diagram** with the curves `x i`,
loops of period one where `loop i` and otherwise arcs on `[0, 1]`: the curves form a simple
multicurve of the surface with the marked points `M`, the arcs leave the boundary transversely,
and `T` consists of the vertical bands of one width over the curves, at some heights.  These
tangles are the links, without simultaneous ends, whose underlying multicurve is that simple
multicurve; there is one for each strict order of the ends at every marked point, and none is
preferred.  The link with all ends simultaneous, a power of the square root of the parameter
times any of them, is not a tangle and is not among them.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.10
See more: le-triangular p.28
Convention: the heights of the ends at one marked point are any that make a tangle, as no tangle has simultaneous ends; another order multiplies the class by a power of the square root of the parameter; arcs are in general position at their ends, transverse to the boundary, so tangent ends are excluded. -/
def IsSimpleDiagramTangle (T : Skein.MarkedTangle (𝓡∂ 2) M) {n : ℕ}
    (loop : Fin n → Bool) (x : Fin n → ℝ → S) : Prop :=
  (∃ c : Fin n → MarkedCurve (𝓡∂ 2) S M, (∀ i, (c i).loop = loop i ∧ (c i).toFun = x i) ∧
    Skein.IsSimpleMulticurve (Finset.univ.val.map c) ∧
    ∀ i, loop i = false → ∀ t ∈ ({0, 1} : Set ℝ),
      ((c i).outward t : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0) ∧
  ∃ (η : Fin n → ℝ → ℝ) (r : ℝ), 0 < r ∧
    (∀ i, ContDiffOn ℝ ∞ (η i) (MarkedCurve.domain (loop i)) ∧
      (loop i = true → Function.Periodic (η i) 1)) ∧
    T.1.1 = ⋃ i, Skein.verticalBand (x i) (η i) r ''
      (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1)

end Export
