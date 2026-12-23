/-
Records whose regions are those of the plane diagram of a frame.
-/
import Canon.BarNatan.MovieCode
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Records of plane diagrams

A frame shows a code, and a code does not know the regions into which its diagram cuts the plane:
a record of a diagram names them.  This file says when the regions of a record, its outer region
and the directions of its closed curves without crossings are those of the diagram of a frame.

## Main definitions

* `Knot.Frame.leftOf`: the plane vector a quarter turn counterclockwise from a given one.
* `BarNatan.OrientedTangleDiagram.IsPlaneRecord`: the record shows the plane diagram of a frame.
-/

open Set Filter
open scoped Topology

noncomputable section

/-- The vector that points to the left of the plane vector `v`: `v` turned counterclockwise
through a right angle. -/
def Knot.Frame.leftOf (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(v 1), v 0]

namespace BarNatan.OrientedTangleDiagram

/-- The record `X` **shows the plane diagram** of the frame `F` of its code.  Its regions stand,
one each, for the connected components of the plane without the diagram; the region at the base
point of the disk is the unbounded one; the region at a dart is the one on the right of the
strand as it leaves the crossing along the dart; and a closed curve without crossings, as it is
directed, has on its left the region named as its left one and lies in the boundary of the other
of its two sides. -/
def IsPlaneRecord (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) : Prop :=
  ∃ C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2)),
    Function.Injective C ∧
    (∀ r, ∃ q ∉ ⋃ i, range (F.diagram i),
      C r = connectedComponentIn (⋃ i, range (F.diagram i))ᶜ q) ∧
    (⋃ i, range (F.diagram i))ᶜ ⊆ ⋃ r, C r ∧
    ¬ Bornology.IsBounded (C (X.base none)) ∧
    (∀ (c : Fin X.numCrossings) (p : Fin 4),
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        let s : ℝ := if X.toCode.2.out (c, p) = true then 1 else -1
        let t : ℝ := F.par (c, p) + s * θ
        F.diagram (F.comp (c, p)) t -
          ε • Knot.Frame.leftOf (s • deriv (F.diagram (F.comp (c, p))) t) ∈
          C (X.region (Sum.inr ⟨c, p⟩))) ∧
    ∀ (l : Fin X.arcs.loops) (t : ℝ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram (F.loop l).1 t +
        ε • Knot.Frame.leftOf (deriv (F.diagram (F.loop l).1) t) ∈ C (X.left l)) ∧
      ∃ r ≠ X.left l, X.sides l = s(X.left l, r) ∧ F.diagram (F.loop l).1 t ∈ closure (C r)

end BarNatan.OrientedTangleDiagram

end
