import Canon.Lemmas.Checks.Manifold3.LinkDiagramArcs
import Canon.Manifold3.KnotDiagram

/-!
# The knot of a Heegaard diagram as a sum of pushed arcs

A Heegaard diagram is compatible with a knot when it is compatible with it as a link with one
component.  So the knot is the sum of arcs between the basepoints, pushed into the two handlebodies.

## Main results

* `Manifold3.isKnotDiagram_iff`: the knot is the sum of the pushed arcs.
-/

open Set

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {K : Knot.Link I M 1}

/-- A Heegaard diagram is compatible with a knot exactly when it is compatible with it as a link. -/
theorem isKnotDiagram_iff_isLinkDiagram :
    IsKnotDiagram g k H₁ H₂ α β w z K ↔ IsLinkDiagram g k H₁ H₂ α β w z K where
  mp h := ⟨h.isPointed, fun i => ⟨0, 0, h.crosses i⟩, h.disjoint_basepoints, h.carrier_inter,
    h.lower_arcs, h.upper_arcs⟩
  mpr h := ⟨h.isPointed, fun i => by
    obtain ⟨c, d, hcd⟩ := h.crosses i
    rwa [Subsingleton.elim c 0, Subsingleton.elim d 0] at hcd, h.disjoint_basepoints,
    h.carrier_inter, h.lower_arcs, h.upper_arcs⟩

open Checks.LinkArcs in
/-- **A Heegaard diagram with basepoints `w` and `z` is compatible with the oriented knot `K`
exactly when `K` is the sum of the arcs of the diagram**: after a relabelling `μ` of the points `z`
and for a permutation `ν`, of arcs from `z i` to `w i` off the lower circles, pushed into the lower
handlebody, and of arcs from `w i` to `z (ν i)` off the upper circles, pushed into the upper one. -/
theorem isKnotDiagram_iff :
    IsKnotDiagram g k H₁ H₂ α β w z K ↔
      (IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsPointedHeegaardDiagram g k H₁ H₂ α β z) ∧
        ∃ (μ ν : Equiv.Perm (Fin k)) (ξ η : Fin k → Set M),
          ArePushedArcs K H₁ H₂ (circleSet α) (z ∘ μ) w ξ ∧
            ArePushedArcs K H₂ H₁ (circleSet β) w (z ∘ μ ∘ ν) η ∧ K.carrier = ⋃ i, ξ i ∪ η i :=
  isKnotDiagram_iff_isLinkDiagram.trans isLinkDiagram_iff

end Manifold3
