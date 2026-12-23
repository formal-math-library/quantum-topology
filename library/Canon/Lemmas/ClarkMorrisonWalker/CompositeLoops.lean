/-
Composite diagrams without closed curves.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.TangleComposite

/-!
# Composite diagrams without closed curves

The number of closed curves of a composite diagram is a sum over their kinds.  A composite diagram
without closed curves thus has finitely many of them without the number being computed.

## Main results

* `ClarkMorrisonWalker.loops_composite`: the number of closed curves.
* `ClarkMorrisonWalker.noLoops`: no closed curves.
-/

namespace ClarkMorrisonWalker

open BarNatan

variable {d m : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The closed curves of a composite diagram, by their kinds. -/
theorem loops_composite : (D.composite T J ν hJ).toCode.1.loops =
    D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (T i).arcs.loops + Fintype.card (D.SeamLoop T) :=
  rfl

variable {D T J ν hJ}

/-- A composite diagram has no closed curves if it has none of any kind. -/
theorem loops_composite_eq_zero (h₀ : D.toPlanarArcCode.toArcDiagram.loops = 0)
    (h₁ : ∀ i, (T i).arcs.loops = 0) (h : Fintype.card (D.SeamLoop T) = 0) :
    (D.composite T J ν hJ).toCode.1.loops = 0 := by
  simp only [loops_composite, h₀, h, h₁, Finset.sum_const_zero, Nat.add_zero]

/-- The closed curves of a diagram that has none. -/
abbrev noLoops {D : Diagram.PD} (h : D.loops = 0) : Fintype (Fin D.loops) :=
  ⟨∅, fun l => (l.cast h).elim0⟩

end ClarkMorrisonWalker
