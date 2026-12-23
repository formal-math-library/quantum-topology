/-
Wiring diagrams are determined by their arcs and their number of closed arcs.
-/
import Canon.BarNatan.ArcDiagram

/-!
# Equality of wiring diagrams

## Main results

* `BarNatan.ArcDiagram.ext`: two wiring diagrams with the same arcs between marked points and the
  same number of closed arcs are equal.
-/

namespace BarNatan

/-- Two wiring diagrams with the same arcs between marked points and the same number of closed
arcs are equal. -/
theorem ArcDiagram.ext {ι : Type*} {ks : ι → ℕ} {k : ℕ} {D D' : ArcDiagram ι ks k}
    (h : ∀ x, D.pair x = D'.pair x) (h' : D.loops = D'.loops) : D = D' := by
  cases D
  cases D'
  simp only [ArcDiagram.mk.injEq]
  exact ⟨funext h, h'⟩

end BarNatan
