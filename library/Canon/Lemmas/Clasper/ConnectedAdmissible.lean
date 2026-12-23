import Canon.Clasper.Graph

/-!
# Admissible connected claspers

A connected graph clasper, for example a tree clasper, is admissible if and only if it has at least
one disk-leaf.

## Main results

* `Clasper.GraphClasper.isAdmissible_iff_numDiskLeaves_pos`
-/

open Set
open scoped Manifold ContDiff

namespace Clasper.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A connected graph clasper is admissible if and only if it has a disk-leaf. -/
theorem isAdmissible_iff_numDiskLeaves_pos {G : GraphClasper o γ} (hG : IsConnected G.carrier) :
    G.IsAdmissible ↔ 0 < G.numDiskLeaves := by
  refine ⟨fun h => ?_, fun h x hx => ⟨⟨0, h⟩, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hG.nonempty
    obtain ⟨d, -⟩ := h x hx
    exact d.pos
  · rw [hG.isPreconnected.connectedComponentIn hx]
    exact fun y hy => .inl (.inl (.inr (mem_iUnion.2 ⟨_, hy⟩)))

end Clasper.GraphClasper
