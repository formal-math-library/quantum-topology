/-
Connectedness of the graph of cut systems: the proof.
-/
import Canon.Export.Surgery.CutSystemGraph.Statements
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.CutSystem.Proofs

/-!
# The graph of cut systems is connected

In positive genus this is part of the theorem of Hatcher and Thurston on the complex of cut
systems, and the sphere has just the empty cut system.
-/

open Surface

namespace Export

/-- The graph of cut systems of a closed surface is connected.

Route: the theorem of Hatcher and Thurston is taken from
`Surface.CutSystem.isSimplyConnectedWith_cells_proved`, which rests on the older path theorem
`Canon.CutVertex.exists_isPath` through the translation of cut systems in
`Canon.Bridge.Proofs.Surface.CutSystem`; departure: genus zero is done directly. -/
theorem cutSystemGraph_connected_proved {F : Type*} [TopologicalSpace F] {n : ℕ}
    (hF : Surface.IsOfType F n 0 0) : (Surface.CutSystem.moveGraph F n).Connected := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hF.connectedSpace
    have : Nonempty (CutSystem F 0) :=
      ⟨⟨∅, hF, Set.ncard_empty _, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        by simpa using isConnected_univ, by simp [Set.range_eq_empty]⟩⟩
    refine ⟨fun s t => ?_⟩
    rw [show s = t from CutSystem.ext <| by
      rw [(Set.ncard_eq_zero s.finite_curves).1 s.ncard_curves,
        (Set.ncard_eq_zero t.finite_curves).1 t.ncard_curves]]
  · exact (CutSystem.isSimplyConnectedWith_cells_proved hF hn).1

end Export
