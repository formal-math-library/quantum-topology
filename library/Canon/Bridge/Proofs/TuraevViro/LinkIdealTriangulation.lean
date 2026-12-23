/-
Ideal triangulations of the exteriors of links.
-/
import Canon.Bridge.Proofs.TuraevViro.LinkRootedGluing
import Canon.Lemmas.Topology.TetrahedralGluing.MoveCuts
import Canon.Lemmas.Topology.TetrahedralGluing.TruncatedTetrahedra
import Canon.Lemmas.Topology.TetrahedralGluing.VertexRemoval

/-!
# Ideal triangulations of link exteriors

A rooted gluing whose space cut at the roots is the exterior of a tube of a link is joined by
moves to one all whose vertices are roots, and the moves keep that space.  So the exterior has an
ideal triangulation.

## Main results

* `Knot.Tube.exists_isIdeal_exterior`
-/

noncomputable section

open Metric
open scoped Manifold

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of every tube of a link of the 3-sphere with a component has an ideal
triangulation. -/
theorem exists_isIdeal_exterior (T : Tube L) (hn : 0 < n) :
    ∃ G : TuraevViro.GluedTetrahedra ↥T.exterior, G.IsIdeal := by
  obtain ⟨σ, K, S, hK, h0, ⟨e⟩⟩ := T.exists_isRooted_homeomorph_exterior hn
  obtain ⟨⟨σ', K', S'⟩, hmove, hK', -, hall⟩ :=
    TetrahedralGluing.exists_rootedEquivalent_forall_mem ⟨σ, K, S⟩ hK h0
  obtain ⟨f⟩ := hmove.nonempty_homeomorph_cut hK
  have := hK'.finite
  exact K'.exists_isIdeal_of_homeomorph (fun c => hall _ (K'.tail_cornerClass c))
    hK'.noReversedEdge (f.symm.trans e)

end Knot.Tube

end
