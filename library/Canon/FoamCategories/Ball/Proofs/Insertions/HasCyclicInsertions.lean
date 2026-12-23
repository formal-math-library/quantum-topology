/-
Cyclic triangles are reached from descending arcs over a larger disc.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.CyclicTurn
import Canon.FoamCategories.Ball.Proofs.Insertions.Reroute
import Canon.FoamCategories.Ball.Proofs.RigidCyclic

/-!
# Cyclic insertions

A cyclic triangle is reached from arcs over a larger disc with a tail under everything and next to
the following arc, which a surface over that disc alone tucks away to descending arcs.

## Main results

* `FloerLinks.LocalMaps.hasCyclicInsertions`: **cyclic insertions exist.**
-/

noncomputable section

open Set

namespace FloerLinks.LocalMaps

open Canon Canon.LinkCobordism

/-- **Cyclic triangles are reached from descending arcs over a larger disc.** -/
theorem hasCyclicInsertions : HasCyclicInsertions := by
  intro X c r m A
  obtain ⟨L₁, T, r₁, comp, lo, hi, j, t, e, p, hlt, hgen₁, hfine, hreg, hgen, htrans, hinj, hrim,
    hK⟩ := A.exists_isTuckable X.drawing.generic
  obtain ⟨D, hD⟩ := hgen₁.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨X₀, S, hA₀, hS, hSreg, hcol⟩ := exists_rerouting (X := ⟨L₁, D, W⟩) hK
  exact ⟨⟨L₁, D, W⟩, T, r₁, X₀, S, hlt, hfine, hreg, hgen, htrans, hinj, hrim, hK.rim, hA₀, hS,
    hSreg, hcol⟩

end FloerLinks.LocalMaps

end
