/-
Descending arcs are reached from arcs with unlinked ends on a larger rim.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Enlarge
import Canon.FoamCategories.Ball.Proofs.Insertions.Fine
import Canon.FoamCategories.Ball.Proofs.Insertions.LevelledTurnExists
import Canon.FoamCategories.Ball.Proofs.Insertions.Surface
import Canon.FoamCategories.Ball.Proofs.Insertions.Twist
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.Lemmas.FloerLinks.Ball.Proofs.Insertions.TurnedArcs

/-!
# Insertions

Descending arcs over a disc are a core of descending arcs over a larger one.  Between the rims
their heights are levelled and their legs twisted into slots in which the ends of each arc are
neighbours; the curves stay embedded, so they trace a surface without critical points, which
changes nothing over the disc, and a small shift makes it fine.

## Main results

* `FloerLinks.LocalMaps.hasInsertions`: **insertions exist.**
-/

noncomputable section

open Set

namespace FloerLinks.LocalMaps

open Canon Canon.LinkCobordism

/-- **Descending arcs are reached from arcs with unlinked ends.** -/
theorem hasInsertions : HasInsertions := by
  intro X c r m A
  obtain ⟨r₂, A₂, -, -, -, hC⟩ := A.exists_enlarged one_pos
  obtain ⟨r₁, R, V, φ, hT⟩ := Canon.Link.DescendingArcs.exists_isTwist X.drawing.generic A₂ hC
    Canon.Link.DescendingArcs.layerOrder_injective
  obtain ⟨μ, G, hG⟩ := A₂.exists_isLevelledTurn hC (hT.lt₁.le.trans hT.lt.le) hT.lt₂ hT.contDiff
    hT.periodic hT.eq_zero
  have hM := hG.isTurnMotion hT.contDiff fun i s hd => hT.eq_zero i s fun h => hd.not_gt h.1
  have hsurf := hM.exists_surface (f := fun τ => τ) contDiff_id X.drawing.generic hC.rim_crossed
  rw [show hM.linkAt 0 = hG.startLink from rfl, hM.linkAt_eq (τ := 1) hG.finish] at hsurf
  obtain ⟨S, -, hreg, hgen, htrans, hinj⟩ := hsurf
  have hgen₀ := hG.isGeneric_startLink hC hT X.drawing.generic
  obtain ⟨T, hfine, hregT, hgenT, htransT, hinjT⟩ := exists_isFine_of_regular hreg
    (IsSliceAt.isGenericOver_univ S.slice_zero hgen₀)
    (IsSliceAt.isGenericOver_univ S.slice_one X.drawing.generic)
    (isClosed_le (by fun_prop) continuous_const) hgen A.radius_pos htrans hinj
  obtain ⟨D, hD⟩ := hgen₀.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨A₁, k, e, σ, he, hσ, hlink⟩ := hG.exists_outerArcs hC hT
  exact ⟨⟨hG.startLink, D, W⟩, T, r₁, A₁, hT.lt₁, hfine, hregT, hgenT, htransT, hinjT,
    hG.nonempty_innerArcs hC hT, k, e, σ, he, hσ, hlink⟩

end FloerLinks.LocalMaps

end
