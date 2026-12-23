/-
The disks between two pieces in a hole of a diagram.
-/
import Canon.Bridge.Proofs.BarNatan.SameCircles
import Canon.Lemmas.BarNatan.Genus

/-!
# Disks in a hole

The disks between two pieces in the hole `0`, and the circles of their boundary.

## Main definitions and results

* `BarNatan.Smoothing.sameCircle_of_circleStart_eq`: one disk, one circle;
* `BarNatan.OrientedPlanarArcCode.holeDisks`: the disks.
-/

namespace BarNatan

open CategoryTheory ArcDiagram

/-- Boundary points on one disk lie on one circle of the boundary curve. -/
theorem Smoothing.sameCircle_of_circleStart_eq {k : ℕ} {O O' : Smoothing k} {i j : Fin k}
    (h : O.circleStart O' i = O.circleStart O' j) : O.SameCircle O' i j := by
  have he := Smoothing.sameCircle_equivalence O O'
  rcases hi : O.circleStart O' i with _ | n
  · exact absurd (he.refl i) fun hh => by
      simpa [hh] using List.find?_eq_none.1 hi i (List.mem_finRange i)
  · have h₁ := List.find?_some hi
    have h₂ := List.find?_some (h ▸ hi : O.circleStart O' j = some n)
    exact he.trans (of_decide_eq_true h₁) (he.symm (of_decide_eq_true h₂))

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The disks between the two pieces in the hole `0`. -/
abbrev holeDisks : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
    (L'.smoothing (pieceState (withActive L' T) a' 0)) :=
  Cobordism.disks _ _

end OrientedPlanarArcCode

end BarNatan
