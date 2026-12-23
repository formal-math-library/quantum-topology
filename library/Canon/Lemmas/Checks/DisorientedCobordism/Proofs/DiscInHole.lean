/-
The circle of a disc in a third Reidemeister move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CopyCircles

/-!
# The circle of the disc lies in the hole

A surface with a disc component attached to a circle leads outside the hole of the move from every
point to its copy.  So the circle of the disc passes through no such point.

## Main results

* `ClarkMorrisonWalker.exists_hasDiscAt_and_avoidsOutside`: the circle of the disc lies in the hole.
-/

open BarNatan FurtherTheory Sum

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
    stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}

/-- **The circle of the disc lies in the hole**: of its diagram it passes through no point outside
the hole or on its edge. -/
theorem exists_hasDiscAt_and_avoidsOutside (hy : IsDiscSurface D T J ν hJ J' ν' hJ' a a' y) :
    ∃ Y c, y = DisCob.ofSurface Y ∧ Y.HasDiscAt c ∧
      (∀ u, c = inl (cycleAt _ _ a u) → AvoidsOutside D T J ν hJ u) ∧
      ∀ u, c = inr (cycleAt _ _ a' u) → AvoidsOutside D T J' ν' hJ' u := by
  obtain ⟨-, Y, hd, hj, ⟨k, hk, c, rfl, hc⟩, rfl⟩ := hy
  have hj := joinsCopies_iff.1 hj
  refine ⟨Y, c, rfl, ⟨hk, DisorientedSurface.dotsOn_eq_zero hd _, hc⟩, ?_, ?_⟩
  · rintro u rfl
    by_contra hu
    obtain ⟨w, hw⟩ := exists_isCopy (J' := J') (ν' := ν') (hJ' := hJ') hu
    exact inr_ne_inl (hc (inr _) (hj u w hw).symm)
  · rintro u rfl
    by_contra hu
    obtain ⟨w, hw⟩ := exists_isCopy (J' := J) (ν' := ν) (hJ' := hJ) hu
    exact inl_ne_inr (hc (inl _) (hj w u hw.symm))

end ClarkMorrisonWalker
