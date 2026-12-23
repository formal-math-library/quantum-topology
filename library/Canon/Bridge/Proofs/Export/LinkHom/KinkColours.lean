/-
Colours of points that agree at a first move, on the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkJoins
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours

/-!
# Colours that agree at a first move

Colours of the points of the diagrams before and after a curl is put in that agree at the points
that lie before and after the move at one place outside the hole agree at every point and its
image on the codes.

## Main results

* `Export.colour_kinkImage_of_actJoin`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Export

open ClarkMorrisonWalker
open BarNatan BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (kink strand)
open Canon.LinkHomology (PointColouring IsColoured)

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')

/-- **Colours that agree at the move agree at every point and its image.** -/
theorem colour_kinkImage_of_actJoin
    {k : PointColouring (D.composite (withActive (strand a) T) J ν hJ).linkCode}
    {k' : PointColouring (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode}
    (hk' : IsColoured (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode
      (Finset.univ.filter fun c =>
        (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.isPositive c = false) k')
    (hag : ∀ p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
      (Sum.inr (codePoint _ q)) → k' q = k p) (x) :
    k' (D.kinkImage T J ν hJ J' ν' hJ' x) = k x := by
  have outside : ∀ i, k' (D.kindPoint T J' ν' hJ' (outsideKind D T i)) =
      k (D.kindPoint T J ν hJ (outsideKind D T i)) := fun i =>
    hag _ _ (.inr (.inl ⟨i, congrArg Sum.inl (outsidePoint_eq D T J ν hJ i).symm,
      congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' i).symm⟩))
  rcases D.exists_generator T J ν hJ x with ⟨j, c, v, rfl⟩ | ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨z, rfl⟩
  · rw [D.kinkImage_dartSlot]
    exact outside (.inl ⟨j, c, v⟩)
  · rw [D.kinkImage_arcLoopNumber]
    exact outside (.inr (.inl l))
  · rw [D.kinkImage_pieceLoopNumber]
    exact outside (.inr (.inr ⟨j, l⟩))
  · have hP : ¬Canon.ClarkMorrisonWalker.IsDisorientedAt
        (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode
        (Finset.univ.filter fun c =>
          (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.isPositive c = false)
        (D.kinkCrossing T J' ν' hJ') := fun h => by
      simp [Canon.ClarkMorrisonWalker.IsDisorientedAt] at h
    refine (Canon.ClarkMorrisonWalker.colour_eq_of_cutSetoid hk'
      (D.cutSetoid_kinkImage T J ν hJ J' ν' hJ' hP (Sum.inl z))).trans (hag _ _ ?_)
    exact .inl ⟨_, _, z, rfl, rfl, (isAtMarkedPoint_iff D T J ν hJ _ z).2 (.inl rfl),
      (isAtMarkedPoint_iff D T J' ν' hJ' _ z).2 (.inl rfl)⟩

end Export

end
