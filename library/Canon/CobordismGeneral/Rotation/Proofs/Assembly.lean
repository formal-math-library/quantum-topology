import Canon.CobordismGeneral.Rotation.Proofs.BandSigns
import Canon.CobordismGeneral.Rotation.Proofs.EndSigns
import Canon.CobordismGeneral.Rotation.Proofs.Kink
import Canon.CobordismGeneral.Rotation.Proofs.KinkCells
import Canon.CobordismGeneral.Rotation.Proofs.StrandSigns
import Canon.Lemmas.CobordismGeneral.Rotation.KinkArcs

/-!
# The sign of the full turn

In every sign reading of the framed bordisms in which the point is odd the full turn of the point
has the sign one: the cells of the kink turn it into the exchange of two odd bands.

## Main results

* `CobordismGeneral.Rotation.val_fullTurnLoop_eq_one`: that sign.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r : ℕ} (R : SignReading (PBordFrGamma (n + 2) (n + 2)))

/-- The first band of the circle has the parity of the point. -/
theorem parity_band_one (h : R.parity (PBordFrGamma.point (n + 2)) 0 = 1) :
    R.parity (m := 1) (K := objectLevel n)
      (ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.one 0) 0)
        (ArcFamily.areDisjoint_of_subsingleton _)) 0 = 1 := by
  have e : ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.one 0) 0)
      (ArcFamily.areDisjoint_of_subsingleton _) =
      straightTuple (fun _ : Fin 1 => firstArc le_rfl) fun _ => bandBox n :=
    (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
      band_zero_graph_eq_straight (FoldWeight.one 0) (v := fun _ => 1) (fun _ => le_rfl)
        fun s => (mix_const s 1).symm).trans
      (tuple_straightFamily_congr _ (funext fun d => (mixIntervals_zero fun _ => bandBox n d).symm)
        _ _)
  exact (congrArg (fun x => R.parity (m := 1) (K := objectLevel n) x 0) e).trans
    ((parity_straightCell R _ _).trans h)

/-- **The full turn has the sign one in every sign reading in which the point is odd.** -/
theorem val_fullTurnLoop_eq_one
    (hpoint : R.parity (m := 1) (K := op (zeroIndex (n + 2))) (PBordFrGamma.point (n + 2)) 0 = 1) :
    R.val (m := 1) (K := op (zeroIndex (n + 2))) (fullTurnLoop n).edge 0 = 1 := by
  rw [← straightSign_circle_bands R (bandBox n)]
  refine (R.kink_sign (lowerHom_sourceHom n) (lowerHom_targetHom n) (upperHom_targetHom n)
    (kinkCells n)
    (straightSign R lowStraight (lowBox n)) (straightSign R highStraight (highBox n))
    (straightSign R (firstArc zero_le_one) (bandBox n))
    (straightSign R (lastArc zero_le_one) (bandBox n))
    (straightSign R (firstArc le_rfl) (bandBox n)) (straightSign R (lastArc le_rfl) (bandBox n))
    ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · exact cellSign_kink_outer R
  · rw [← straightSign_lowStraight R]
    exact cellSign_lowerHalf_low R _
  · rw [← straightSign_highStraight R]
    exact cellSign_upperHalf_high R _
  · exact (congrArg (fun x => R.val (m := 1) (K := objectLevel n) x 0)
      ((kinkCells_lowerBands_last n).trans lastBand_eq_straightCell)).trans
      (val_straightCell R _ _ _ _)
  · exact (congrArg (fun x => R.val (m := 1) (K := objectLevel n) x 0)
      ((kinkCells_upperBands_first n).trans firstBand_eq_straightCell)).trans
      (val_straightCell R _ _ _ _)
  · rw [kinkCells_lowerMove_end, kinkCells_upperMove_end]
    exact R.cellSign_halves_cutCircle
  · rw [kinkCells_upperBands_end]
    exact parity_band_one R hpoint

end CobordismGeneral.Rotation

end
