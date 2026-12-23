/-
The Jones polynomial detects the unknot among the knots with at most eight crossings.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.Data.Coverage
import Canon.JonesUnknot.Proofs.SimpleDiagrams

/-!
# The Jones polynomial and the unknot up to eight crossings

A least word of a knot with Jones polynomial `1` has no colouring in two colours.  For three to
eight crossings moves then take it to fewer crossings, which a least word does not allow, so at
most two crossings are left.

This is the case of the bound `8` of
`JonesUnknot.isotopic_unknot_of_jones_eq_one_of_crossingNumber_le`, not a proof of it.
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

/-- **The Jones polynomial detects the unknot among the knots with at most eight crossings.** -/
theorem isotopic_unknot_of_jones_eq_one_of_crossingNumber_le_eight
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : K.IsotopicB L.toSphere) (hc : Knot.crossingNumber L ≤ 8)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (hV : LinkPoly.jones P o = 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨M, hKM, hPM⟩ := hP
  have hPL : P.IsDiagramOf o L :=
    hPM.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere (hKM.symm.trans hL))
  obtain hn | hn | hn | hn | hn | hn | hn :
      Knot.crossingNumber L ≤ 2 ∨ Knot.crossingNumber L = 3 ∨ Knot.crossingNumber L = 4 ∨
        Knot.crossingNumber L = 5 ∨ Knot.crossingNumber L = 6 ∨ Knot.crossingNumber L = 7 ∨
          Knot.crossingNumber L = 8 := by omega
  · exact isotopic_unknot_of_crossingNumber_le_two hL hn
  all_goals exfalso
  exacts [crossingNumber_ne_of_jones_eq_one (by decide) allShadows_three_subset
      (List.all_eq_true.1 rowsThree_settle) hL.symm hPL hV hn,
    crossingNumber_ne_of_jones_eq_one (by decide) allShadows_four_subset
      (List.all_eq_true.1 rowsFour_settle) hL.symm hPL hV hn,
    crossingNumber_ne_of_jones_eq_one (by decide) allShadows_five_subset
      (List.all_eq_true.1 rowsFive_settle) hL.symm hPL hV hn,
    crossingNumber_ne_of_jones_eq_one (by decide) allShadows_six_subset
      (List.all_eq_true.1 rowsSix_settle) hL.symm hPL hV hn,
    crossingNumber_ne_of_jones_eq_one (by decide) allShadows_seven_subset
      (List.all_eq_true.1 rowsSeven_settle) hL.symm hPL hV hn,
    crossingNumber_ne_of_jones_eq_one (by decide) allShadows_eight_subset
      (List.all_eq_true.1 rowsEight_settle) hL.symm hPL hV hn]

end ConjectureProofs.JonesUnknot
