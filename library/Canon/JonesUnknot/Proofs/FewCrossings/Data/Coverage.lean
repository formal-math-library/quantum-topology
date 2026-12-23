/-
The rows cover the shadows with three to eight crossings.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.Data.RowsEightA
import Canon.JonesUnknot.Proofs.FewCrossings.Data.RowsEightB
import Canon.JonesUnknot.Proofs.FewCrossings.Data.RowsEightC
import Canon.JonesUnknot.Proofs.FewCrossings.Data.RowsEightD
import Canon.JonesUnknot.Proofs.FewCrossings.Data.RowsSeven
import Canon.JonesUnknot.Proofs.FewCrossings.Data.RowsSmall

/-!
# The rows cover the shadows with three to eight crossings

The pairings are visited depth first below their beginnings of length two.
-/

namespace ConjectureProofs.JonesUnknot

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

/-- The rows of the shadows with eight crossings, all parts. -/
def rowsEight : List Row := rowsEightA ++ rowsEightB ++ rowsEightC ++ rowsEightD

/-- The rows of `rowsEight` are checked. -/
theorem rowsEight_settle : rowsEight.all (rowTest 8) = true := by
  simp only [rowsEight, List.all_append, rowsEightA_settle, rowsEightB_settle,
    rowsEightC_settle, rowsEightD_settle, Bool.and_self]

/-- A table whose keys are covered from the beginnings of length two has all shadows. -/
theorem subset_of_covered {n : ℕ} {table : List Row} (hn : 2 ≤ 2 * n)
    (h : (pairingPrefixes (2 * n) 2).all (allCovers n (table.map Prod.fst) (2 * n - 2)) = true) :
    ∀ s ∈ allShadows n, s ∈ table.map Prod.fst :=
  subset_of_allCovers (2 * n - 2) 2 (by omega) (List.all_eq_true.1 h)

/-- Every shadow with three crossings has its row. -/
theorem allShadows_three_subset : ∀ s ∈ allShadows 3, s ∈ rowsThree.map Prod.fst :=
  subset_of_covered (by decide) (by decide +kernel)

/-- Every shadow with four crossings has its row. -/
theorem allShadows_four_subset : ∀ s ∈ allShadows 4, s ∈ rowsFour.map Prod.fst :=
  subset_of_covered (by decide) (by decide +kernel)

/-- Every shadow with five crossings has its row. -/
theorem allShadows_five_subset : ∀ s ∈ allShadows 5, s ∈ rowsFive.map Prod.fst :=
  subset_of_covered (by decide) (by decide +kernel)

/-- Every shadow with six crossings has its row. -/
theorem allShadows_six_subset : ∀ s ∈ allShadows 6, s ∈ rowsSix.map Prod.fst :=
  subset_of_covered (by decide) (by decide +kernel)

/-- Every shadow with seven crossings has its row. -/
theorem allShadows_seven_subset : ∀ s ∈ allShadows 7, s ∈ rowsSeven.map Prod.fst :=
  subset_of_covered (by decide) (by decide +kernel)

/-- Every shadow with eight crossings has its row. -/
theorem allShadows_eight_subset : ∀ s ∈ allShadows 8, s ∈ rowsEight.map Prod.fst :=
  subset_of_covered (by decide) (by decide +kernel)

end ConjectureProofs.JonesUnknot
