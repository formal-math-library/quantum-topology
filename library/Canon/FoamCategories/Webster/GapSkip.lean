import Mathlib.Data.Fin.SuccPred

/-!
# Skipping two neighbouring places

A cup or a cap adds two neighbouring strands to a row. The other strands keep their order.

## Main definitions

* `FoamCat.Webster.gapSkip j`: the places of a row that is longer by the two places `j`, `j + 1`.
-/

namespace FoamCat.Webster

/-- The increasing map from the places of a row to those of a row with two more places, which
skips the places `j` and `j + 1`. -/
def gapSkip {l : ℕ} (j : Fin (l + 1)) : Fin l → Fin (l + 2) :=
  Fin.succAbove j.castSucc ∘ Fin.succAbove j

/-- The places left of the gap stay, the others move by two. -/
theorem gapSkip_val {l : ℕ} (j : Fin (l + 1)) (a : Fin l) :
    (gapSkip j a : ℕ) = if (a : ℕ) < j then (a : ℕ) else (a : ℕ) + 2 := by
  simp only [gapSkip, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> (simp_all; try omega)

end FoamCat.Webster
