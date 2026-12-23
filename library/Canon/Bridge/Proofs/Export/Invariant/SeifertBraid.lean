/-
The word of the older Seifert model and the surgery braid of Seifert type.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Export.Invariant.SeifertTrace
import Canon.Bridge.Proofs.Export.Surgery.SeifertBraid

/-!
# The word of the Seifert surgery braid

The surgery braid of Seifert type is spelled by the word of the older model.

## Main results

* `Export.mk_seifertWord`: the word spells the surgery braid.
-/

namespace Export

open Canon (seifertStrands)
open Canon.BraidLine (piecesWord seifertPieces)

/-- **The word of the older model spells the surgery braid of Seifert type.** -/
theorem mk_seifertWord (cs : List (List ℤ)) (h : ℕ) :
    Braid.BraidGroup.mk (seifertStrands cs h) (FreeGroup.mk (seifertWord cs h)) =
      seifertSurgeryBraid cs h := by
  apply (Bridge.Braid.groupEquiv (seifertStrands cs h)).injective
  have hn : cs.flatten.length + 2 * h < seifertStrands cs h := by
    simp only [seifertStrands]; omega
  have hw : Canon.BraidGroup.ofWord (seifertWord cs h) =
      Canon.BraidGroup.letterProd (seifertStrands cs h)
        (piecesWord 0 (seifertPieces cs h)).reverse := by
    rw [← Canon.BraidGroup.ofWord_toWord]
    simp [seifertWord, Canon.CableFormula.toWord, List.filterMap_reverse]
  rw [Braid.groupEquiv_mk, hw,
    Canon.BraidGroup.letterProd_piecesWord_seifertPieces cs h hn]
  exact (groupEquiv_seifertSurgeryBraid cs h).symm

end Export
