/-
The graph-like vectors of lollipop combs in the standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombLevel
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopBasis
import Canon.Bridge.Proofs.GilmerMasbaum.StackingProduct
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel

/-!
# Graph-like vectors of combs

For a comb with loops `a j` and sticks `2 c j` the comb with the same sticks and path and loops
`c j` has its loop `j` multiplied `a j - c j` times by `z j + 2`, where `z j` is the loop round
the hole `j`.  Divided by `h` to the power `exponent` this is the vector of Gilmer and Masbaum.

## Main definitions

* `Canon.BHMVPlanar.loopVector`: the loop round one hole;
* `Canon.BHMVPlanar.LollipopPath.halve`: the comb with loops half its sticks;
* `Canon.BHMVPlanar.graphVector`: the product, without the power of `h`.
-/

noncomputable section

open Finset
open Canon.TL (truncatedCG colourPaths)

namespace Canon.BHMVPlanar

variable {m g : ℕ}

/-- The vector of the loop once round the hole `j`. -/
def loopVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0) (j : Fin g) : bhmvStateSpace ℂ A [g] :=
  rowVector A hδ (Pi.single j 1) (TL.stableStrands δ).cup

/-- The comb with the same sticks and path whose loops are half the sticks. -/
def LollipopPath.halve (x : LollipopPath (2 * m - 1) m g) : LollipopPath (2 * m - 1) m g :=
  ⟨(fun j => ⟨(x.1.2.1 j : ℕ) / 2, by
      have := (x.stick_spec j).2; have := (x.1.1 j).isLt; omega⟩, x.1.2.1, x.1.2.2), by
    refine ⟨fun j => ?_, x.2.2⟩
    have := (x.stick_spec j).1
    have := (x.stick_spec j).2
    have := (x.1.1 j).isLt
    simp only [truncatedCG]
    rw [if_pos (by omega)]⟩

/-- The comb with loops half the sticks, loop `j` multiplied `a j - c j` times by `z j + 2`. -/
def graphVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0) (x : LollipopPath (2 * m - 1) m g) :
    bhmvStateSpace ℂ A [g] :=
  (List.ofFn fun j : Fin g => (stateMul g ℂ A (loopVector A hδ j) + (2 : ℂ) • 1) ^
      ((x.1.1 j : ℕ) - (x.1.2.1 j : ℕ) / 2)).prod
    (lollipopVector A hδ x.halve)

/-- A comb is the vector of a row. -/
theorem lollipopVector_eq_rowVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0)
    (x : LollipopPath (2 * m - 1) m g) :
    lollipopVector A hδ x = rowVector A hδ (fun j => (x.1.1 j : ℕ))
      ((TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g) :=
  rfl

end Canon.BHMVPlanar

end
