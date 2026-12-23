/-
Discs on a rim from acyclic patterns.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Exact
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.MainPart

/-!
# A disc from an acyclic pattern

An acyclic pattern whose paths in the pages and the boundary end at the points of a rim of a knot
gives a connected surface of discs and spheres on that rim, with at most as many interior points as
the pattern has points.

## Main results

* `LowDimensionalTopology.SheetPieces.exists_sheet`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex
open LowDimensionalTopology.Matching

namespace LowDimensionalTopology.SheetPieces

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {n : ℕ} [NeZero n]
  {R : Rim n}

/-- **An acyclic pattern gives a disc on its rim.** -/
theorem exists_sheet (D : SheetPieces P R) (hP : P.IsAcyclic) (hnc : D.IsNoncrossing)
    (hR : R.IsKnot) :
    ∃ S : Sheet R, S.IsSpherical ∧ S.IsConnected ∧ S.weight ≤ P.pts.card := by
  classical
  have : Fintype (R.Flag D.pts) := Fintype.ofFinite _
  obtain ⟨S, hS, hc, hw⟩ := (D.sheet hnc).exists_isSpherical_of_forall_exact (D.IsChosen hnc)
    (fun c h₀ h₂ hcl => D.exists_potential hP hnc c h₀ h₂ hcl) hR
  exact ⟨S, hS, hc, hw.trans D.card_pts_le⟩

end LowDimensionalTopology.SheetPieces
