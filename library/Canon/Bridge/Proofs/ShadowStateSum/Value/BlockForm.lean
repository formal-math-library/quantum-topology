import Canon.Bridge.Proofs.ShadowStateSum.Rows.Shape
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.ShiftWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm

/-!
# The crossing forms of the blocks of a shadow

Only crosses and shifts cross. Where nothing flows out of their first finger the product of two
crossed coordinates is a combination of squares, so the form of a block is that of its half turns.

## Main results

* `Canon.ShadowRow.RowData.wordForm_block`: the form of a block of one of the six shapes.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture

variable {τ : Type} (z : τ → ℝ)

theorem wordForm_cupsWord : ∀ s : List (TangleEnd τ),
    wordForm z (cupsWord s : List (Slice τ (NoCoupon τ))) = 0
  | [] => rfl
  | a :: s => by simp [cupsWord, wordForm_cupsWord s, Slice.crossingForm]

theorem flux_flip (a : TangleEnd τ) : flux z [a.flip] = -flux z [a] := by
  obtain ⟨c, _ | _⟩ := a <;> simp [TangleEnd.flip]

/-- The used arcs of a shape, the shallowest first. -/
def RowShape.arcList : RowShape → List (Fin 10)
  | .theta _ _ | .cross _ _ _ | .circle => [0, 1, 2]
  | .mid | .shift => [0, 1, 2, 3]
  | .bar => [0, 2, 1, 3, 4]

namespace RowData

variable {ν σ : Type} (R : RowData ν σ τ) (ξ : ν) {s : RowShape} {b : Fin 10 → Bool}

/-- The order of the arcs of a shape, the shallowest first. -/
theorem arcOrder_eq (hP : R.pattern ξ = s.pattern.turn b)
    (hJ : ∀ j, j ∈ R.usedArcs ξ ↔ (j : ℕ) < s.arcCount) :
    R.arcOrder ξ = s.arcList := by
  have hf : (List.finRange 10).filter (· ∈ R.usedArcs ξ) =
      (List.finRange 10).filter fun j : Fin 10 => decide ((j : ℕ) < s.arcCount) :=
    List.filter_congr fun j _ => decide_eq_decide.2 (hJ j)
  have h3 : (List.finRange 10).filter (fun j : Fin 10 => decide ((j : ℕ) < 3)) = [0, 1, 2] := by
    decide
  have h4 : (List.finRange 10).filter (fun j : Fin 10 => decide ((j : ℕ) < 4)) =
      [0, 1, 2, 3] := by decide
  have h5 : (List.finRange 10).filter (fun j : Fin 10 => decide ((j : ℕ) < 5)) =
      [0, 1, 2, 3, 4] := by decide
  rw [arcOrder, hf, hP]
  cases s with
  | bar =>
    rw [show RowShape.bar.arcCount = 5 from rfl, h5]
    simp [List.mergeSort, List.MergeSort.Internal.splitInTwo, RowShape.pattern, barPattern,
      BlockPattern.turn, RowShape.arcList]
  | theta a c =>
    rw [show (RowShape.theta a c).arcCount = 3 from rfl, h3]
    exact List.mergeSort_of_pairwise (by
      simp only [RowShape.pattern, BlockPattern.turn, thetaPattern]
      cases a <;> cases c <;> simp [thetaRank])
  | cross h a c =>
    rw [show (RowShape.cross h a c).arcCount = 3 from rfl, h3]
    exact List.mergeSort_of_pairwise (by
      simp only [RowShape.pattern, BlockPattern.turn, crossPattern]
      cases a <;> cases c <;> simp [thetaRank])
  | circle =>
    rw [show RowShape.circle.arcCount = 3 from rfl, h3]
    exact List.mergeSort_of_pairwise (by
      simp only [RowShape.pattern, BlockPattern.turn, circlePattern]; simp)
  | mid =>
    rw [show RowShape.mid.arcCount = 4 from rfl, h4]
    exact List.mergeSort_of_pairwise (by
      simp only [RowShape.pattern, BlockPattern.turn, thetaMidPattern]; simp)
  | shift =>
    rw [show RowShape.shift.arcCount = 4 from rfl, h4]
    exact List.mergeSort_of_pairwise (by
      simp only [RowShape.pattern, BlockPattern.turn, shiftPattern]; simp)

/-- **The form of a block** of one of the six shapes: that of its half turns, where nothing flows
out of the first finger of a shape with crossings. -/
theorem wordForm_block (hP : R.pattern ξ = s.pattern.turn b)
    (hJ : ∀ j, j ∈ R.usedArcs ξ ↔ (j : ℕ) < s.arcCount)
    (hflux : ∀ i, s.halves i ≠ 0 → ∑ j with ((j : Fin 10) : ℕ) < s.arcCount,
      flux z [(R.arcLabel ξ j, b j)] = 0) :
    wordForm z (R.block ξ).slices =
      ∑ j, (s.halves j : ℝ) / 2 * z (R.arcLabel ξ j) ^ 2 := by
  set c := R.arcLabel ξ
  have hsq : ∀ j, z (c j) ^ 2 = flux z [turnedStart c b j] ^ 2 := fun j => by
    simp only [flux_cons, flux_nil, turnedStart]
    cases b j <;> simp
  have hslices : (R.block ξ).slices = (stapleWord (R.pattern ξ) c (R.arcOrder ξ) :
      SlicedTangle τ (NoCoupon τ) _ _).slices := rfl
  rw [hslices, R.arcOrder_eq ξ hP hJ, hP, Finset.sum_congr rfl fun j _ => by rw [hsq j]]
  have h3 : (Finset.univ.filter fun j : Fin 10 => (j : ℕ) < 3) = {0, 1, 2} := by decide
  have h4 : (Finset.univ.filter fun j : Fin 10 => (j : ℕ) < 4) = {0, 1, 2, 3} := by decide
  cases s with
  | theta a a' =>
    simp [RowShape.arcList, RowShape.pattern, slices_stapleWord_theta, wordForm_cupsWord,
      RowShape.halves]
  | circle =>
    simp [RowShape.arcList, RowShape.pattern, slices_stapleWord_circle, circleSlices,
      Slice.crossingForm, RowShape.halves]
  | mid =>
    simp [RowShape.arcList, RowShape.pattern, slices_stapleWord_thetaMid, thetaMidSlices,
      Slice.crossingForm, RowShape.halves]
  | bar =>
    simp [RowShape.arcList, RowShape.pattern, slices_stapleWord_bar, barSlices,
      Slice.crossingForm, RowShape.halves]
  | cross high a a' =>
    have h := hflux 0 (by cases high <;> simp [RowShape.halves])
    replace h : ∑ j ∈ ({0, 1, 2} : Finset (Fin 10)), flux z [turnedStart c b j] = 0 := h3 ▸ h
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    cases high <;>
      simp [RowShape.arcList, RowShape.pattern, slices_stapleWord_crossLow,
        slices_stapleWord_crossHigh, crossLowSlices, crossHighSlices, Slice.crossingForm,
        RowShape.halves, Fin.sum_univ_succ, flux_flip, -flux_cons]
    · rw [show flux z [turnedStart c b 2] =
        -(flux z [turnedStart c b 0] + flux z [turnedStart c b 1]) by linarith]
      ring
    · rw [show flux z [turnedStart c b 0] =
        -(flux z [turnedStart c b 1] + flux z [turnedStart c b 2]) by linarith]
      ring
  | shift =>
    have h := hflux 3 (by decide)
    replace h : ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 10)), flux z [turnedStart c b j] = 0 :=
      h4 ▸ h
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    simp [RowShape.arcList, RowShape.pattern, slices_stapleWord_shift, shiftSlices,
      Slice.crossingForm, RowShape.halves, Fin.sum_univ_succ, flux_flip, -flux_cons]
    rw [show flux z [turnedStart c b 0] = -(flux z [turnedStart c b 1] +
      flux z [turnedStart c b 2] + flux z [turnedStart c b 3]) by linarith]
    ring

end RowData

end Canon.ShadowRow

end
