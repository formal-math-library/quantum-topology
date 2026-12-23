/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PatternCells

/-!
# The relabellings of the three patterns and their signs

Three relabellings of the pentagon give the patterns `{1, 4}`, `{0, 1}` and `{3, 4}`.  In each of
them the reordering of the corners of a cell preserves or reverses the orientation as the sign
of the cell says, for the first sign `-`, `+`, `+`.

## Main definitions

* `DefectTQFT.MoveBall.placesOneFour`, `DefectTQFT.MoveBall.placesZeroOne`,
  `DefectTQFT.MoveBall.placesThreeFour`: the relabellings.

## Main results

* `DefectTQFT.MoveBall.fderiv_reslot`: the linear part of a reordering.
* `DefectTQFT.MoveBall.det3_reslot_oneFour`, `DefectTQFT.MoveBall.det3_reslot_zeroOne`,
  `DefectTQFT.MoveBall.det3_reslot_threeFour`: the signs.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex)

/-- The relabelling of the pattern `{1, 4}`. -/
def placesOneFour : Equiv.Perm (Fin 5) :=
  Equiv.refl _

/-- The relabelling of the pattern `{0, 1}`. -/
def placesZeroOne : Equiv.Perm (Fin 5) where
  toFun := ![2, 1, 3, 4, 0]
  invFun := ![4, 1, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The relabelling of the pattern `{3, 4}`. -/
def placesThreeFour : Equiv.Perm (Fin 5) where
  toFun := ![2, 4, 0, 1, 3]
  invFun := ![2, 3, 0, 4, 1]
  left_inv := by decide
  right_inv := by decide

theorem placesOneFour_mem (m : Fin 5) :
    placesOneFour m ∈ ({1, 4} : Finset (Fin 5)) ↔ layerSide m = false := by
  revert m
  decide

theorem placesZeroOne_mem (m : Fin 5) :
    placesZeroOne m ∈ ({0, 1} : Finset (Fin 5)) ↔ layerSide m = false := by
  revert m
  decide

theorem placesThreeFour_mem (m : Fin 5) :
    placesThreeFour m ∈ ({3, 4} : Finset (Fin 5)) ↔ layerSide m = false := by
  revert m
  decide

/-- The linear part of a reordering of the corners. -/
theorem fderiv_reslot (o : Equiv.Perm (Fin 5)) (l : Fin 5) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (reslot o l) w v = ∑ a, baryRate (corner o l a) v • vertex a := by
  have hd : DifferentiableAt ℝ (reslot o l) w :=
    (contDiff_reslot o l).differentiable (by simp) w
  rw [← hd.lineDeriv_eq_fderiv]
  refine HasLineDerivAt.lineDeriv ?_
  have h : (fun t : ℝ => reslot o l (w + t • v)) =
      fun t : ℝ => reslot o l w + t • ∑ a, baryRate (corner o l a) v • vertex a := by
    funext t
    simp only [reslot, slotPoint, bary_add_smul, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      smul_smul]
  show HasDerivAt (fun t : ℝ => reslot o l (w + t • v)) _ 0
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (∑ a, baryRate (corner o l a) v • vertex a)).const_add (reslot o l w)

/-- A reordering with given corners has the sign of their permutation. -/
theorem det3_reslot {σ : Bool} {i : Bool} {o : Equiv.Perm (Fin 5)} {l : Fin 5}
    (f : Fin 4 → Fin 4) (hf : corner o l = f) (b : Bool) (hb : cellSign σ i l = b)
    (h : 0 < (if b then (1 : ℝ) else -1) * det3 (∑ a, baryRate (f a) (1, 0, 0) • vertex a)
      (∑ a, baryRate (f a) (0, 1, 0) • vertex a) (∑ a, baryRate (f a) (0, 0, 1) • vertex a))
    (w : ℝ × ℝ × ℝ) : 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot o l) w (1, 0, 0)) (fderiv ℝ (reslot o l) w (0, 1, 0))
        (fderiv ℝ (reslot o l) w (0, 0, 1)) := by
  rw [fderiv_reslot, fderiv_reslot, fderiv_reslot, hb, hf]
  exact h

/-- **The signs of the pattern `{1, 4}`.** -/
theorem det3_reslot_oneFour (i : Bool) {l : Fin 5} (hl : l ∈ sideSet {1, 4} i)
    (w : ℝ × ℝ × ℝ) : 0 < (if cellSign false i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot placesOneFour l) w (1, 0, 0))
        (fderiv ℝ (reslot placesOneFour l) w (0, 1, 0))
        (fderiv ℝ (reslot placesOneFour l) w (0, 0, 1)) := by
  refine det3_reslot (![![3, 0, 1, 2], ![3, 0, 1, 2], ![3, 0, 1, 2], ![0, 1, 2, 3],
      ![0, 1, 2, 3]] l) (by clear hl; revert l; decide) (![false, false, false, true, true] l)
    (by revert i l; decide) ?_ w
  fin_cases l <;> (simp [baryRate, bary, vertex, det3, Fin.sum_univ_four]; norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail])

/-- **The signs of the pattern `{0, 1}`.** -/
theorem det3_reslot_zeroOne (i : Bool) {l : Fin 5} (hl : l ∈ sideSet {0, 1} i)
    (w : ℝ × ℝ × ℝ) : 0 < (if cellSign true i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot placesZeroOne l) w (1, 0, 0))
        (fderiv ℝ (reslot placesZeroOne l) w (0, 1, 0))
        (fderiv ℝ (reslot placesZeroOne l) w (0, 0, 1)) := by
  refine det3_reslot (![![1, 0, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 2, 1, 3],
      ![2, 1, 3, 0]] l) (by clear hl; revert l; decide) (![false, true, true, false, true] l)
    (by revert i l; decide) ?_ w
  fin_cases l <;> (simp [baryRate, bary, vertex, det3, Fin.sum_univ_four]; norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail])

/-- **The signs of the pattern `{3, 4}`.** -/
theorem det3_reslot_threeFour (i : Bool) {l : Fin 5} (hl : l ∈ sideSet {3, 4} i)
    (w : ℝ × ℝ × ℝ) : 0 < (if cellSign true i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot placesThreeFour l) w (1, 0, 0))
        (fderiv ℝ (reslot placesThreeFour l) w (0, 1, 0))
        (fderiv ℝ (reslot placesThreeFour l) w (0, 0, 1)) := by
  refine det3_reslot (![![2, 1, 3, 0], ![1, 3, 0, 2], ![2, 3, 0, 1], ![2, 3, 0, 1],
      ![3, 2, 0, 1]] l) (by clear hl; revert l; decide) (![true, false, true, true, false] l)
    (by revert i l; decide) ?_ w
  fin_cases l <;> (simp [baryRate, bary, vertex, det3, Fin.sum_univ_four]; norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail])

end DefectTQFT.MoveBall

end
