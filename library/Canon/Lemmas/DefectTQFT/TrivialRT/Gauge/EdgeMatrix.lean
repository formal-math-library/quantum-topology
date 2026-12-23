/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Expansion

/-!
# Changing the numbering of the sheets along an edge

If the numbering of the sheets along an edge is rotated and the rotations at its two ends are
corrected, the matrix of the edge does not change.

## Main results

* `DefectTQFT.GraphChoices.edgeMatrix_eq`: the matrix as that of a composite of linear maps;
* `DefectTQFT.GraphChoices.edgeMatrix_eq_of_rotated`: it does not see a rotation of the
  numbering along the edge.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

/-- Copairing vectors of equal sheets at equal indices agree. -/
theorem heq_copairingVec {s s' : Sheet k} (h : s = s') {i i' : ℕ} (hi : i = i') :
    HEq (s.surface.copairingVec i) (s'.surface.copairingVec i') := by
  subst h hi
  rfl

namespace GraphChoices

variable (c : GraphChoices K) (a : ∀ f : Flag K, Fin f.1.label.rank) (e : LineCell K)

/-- The matrix of an edge is that of the composite of the two rotations and the actions. -/
theorem edgeMatrix_eq (hh : e.label.IsSymmetry (c.turn e (head e)))
    (ht : e.label.IsSymmetry (c.turn e (tail e))) (y y' : ℕ) :
    c.edgeMatrix a e y y' =
      e.label.coord y (e.label.rotation _ hh
        (c.sheetsProd a e
          (e.label.rotation _ (ht.mul_left (e.label.size - 1)) (e.label.vec y')))) := by
  have h : ∀ i, ∑ j : Fin e.label.rank,
      e.label.coord i (c.sheetsProd a e (e.label.vec j)) *
        e.label.rotationEntry ((e.label.size - 1) * c.turn e (tail e)) j y' =
      e.label.coord i (c.sheetsProd a e
        (e.label.rotation _ (ht.mul_left (e.label.size - 1)) (e.label.vec y'))) := by
    intro i
    simp only [LineMultimodule.rotationEntry_of_isSymmetry (ht.mul_left (e.label.size - 1))]
    exact LineMultimodule.sum_coord_mul_coord ((e.label.coord i).comp (c.sheetsProd a e)) _
  rw [edgeMatrix, Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum, h, LineMultimodule.rotationEntry_of_isSymmetry hh]
  exact LineMultimodule.sum_coord_mul_coord
    ((e.label.coord y).comp (e.label.rotation _ hh).toLinearMap) _

/-- The matrix of an edge does not see a rotation of the numbering along it. -/
theorem edgeMatrix_eq_of_rotated (c' : GraphChoices K) {r : ℕ} (hr : e.label.IsSymmetry r)
    (hm : ∀ t, (c'.marking e).number t = (finRotate _ ^ r) ((c.marking e).number t))
    (hs : ∀ v ∈ e.cell, e.label.IsSymmetry (c.turn e v))
    (hs' : ∀ v ∈ e.cell, e.label.IsSymmetry (c'.turn e v))
    (ht : ∀ v ∈ e.cell,
      finRotate e.label.size ^ (c'.turn e v + r) = finRotate e.label.size ^ c.turn e v)
    (y y' : ℕ) : c'.edgeMatrix a e y y' = c.edgeMatrix a e y y' := by
  have hh := hs _ (head_mem e)
  have hh' := hs' _ (head_mem e)
  have htl := hs _ (tail_mem e)
  have htl' := hs' _ (tail_mem e)
  rw [edgeMatrix_eq c' a e hh' htl', edgeMatrix_eq c a e hh htl]
  have hback : finRotate e.label.size ^ ((e.label.size - 1) * c'.turn e (tail e)) =
      finRotate e.label.size ^ (r + (e.label.size - 1) * c.turn e (tail e)) := by
    apply mul_left_cancel (a := finRotate e.label.size ^ c'.turn e (tail e))
    rw [← pow_add, finRotate_pow_add_pred_mul, ← pow_add, ← Nat.add_assoc, pow_add,
      ht _ (tail_mem e), ← pow_add, finRotate_pow_add_pred_mul]
  have hsheet : ∀ i, HEq (c.sheetVec a e i) (c'.sheetVec a e ((finRotate _ ^ r) i)) := fun i =>
    heq_copairingVec (hr i).symm (congrArg (fun t => flagIndex a t e.cell) (congrArg Subtype.val
      (((c'.marking e).number.symm_apply_eq.2
        (by rw [hm, Equiv.apply_symm_apply])).symm :
          (c.marking e).number.symm i = (c'.marking e).number.symm ((finRotate _ ^ r) i))))
  rw [LineMultimodule.rotation_eq_of_pow_eq (htl'.mul_left _) (hr.add (htl.mul_left _)) hback,
    e.label.rotation_add r _ hr (htl.mul_left _) (hr.add (htl.mul_left _)),
    LinearEquiv.trans_apply, sheetsProd, sheetsProd,
    ← LineMultimodule.rotation_comp_prod_act hr _ _ hsheet,
    ← LineMultimodule.rotation_eq_of_pow_eq (hh'.add hr) hh (ht _ (head_mem e)),
    e.label.rotation_add _ r hh' hr (hh'.add hr), LinearEquiv.trans_apply]

end GraphChoices

end DefectTQFT
