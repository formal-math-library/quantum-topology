/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.EdgeMatrix
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFactors
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSheets

/-!
# The maps of edges of lines with rotated numberings

The map of an edge is the product of the actions of the sheets between two rotations.  A rotation
of the numbering goes over to the rotations at the two ends.

## Main results

* `DefectTQFT.rotationMap_mul`: composite rotations.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open GraphChoices

variable {k : Type u} [Field k] {x : LineMultimodule k}

theorem rotationMap_of_isSymmetry {r : ℕ} (hr : x.IsSymmetry r) :
    rotationMap x r = (x.rotation r hr).toLinearMap :=
  dif_pos hr

/-- Rotations with one permutation have one map. -/
theorem rotationMap_eq_of_pow_eq {r s : ℕ} (hr : x.IsSymmetry r) (hs : x.IsSymmetry s)
    (h : finRotate x.size ^ r = finRotate x.size ^ s) : rotationMap x r = rotationMap x s := by
  rw [rotationMap_of_isSymmetry hr, rotationMap_of_isSymmetry hs,
    LineMultimodule.rotation_eq_of_pow_eq hr hs h]

/-- Composite rotations have composite maps. -/
theorem rotationMap_mul {r s : ℕ} (hr : x.IsSymmetry r) (hs : x.IsSymmetry s) :
    rotationMap x r * rotationMap x s = rotationMap x (r + s) := by
  rw [rotationMap_of_isSymmetry hr, rotationMap_of_isSymmetry hs,
    rotationMap_of_isSymmetry (hr.add hs), x.rotation_add r s hr hs (hr.add hs)]
  rfl

/-- A trivial rotation has the identity as its map. -/
theorem rotationMap_eq_one {r : ℕ} (hr : x.IsSymmetry r) (h : finRotate x.size ^ r = 1) :
    rotationMap x r = 1 := by
  rw [rotationMap_of_isSymmetry hr, x.rotation_eq_refl r hr h]
  rfl

variable (x) in
/-- The actions of all sheets at copairing vectors with given indices. -/
def sheetWord (b : Fin x.size → ℕ) : Module.End k x.carrier :=
  (List.ofFn fun i => x.act i ((x.sheet i).surface.copairingVec (b i))).prod

/-- A rotation passes through the actions of all sheets. -/
theorem rotationMap_mul_sheetWord {r : ℕ} (hr : x.IsSymmetry r) {b b' : Fin x.size → ℕ}
    (h : ∀ i, b' ((finRotate x.size ^ r) i) = b i) :
    rotationMap x r * sheetWord x b = sheetWord x b' * rotationMap x r := by
  rw [rotationMap_of_isSymmetry hr]
  exact LinearMap.ext fun v => LineMultimodule.rotation_comp_prod_act hr _ _
    (fun i => heq_copairingVec (hr i).symm (h i).symm) v

/-- Rotations that lead from two numberings to common ones at the ends. -/
theorem rotationMap_word_eq {r a b : ℕ} (hr : x.IsSymmetry r) (ha : x.IsSymmetry a)
    (hb : x.IsSymmetry b) {β β' : Fin x.size → ℕ}
    (h : ∀ i, β' ((finRotate x.size ^ r) i) = β i) :
    rotationMap x a * sheetWord x β' * rotationMap x ((x.size - 1) * b) =
      rotationMap x (a + r) * sheetWord x β * rotationMap x ((x.size - 1) * (b + r)) := by
  have hb' := hb.mul_left (x.size - 1)
  have hbr := (hb.add hr).mul_left (x.size - 1)
  have key : rotationMap x r * rotationMap x ((x.size - 1) * (b + r)) =
      rotationMap x ((x.size - 1) * b) := by
    rw [rotationMap_mul hr hbr]
    refine rotationMap_eq_of_pow_eq (hr.add hbr) hb' ?_
    rw [mul_add, add_comm _ ((x.size - 1) * r), ← add_assoc, pow_add,
      finRotate_pow_add_pred_mul, _root_.one_mul]
  rw [← rotationMap_mul ha hr, mul_assoc (rotationMap x a) (rotationMap x r),
    rotationMap_mul_sheetWord hr h, mul_assoc, mul_assoc, mul_assoc, key]

/-- Inserting the identity in coordinates between two maps. -/
theorem sum_coord_comp (i : ℕ) (f g : Module.End k x.carrier) (v : x.carrier) :
    ∑ j ∈ range x.rank, x.coord i (f (x.vec j)) * x.coord j (g v) = x.coord i ((f * g) v) := by
  rw [← Fin.sum_univ_eq_sum_range fun j => x.coord i (f (x.vec j)) * x.coord j (g v)]
  exact LineMultimodule.sum_coord_mul_coord ((x.coord i).comp f) (g v)

variable {K : StratifiedComplex (trivialRTLabel k) 0}

theorem IsHead.eq_head {e : LineCell K} {v : ℕ} (h : IsHead e v) : v = head e :=
  (eq_head_or_tail e h.1).resolve_right fun hv => not_isHead_tail e (hv ▸ h)

/-- The ends of an edge from a listing with positive sign. -/
theorem head_eq_of_natSign {e : LineCell K} {a b : ℕ} (he : e.cell = {a, b}) (hab : a ≠ b)
    (h : natSign K.orient [a, b] = 1) : head e = b ∧ tail e = a := by
  have hs : ([a, b] : List ℕ).toFinset = e.cell := by simp [he]
  have hb : IsHead e b := by
    refine ⟨by simp [he], ?_⟩
    rw [natSign, hs] at h
    rcases hab.lt_or_gt with hlt | hlt
    · have : inversions [a, b] = 0 := inversions_eq_zero (by simp [hlt.le])
      rw [this, pow_zero, _root_.mul_one] at h
      rw [he] at h
      simp [he, h, hlt.le]
    · have : inversions [a, b] = 1 := by simp [inversions, hlt]
      rw [this, pow_one, mul_neg, _root_.mul_one, neg_eq_iff_eq_neg] at h
      rw [he] at h
      simp [he, h, not_le.2 hlt]
  refine ⟨(IsHead.eq_head hb).symm, ?_⟩
  have ht := tail_mem e
  rw [he, mem_insert, mem_singleton] at ht
  exact ht.resolve_right fun ht => not_isHead_tail e (ht ▸ hb)

/-- The listing from the tail to the head is positive. -/
theorem natSign_tail_head (e : LineCell K) : natSign K.orient [tail e, head e] = 1 := by
  have hne := (head_ne_tail e).symm
  obtain h | h := Int.units_eq_one_or (natSign K.orient [tail e, head e])
  · exact h
  have hsw := natSign_map_swap K.orient (l := [tail e, head e]) (by simp [hne]) (a := tail e)
    (b := head e) (by simp) (by simp) hne
  simp only [List.map_cons, List.map_nil, Equiv.swap_apply_left, Equiv.swap_apply_right, h,
    neg_neg] at hsw
  exact absurd (head_eq_of_natSign (cell_eq_head_tail e) hne.symm hsw).1.symm hne

/-- A sheet is positive when the listing of the line followed by the sheet is positive. -/
theorem sheetSign_eq_natSign (e : LineCell K) (t : SurfaceCell K) {r : ℕ}
    (hr : r ∉ e.cell) (ht : t.cell = insert r e.cell) :
    sheetSign e t = natSign K.orient [tail e, head e, r] := by
  have hne := (head_ne_tail e).symm
  rw [sheetSign_eq e t hne ((cell_eq_head_tail e).trans (pair_comm _ _)) hr ht,
    natSign_tail_head, _root_.one_mul]

namespace GraphChoices

/-- The map of an edge in terms of the index on each flag. -/
theorem edgeMap_mk (c : GraphChoices K) (α : Slot → ℕ) {F : Finset ℕ} {x : LineMultimodule k}
    (h : K.label F = some ⟨1, x⟩) (h' : F.card + 0 = 2) :
    c.edgeMap α (LineCell.mk F x h h') =
      rotationMap x (c.turn (LineCell.mk F x h h') (head (LineCell.mk F x h h'))) *
        sheetWord x (fun i =>
          α (.inl (((c.marking (LineCell.mk F x h h')).number.symm i).1.cell, F))) *
        rotationMap x
          ((x.size - 1) * c.turn (LineCell.mk F x h h') (tail (LineCell.mk F x h h'))) :=
  rfl

end GraphChoices

end DefectTQFT
