/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.SmoothCells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PatternCells
import Canon.Lemmas.Analysis.SmoothSaturation

/-!
# The numbers of a drawn pattern and its tilts

A drawing of a pattern in the pentagon is given by the relabelling of the positions, a linear form
for the tilt of the middle level of each position, the rate of the height at each coupon and a
form for the direction from left to right at each level.  The tilt is the form about the middle
of the quadrilateral, saturated.  The forms are admissible when they make the height at each
coupon the vertical coordinate of the model at the given rate.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan`: the numbers, with `PatternPlan.tiltMap` and
  `PatternPlan.IsCoreTilt`.
* `DefectTQFT.MoveBall.cellSpread`: the plane part of the linear map of a cell.
* `DefectTQFT.MoveBall.faceSlot`: the corner of a quadrilateral at a place of a cell.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.isTilt_tiltMap`: the tilts are bounded and smooth.
* `DefectTQFT.MoveBall.PatternPlan.isCoreTilt_of_vertices`: admissibility on the vertices.
-/

open Set
open scoped ContDiff

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-- The value of a linear form of the plane. -/
def planForm (g v : ℝ × ℝ) : ℝ :=
  g.1 * v.1 + g.2 * v.2

theorem planForm_add (g v w : ℝ × ℝ) : planForm g (v + w) = planForm g v + planForm g w := by
  simp [planForm]
  ring

theorem planForm_smul (g v : ℝ × ℝ) (c : ℝ) : planForm g (c • v) = c * planForm g v := by
  simp [planForm]
  ring

theorem contDiff_planForm (g : ℝ × ℝ) : ContDiff ℝ ∞ (planForm g) := by
  unfold planForm
  fun_prop

/-- The place of a point of the model is the middle moved by the linear part. -/
theorem place_eq_add (l : Fin 5) (v : ℝ × ℝ × ℝ) : place l v = place l 0 + placeRate l v := by
  simpa using place_add_smul l 0 v 1

/-! ### The linear map of a cell -/

variable (o : Equiv.Perm (Fin 5)) (k : Fin 5)

theorem reslot_eq (w : ℝ × ℝ × ℝ) :
    reslot o k w = ∑ a, bary w (corner o k a) • vertex a :=
  rfl

theorem reslot_add (v w : ℝ × ℝ × ℝ) :
    reslot o k (v + w) = reslot o k v + reslot o k w := by
  have h : ∀ i, bary (v + w) i = bary v i + bary w i - 1 / 4 := fun i => by
    fin_cases i <;> simp [bary] <;> ring
  simp only [reslot_eq, h, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h0 : ∑ a : Fin 4, (1 / 4 : ℝ) • vertex a = 0 := by
    simp [Fin.sum_univ_four, vertex]
  rw [h0, sub_zero]

theorem reslot_smul (c : ℝ) (w : ℝ × ℝ × ℝ) : reslot o k (c • w) = c • reslot o k w := by
  have h : ∀ i, bary (c • w) i = c * bary w i + (1 - c) * (1 / 4) := fun i => by
    fin_cases i <;> simp [bary] <;> ring
  simp only [reslot_eq, h, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have h0 : ∑ a : Fin 4, vertex a = (0 : ℝ × ℝ × ℝ) := by
    simp [Fin.sum_univ_four, vertex]
  rw [h0, smul_zero, smul_zero, add_zero]

/-- The corner of the quadrilateral at a place of the cell that misses `k`. -/
def faceSlot (j : Fin 4) : Fin 4 :=
  (Equiv.ofBijective _ (corner_bijective o k)).symm j

@[simp] theorem corner_faceSlot (j : Fin 4) : corner o k (faceSlot o k j) = j :=
  Equiv.ofBijective_apply_symm_apply _ (corner_bijective o k) j

theorem faceSlot_corner (a : Fin 4) : faceSlot o k (corner o k a) = a :=
  Equiv.ofBijective_symm_apply_apply _ (corner_bijective o k) a

theorem reslot_vertex (j : Fin 4) : reslot o k (vertex j) = vertex (faceSlot o k j) := by
  rw [reslot_eq, Finset.sum_eq_single (faceSlot o k j) (fun a _ ha => ?_) (by simp)]
  · rw [corner_faceSlot, DualModel.bary_vertex, if_pos rfl, one_smul]
  · rw [DualModel.bary_vertex, if_neg (fun e => ha (by rw [e, faceSlot_corner])), zero_smul]

/-- The plane part of the linear map of the cell that misses `k`. -/
def cellSpread (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  placeRate (o.symm k) (reslot o k w)

theorem place_reslot (w : ℝ × ℝ × ℝ) :
    place (o.symm k) (reslot o k w) = place (o.symm k) 0 + cellSpread o k w :=
  place_eq_add _ _

theorem cellSpread_smul (c : ℝ) (w : ℝ × ℝ × ℝ) :
    cellSpread o k (c • w) = c • cellSpread o k w := by
  have h₁ := place_reslot o k (c • w)
  rw [reslot_smul] at h₁
  have h₂ := place_add_smul (o.symm k) 0 (reslot o k w) c
  rw [zero_add] at h₂
  rw [h₂] at h₁
  exact (add_left_cancel h₁).symm

theorem cellSpread_add (v w : ℝ × ℝ × ℝ) :
    cellSpread o k (v + w) = cellSpread o k v + cellSpread o k w := by
  simp only [cellSpread, placeRate, baryRate, reslot_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul]
  congr 1
  fin_cases a <;> simp [bary] <;> ring

/-! ### The numbers of a drawing -/

/-- **The numbers of a drawing of a pattern**, by position: where the places are, the forms of
the tilts, the rates of the height at the coupons and the forms from left to right. -/
structure PatternPlan where
  /-- The vertex at each position. -/
  places : Equiv.Perm (Fin 5)
  /-- The form of the tilt of the middle level at a position. -/
  tilt : Fin 5 → ℝ × ℝ
  /-- The rate of the height at the coupon of a position, signed as the cell. -/
  couponRate : Fin 5 → ℝ
  /-- The form from left to right at the level of a position. -/
  across : Fin 5 → ℝ × ℝ

/-- The range in which a tilt is linear. -/
def tiltRange : ℝ :=
  1 / 500

namespace PatternPlan

variable (plan : PatternPlan)

/-- The tilt of the middle level at a position. -/
def tiltMap (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  Real.smoothSaturation tiltRange (planForm (plan.tilt l) (p - place l 0))

theorem abs_tiltMap_le (l : Fin 5) (p : ℝ × ℝ) : |plan.tiltMap l p| ≤ 2 * tiltRange :=
  Real.smoothSaturation.abs_le (by norm_num [tiltRange]) _

theorem isTilt_tiltMap : IsTilt plan.tiltMap := fun l =>
  ⟨(Real.smoothSaturation.contDiff _).comp
      ((contDiff_planForm _).comp (contDiff_id.sub contDiff_const)),
    fun p => (plan.abs_tiltMap_le l p).trans (by norm_num [tiltRange, tiltBound])⟩

/-- **The tilts are admissible**: with the height of the untilted layer they make the vertical
coordinate of the model at the rate of the coupon. -/
def IsCoreTilt : Prop :=
  ∀ k w, planForm (plan.tilt (plan.places.symm k)) (cellSpread plan.places k w) +
      (reslot plan.places k w).2.2 / 200 = plan.couponRate (plan.places.symm k) * w.2.2

/-- Admissibility is a statement about the vertices. -/
theorem isCoreTilt_of_vertices
    (h : ∀ k j, planForm (plan.tilt (plan.places.symm k))
        (placeRate (plan.places.symm k) (vertex (faceSlot plan.places k j))) +
      (vertex (faceSlot plan.places k j)).2.2 / 200 =
        plan.couponRate (plan.places.symm k) * (vertex j).2.2) : plan.IsCoreTilt := by
  intro k w
  set φ : ℝ × ℝ × ℝ → ℝ := fun v => planForm (plan.tilt (plan.places.symm k))
      (cellSpread plan.places k v) + (reslot plan.places k v).2.2 / 200 -
        plan.couponRate (plan.places.symm k) * v.2.2 with hφ
  have hsmul : ∀ (c : ℝ) v, φ (c • v) = c * φ v := fun c v => by
    simp only [hφ, cellSpread_smul, planForm_smul, reslot_smul, Prod.smul_snd, smul_eq_mul]
    ring
  have hadd : ∀ v v', φ (v + v') = φ v + φ v' := fun v v' => by
    simp only [hφ, cellSpread_add, planForm_add, reslot_add, Prod.snd_add]
    ring
  have hv : ∀ j, φ (vertex j) = 0 := fun j => by
    simp only [hφ, cellSpread, reslot_vertex]
    linarith [h k j]
  suffices φ w = 0 by simp only [hφ] at this; linarith
  rw [← DualModel.sum_bary_smul_vertex w, Fin.sum_univ_four]
  simp only [hadd, hsmul, hv, mul_zero, add_zero]

end PatternPlan

end DefectTQFT.MoveBall

end
