/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LensMap

/-!
# Five points of the plane and the five quadrilaterals that omit one

Five points in convex position are the shadows of the five vertices of a move.  The quadrilaterals
that omit the first, the third and the fourth point make one side of the move, the two that omit
the second and the fifth the other.  Each is the image of the model tetrahedron under an affine map
that forgets one direction, with the vertices in the plane anticlockwise and the diagonal `02`
over the diagonal `13`.

## Main definitions

* `DefectTQFT.MoveBall.position`, `DefectTQFT.MoveBall.quad`: the points and the quadrilaterals.
* `DefectTQFT.MoveBall.place`, `DefectTQFT.MoveBall.quadSlope`: the affine map and its kernel.
* `DefectTQFT.MoveBall.quadDepth`, `DefectTQFT.MoveBall.pentagonDepth`: the least edge forms.

## Main results

* `DefectTQFT.MoveBall.place_eq_place_iff`: the fibres are lines of the slope.
* `DefectTQFT.MoveBall.exists_place`: the map covers the quadrilateral.
* `DefectTQFT.MoveBall.quadDepth_place_eq_zero`: the rim.
* `DefectTQFT.MoveBall.quadDepth_pos_cover`: each side covers the open pentagon.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary)

/-- The five points, anticlockwise. -/
def position : Fin 5 → ℝ × ℝ :=
  ![(4, 0), (2, 4), (-2, 3), (-2, -3), (2, -4)]

/-- The quadrilateral that omits a point: its vertices anticlockwise, the upper diagonal first. -/
def quad : Fin 5 → Fin 4 → Fin 5 :=
  ![![4, 1, 2, 3], ![4, 0, 2, 3], ![4, 0, 1, 3], ![0, 1, 2, 4], ![0, 1, 2, 3]]

/-- The direction that the affine map of a quadrilateral forgets. -/
def quadSlope : Fin 5 → ℝ × ℝ :=
  ![(1 / 14, 1 / 14), (1 / 18, -1 / 6), (-1 / 6, -1 / 8), (-1 / 8, -1 / 6), (-1 / 6, 1 / 18)]

/-- The affine map of the model tetrahedron onto a quadrilateral. -/
def place (l : Fin 5) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ∑ a, bary w a • position (quad l a)

/-- Twice the signed area of a point and an oriented segment. -/
def edgeForm (a b p : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- The form of an edge of a quadrilateral. -/
def sideForm (l : Fin 5) (a : Fin 4) (p : ℝ × ℝ) : ℝ :=
  edgeForm (position (quad l a)) (position (quad l (a + 1))) p

/-- The least form of the edges of a quadrilateral. -/
def quadDepth (l : Fin 5) (p : ℝ × ℝ) : ℝ :=
  min (min (sideForm l 0 p) (sideForm l 1 p)) (min (sideForm l 2 p) (sideForm l 3 p))

/-- The least form of the edges of the pentagon. -/
def pentagonDepth (p : ℝ × ℝ) : ℝ :=
  min (min (edgeForm (position 0) (position 1) p) (edgeForm (position 1) (position 2) p))
    (min (edgeForm (position 2) (position 3) p)
      (min (edgeForm (position 3) (position 4) p) (edgeForm (position 4) (position 0) p)))

theorem quad_injective (l : Fin 5) : Function.Injective (quad l) := by
  revert l
  decide

/-- The points of the quadrilateral are all but the omitted one. -/
theorem quad_ne (l : Fin 5) (a : Fin 4) : quad l a ≠ l := by
  revert l a
  decide

theorem isSlope_quadSlope (l : Fin 5) : IsSlope (quadSlope l) := by
  fin_cases l <;> norm_num [IsSlope, quadSlope, abs_div]

theorem continuous_place (l : Fin 5) : Continuous (place l) := by
  refine continuous_finsetSum _ fun a _ => ?_
  have : Continuous fun w => bary w a := by fin_cases a <;> simp [bary] <;> fun_prop
  fun_prop

theorem contDiff_place (l : Fin 5) : ContDiff ℝ ∞ (place l) := by
  refine ContDiff.sum fun a _ => ?_
  have : ContDiff ℝ ∞ fun w => bary w a := by fin_cases a <;> simp [bary] <;> fun_prop
  fun_prop

theorem place_along (l : Fin 5) (w : ℝ × ℝ × ℝ) (t : ℝ) :
    place l (along (quadSlope l) w t) = place l w := by
  fin_cases l <;>
    simp [place, Fin.sum_univ_four, quad, position, bary, along, quadSlope] <;>
    constructor <;> ring

/-- **The fibres are the lines of the slope.** -/
theorem place_eq_place_iff {l : Fin 5} {w w' : ℝ × ℝ × ℝ} :
    place l w = place l w' ↔ w' = along (quadSlope l) w (w'.2.2 - w.2.2) := by
  refine ⟨fun h => ?_, fun h => by rw [h, place_along]⟩
  fin_cases l <;>
    simp [place, Fin.sum_univ_four, quad, position, bary] at h <;>
    obtain ⟨h₁, h₂⟩ := h <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [along, quadSlope] <;> linarith

/-! ### The edge forms on a quadrilateral -/

theorem edgeForm_place (a b : ℝ × ℝ) (l : Fin 5) (w : ℝ × ℝ × ℝ) :
    edgeForm a b (place l w) = ∑ i, bary w i * edgeForm a b (position (quad l i)) := by
  have h := DualModel.sum_bary w
  simp only [Fin.sum_univ_four] at h
  simp only [edgeForm, place, Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * h

/-- The form of an edge vanishes at its two ends only, and is positive at the other vertices. -/
theorem sideForm_quad (l : Fin 5) (a i : Fin 4) :
    ((i = a ∨ i = a + 1) → sideForm l a (position (quad l i)) = 0) ∧
      (i = a + 2 ∨ i = a + 3 → 0 < sideForm l a (position (quad l i))) := by
  fin_cases l <;> fin_cases a <;> fin_cases i <;>
    simp [sideForm, edgeForm, quad, position] <;> norm_num

/-- An edge form on a quadrilateral is a positive combination of the two weights off the edge. -/
theorem sideForm_place (l : Fin 5) (a : Fin 4) (w : ℝ × ℝ × ℝ) :
    sideForm l a (place l w) =
      bary w (a + 2) * sideForm l a (position (quad l (a + 2))) +
        bary w (a + 3) * sideForm l a (position (quad l (a + 3))) := by
  have h₀ := (sideForm_quad l a a).1 (Or.inl rfl)
  have h₁ := (sideForm_quad l a (a + 1)).1 (Or.inr rfl)
  simp only [sideForm] at h₀ h₁ ⊢
  rw [edgeForm_place, ← Equiv.sum_comp (Equiv.addLeft a)]
  simp [Fin.sum_univ_four, h₀, h₁]

theorem sideForm_place_nonneg (l : Fin 5) (a : Fin 4) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    0 ≤ sideForm l a (place l w) := by
  rw [sideForm_place]
  exact add_nonneg (mul_nonneg (hw _) ((sideForm_quad l a _).2 (Or.inl rfl)).le)
    (mul_nonneg (hw _) ((sideForm_quad l a _).2 (Or.inr rfl)).le)

theorem quadDepth_place_nonneg (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    0 ≤ quadDepth l (place l w) :=
  le_min (le_min (sideForm_place_nonneg l 0 hw) (sideForm_place_nonneg l 1 hw))
    (le_min (sideForm_place_nonneg l 2 hw) (sideForm_place_nonneg l 3 hw))

theorem edgeForm_position_nonneg (i j : Fin 5) :
    0 ≤ edgeForm (position i) (position (i + 1)) (position j) := by
  fin_cases i <;> fin_cases j <;> simp [edgeForm, position] <;> norm_num

theorem pentagonDepth_place_nonneg (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    0 ≤ pentagonDepth (place l w) := by
  have h : ∀ i, 0 ≤ edgeForm (position i) (position (i + 1)) (place l w) := fun i => by
    rw [edgeForm_place]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (edgeForm_position_nonneg i _)
  exact le_min (le_min (h 0) (h 1)) (le_min (h 2) (le_min (h 3) (h 4)))

/-- **The rim**: over a point of an edge of the quadrilateral both depths vanish. -/
theorem quadDepth_place_eq_zero (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    quadDepth l (place l w) = 0 ↔ lowerDepth w = 0 ∧ upperDepth w = 0 := by
  have key : ∀ a, sideForm l a (place l w) = 0 ↔ bary w (a + 2) = 0 ∧ bary w (a + 3) = 0 :=
    fun a => by
      rw [sideForm_place, add_eq_zero_iff_of_nonneg
        (mul_nonneg (hw _) ((sideForm_quad l a _).2 (Or.inl rfl)).le)
        (mul_nonneg (hw _) ((sideForm_quad l a _).2 (Or.inr rfl)).le),
        mul_eq_zero_iff_right ((sideForm_quad l a _).2 (Or.inl rfl)).ne',
        mul_eq_zero_iff_right ((sideForm_quad l a _).2 (Or.inr rfl)).ne']
  rw [lowerDepth_eq, upperDepth_eq]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  have hmin : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (min x y = 0 ↔ x = 0 ∨ y = 0) := fun {x y} hx hy => by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      exact ⟨Or.inl, fun e => e.elim id fun e => le_antisymm (e ▸ h) hx⟩
    · rw [min_eq_right h]
      exact ⟨Or.inr, fun e => e.elim (fun e => le_antisymm (e ▸ h) hy) id⟩
  have n := fun a => sideForm_place_nonneg l a hw
  rw [quadDepth, hmin (le_min (n 0) (n 1)) (le_min (n 2) (n 3)), hmin (n 0) (n 1),
    hmin (n 2) (n 3), key, key, key, key, hmin (hw 0) (hw 2), hmin (hw 1) (hw 3)]
  simp only [show (0 + 2 : Fin 4) = 2 by rfl, show (0 + 3 : Fin 4) = 3 by rfl,
    show (1 + 2 : Fin 4) = 3 by rfl, show (1 + 3 : Fin 4) = 0 by rfl,
    show (2 + 2 : Fin 4) = 0 by rfl, show (2 + 3 : Fin 4) = 1 by rfl,
    show (3 + 2 : Fin 4) = 1 by rfl, show (3 + 3 : Fin 4) = 2 by rfl]
  tauto

/-- **The map covers the quadrilateral.** -/
theorem exists_place (l : Fin 5) {p : ℝ × ℝ} (hp : 0 ≤ quadDepth l p) :
    ∃ w ∈ solid, place l w = p := by
  set q := fun a => position (quad l a)
  simp only [quadDepth, le_min_iff] at hp
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hp
  change 0 ≤ edgeForm (q 0) (q 1) p at h₀
  change 0 ≤ edgeForm (q 1) (q 2) p at h₁
  change 0 ≤ edgeForm (q 2) (q 3) p at h₂
  change 0 ≤ edgeForm (q 3) (q 0) p at h₃
  have hd : 0 < edgeForm (q 0) (q 1) (q 2) ∧ 0 < edgeForm (q 0) (q 2) (q 3) := by
    fin_cases l <;> simp [q, edgeForm, quad, position] <;> norm_num
  -- a point with barycentric coordinates `b` in the model is over `∑ b • q`
  have key : ∀ b : Fin 4 → ℝ, (∀ a, 0 ≤ b a) → ∑ a, b a = 1 → ∑ a, b a • q a = p →
      ∃ w ∈ solid, place l w = p := fun b hb hs he => by
    have e : ∀ a, bary (∑ a, b a • DualModel.vertex a) a = b a := fun a => by
      simp [Fin.sum_univ_four] at hs
      fin_cases a <;> simp [bary, Fin.sum_univ_four, DualModel.vertex] <;> linarith
    exact ⟨∑ a, b a • DualModel.vertex a, fun a => (e a).symm ▸ hb a,
      (Finset.sum_congr rfl fun a _ => by rw [e]).trans he⟩
  rcases le_total (edgeForm (q 0) (q 2) p) 0 with h | h
  · refine key ![edgeForm (q 1) (q 2) p / edgeForm (q 0) (q 1) (q 2),
      -edgeForm (q 0) (q 2) p / edgeForm (q 0) (q 1) (q 2),
      edgeForm (q 0) (q 1) p / edgeForm (q 0) (q 1) (q 2), 0] ?_ ?_ ?_
    · intro a
      fin_cases a <;> simp <;> apply div_nonneg <;> linarith [hd.1]
    · simp [Fin.sum_univ_four, ← add_div, div_eq_one_iff_eq hd.1.ne']
      simp only [edgeForm]
      ring
    · have hne := hd.1.ne'
      simp [Fin.sum_univ_four]
      refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> simp only [edgeForm] <;> ring
  · refine key ![edgeForm (q 2) (q 3) p / edgeForm (q 0) (q 2) (q 3), 0,
      edgeForm (q 3) (q 0) p / edgeForm (q 0) (q 2) (q 3),
      edgeForm (q 0) (q 2) p / edgeForm (q 0) (q 2) (q 3)] ?_ ?_ ?_
    · intro a
      fin_cases a <;> simp <;> apply div_nonneg <;> linarith [hd.2]
    · simp [Fin.sum_univ_four, ← add_div, div_eq_one_iff_eq hd.2.ne']
      simp only [edgeForm]
      ring
    · have hne := hd.2.ne'
      simp [Fin.sum_univ_four]
      refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> simp only [edgeForm] <;> ring

/-- **Each side covers the open pentagon.** -/
theorem quadDepth_pos_cover {p : ℝ × ℝ} (hp : 0 < pentagonDepth p) :
    (0 < quadDepth 1 p ∨ 0 < quadDepth 4 p) ∧
      (0 < quadDepth 0 p ∨ 0 < quadDepth 2 p ∨ 0 < quadDepth 3 p) := by
  simp [pentagonDepth, edgeForm, position] at hp
  obtain ⟨⟨p₀, p₁⟩, p₂, p₃, p₄⟩ := hp
  simp [quadDepth, sideForm, edgeForm, quad, position]
  constructor
  · by_contra! h
    obtain ⟨h₁, h₄⟩ := h
    rcases le_total p.2 0 with hy | hy
    · linarith [h₁ ⟨by linarith, by linarith⟩ (by linarith)]
    · linarith [h₄ ⟨by linarith, by linarith⟩ (by linarith)]
  · by_contra! h
    obtain ⟨h₀, h₂, h₃⟩ := h
    rcases le_total p.1 1 with hx | hx
    · linarith [h₀ ⟨by linarith, by linarith⟩ (by linarith)]
    · rcases le_total p.2 0 with hy | hy
      · linarith [h₂ ⟨by linarith, by linarith⟩ (by linarith)]
      · linarith [h₃ ⟨by linarith, by linarith⟩ (by linarith)]

theorem continuous_edgeForm (a b : ℝ × ℝ) : Continuous (edgeForm a b) := by
  unfold edgeForm
  fun_prop

theorem continuous_quadDepth (l : Fin 5) : Continuous (quadDepth l) := by
  unfold quadDepth sideForm
  have := continuous_edgeForm
  fun_prop

theorem continuous_pentagonDepth : Continuous pentagonDepth := by
  unfold pentagonDepth
  have := continuous_edgeForm
  fun_prop

end DefectTQFT.MoveBall

end
