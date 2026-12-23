/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Flip
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Moves

/-!
# The quadrilateral of a flip between two stages

When the tables before and after a valid flip triangulate at the same centres, the four corners
make a convex quadrilateral, cut by its two diagonals.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.signedCross`: the areas over the faces of a flip, signed.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.IsStage.cross_pos`: the turns of the triangles.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.signedCross_lowerFace`, `signedCross_upperFace`:
  the signed areas have the sign of the flip.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.exists_ratios`: the diagonals cut each other.
-/

open Function Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model

variable {n N : ℕ}

/-- Twice the area over the face opposite `j`, the sign changed over the two odd faces. -/
def signedCross (Q : Fin 4 → ℂ) (j : Fin 4) : ℝ :=
  bif DualModel.isUpper j then
    -cross (Q (j.succAbove 0)) (Q (j.succAbove 1)) (Q (j.succAbove 2))
  else cross (Q (j.succAbove 0)) (Q (j.succAbove 1)) (Q (j.succAbove 2))

/-- Two triangles with a common diagonal compare as their signed areas. -/
theorem cross_mul_cross (Q : Fin 4 → ℂ) : ∀ x y z u : Fin 4, x ≠ y → x ≠ z → x ≠ u → y ≠ z →
    y ≠ u → z ≠ u → cross (Q x) (Q y) (Q z) * cross (Q x) (Q z) (Q u) =
      signedCross Q u * signedCross Q y := by
  intro x y z u hxy hxz hxu hyz hyu hzu
  fin_cases x <;> fin_cases y <;> first
    | exact absurd rfl hxy
    | (fin_cases z <;> first
        | exact absurd rfl hxz
        | exact absurd rfl hyz
        | (fin_cases u <;> first
            | exact absurd rfl hxu
            | exact absurd rfl hyu
            | exact absurd rfl hzu
            | (simp [signedCross, DualModel.isUpper, Fin.succAbove, -mul_eq_mul_right_iff,
                  -mul_eq_mul_left_iff] <;> (unfold cross; ring))))

theorem cross_rotate (a b c : ℂ) : cross b c a = cross a b c := by
  simp [cross]
  ring

/-- The corners of a triangle of a stage turn as the triangle says. -/
theorem IsStage.cross_pos {c : Fin n → ℂ} {T : Fin N → Ordered (Vertex n)} (h : IsStage c T)
    (i : Fin N) : 0 < bif (T i).2 then
        -cross (position c ((T i).1 0)) (position c ((T i).1 1)) (position c ((T i).1 2))
      else cross (position c ((T i).1 0)) (position c ((T i).1 1)) (position c ((T i).1 2)) := by
  have hpos := h.area_pos i
  cases hr : (T i).2 <;>
    simp [area, anticlockwise, turnover, Equiv.swap_apply_def, cross, hr] at hpos ⊢ <;> linarith

/-- The signed areas over the faces before a flip are against its sign. -/
theorem Flip.signedCross_lowerFace {f : Flip (Vertex n) N} {T : Fin N → Ordered (Vertex n)}
    (hf : f.Valid T) {c : Fin n → ℂ} (h : IsStage c T) (b : Bool) :
    0 < bif f.positive then -signedCross (position c ∘ f.vertex) (lowerFace f.order b)
      else signedCross (position c ∘ f.vertex) (lowerFace f.order b) := by
  have := h.cross_pos (f.pair b)
  simp only [hf.eq_lower b, Flip.lower] at this
  simp only [signedCross]
  cases hp : f.positive <;> cases hu : DualModel.isUpper (lowerFace f.order b) <;>
    simp [hp, hu] at this ⊢ <;> linarith

/-- The signed areas over the faces after a flip follow its sign. -/
theorem Flip.signedCross_upperFace {f : Flip (Vertex n) N} {T : Fin N → Ordered (Vertex n)}
    (hf : f.Valid T) {c : Fin n → ℂ} (h' : IsStage c (f.apply T)) (b : Bool) :
    0 < bif f.positive then signedCross (position c ∘ f.vertex) (upperFace f.order b)
      else -signedCross (position c ∘ f.vertex) (upperFace f.order b) := by
  have := Flip.signedCross_lowerFace hf.back h' b
  rw [(f.back_faces b).1] at this
  cases hp : f.positive <;> simpa [Flip.back, hp] using this

/-- **A valid flip between two stages has a convex quadrilateral.** -/
theorem Flip.exists_ratios {f : Flip (Vertex n) N} {T : Fin N → Ordered (Vertex n)}
    (hf : f.Valid T) {c : Fin n → ℂ} (h : IsStage c T) (h' : IsStage c (f.apply T)) :
    ∃ r : Ratios,
      r.coeff 0 • position c (f.vertex (f.order 0)) +
          r.coeff 2 • position c (f.vertex (f.order 2)) =
        r.coeff 1 • position c (f.vertex (f.order 1)) +
          r.coeff 3 • position c (f.vertex (f.order 3)) := by
  set Q : Fin 4 → ℂ := position c ∘ f.vertex
  have hlo := Flip.signedCross_lowerFace hf h
  have hhi := Flip.signedCross_upperFace hf h'
  have hne : ∀ a b : Fin 4, a ≠ b → f.order a ≠ f.order b := fun a b hab =>
    f.order.injective.ne hab
  have prod : ∀ {a b : ℝ}, (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) → 0 < a * b :=
    fun {a b} => by
      rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact mul_pos ha hb
      · exact mul_pos_of_neg_of_neg ha hb
  refine Model.exists_ratios (P := fun i => Q (f.order i)) ?_ ?_
  · rw [cross_mul_cross Q _ _ _ _ (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))]
    refine prod ?_
    have h₁ := hhi true
    have h₂ := hhi false
    simp only [upperFace] at h₁ h₂
    cases hp : f.positive <;> simp [hp] at h₁ h₂
    · exact Or.inr ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, h₂⟩
  · have key := cross_mul_cross Q (f.order 1) (f.order 2) (f.order 3) (f.order 0)
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    rw [cross_rotate (Q (f.order 0)) (Q (f.order 1)) (Q (f.order 3)), mul_comm] at key
    rw [key]
    refine prod ?_
    have h₁ := hlo false
    have h₂ := hlo true
    simp only [lowerFace] at h₁ h₂
    cases hp : f.positive <;> simp [hp] at h₁ h₂
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
