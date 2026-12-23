/-
Moebius maps of positive determinant keep the cyclic order of the projective line.
-/
import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet

/-!
# The cyclic order of the projective line and Möbius maps

Three points of the projective line over the real numbers, spanned by the vectors `u`, `v` and
`w`, are in cyclic order exactly when `det (u, v) det (v, w) det (w, u)` is positive.  A matrix of
positive determinant changes this product by a positive factor, so it keeps the cyclic order.

## Main statements

* `ComplementaryLemmas.CyclicSet.sbtw_iff_lineDet_pos`: the cyclic order in terms of determinants.
* `ComplementaryLemmas.CyclicSet.sbtw_smul`: matrices of positive determinant keep the cyclic order.
-/

open Matrix OnePoint
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.CyclicSet

/-- A vector that spans the line of a point of the projective line. -/
def lineVector : OnePoint ℝ → ℝ × ℝ
  | ∞ => (1, 0)
  | (x : ℝ) => (x, 1)

/-- The determinant of the spanning vectors of two points. -/
def lineDet (a b : OnePoint ℝ) : ℝ :=
  (lineVector a).1 * (lineVector b).2 - (lineVector a).2 * (lineVector b).1

theorem lineDet_coe (x y : ℝ) : lineDet x y = x - y := by
  simp [lineDet, lineVector]

/-- The cyclic order of three numbers in terms of their differences. -/
theorem mul_sub_pos_iff (x y z : ℝ) :
    0 < (x - y) * (y - z) * (z - x) ↔ x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · rcases lt_trichotomy y z with hyz | rfl | hyz
      · exact .inl ⟨hxy, hyz⟩
      · simp at h
      · rcases lt_trichotomy z x with hzx | rfl | hzx
        · exact .inr (.inr ⟨hzx, hxy⟩)
        · simp at h
        · have := mul_pos (mul_pos (sub_pos.2 hxy) (sub_pos.2 hyz)) (sub_pos.2 hzx)
          nlinarith
    · simp at h
    · rcases lt_trichotomy y z with hyz | rfl | hyz
      · rcases lt_trichotomy z x with hzx | rfl | hzx
        · exact .inr (.inl ⟨hyz, hzx⟩)
        · simp at h
        · have := mul_pos (mul_pos (sub_pos.2 hxy) (sub_pos.2 hyz)) (sub_pos.2 hzx)
          nlinarith
      · simp at h
      · have := mul_pos (mul_pos (sub_pos.2 hxy) (sub_pos.2 hyz)) (sub_pos.2 (hyz.trans hxy))
        nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))
      nlinarith
    · have := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))
      nlinarith
    · have := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))
      nlinarith

/-- Three points are in cyclic order when the product of their three determinants is positive. -/
theorem sbtw_iff_lineDet_pos {a b c : OnePoint ℝ} :
    sbtw a b c ↔ 0 < lineDet a b * lineDet b c * lineDet c a := by
  show ((a.elim ⊤ (↑) : WithTop ℝ) < b.elim ⊤ (↑) ∧ (b.elim ⊤ (↑) : WithTop ℝ) < c.elim ⊤ (↑) ∨
    (b.elim ⊤ (↑) : WithTop ℝ) < c.elim ⊤ (↑) ∧ (c.elim ⊤ (↑) : WithTop ℝ) < a.elim ⊤ (↑) ∨
    (c.elim ⊤ (↑) : WithTop ℝ) < a.elim ⊤ (↑) ∧ (a.elim ⊤ (↑) : WithTop ℝ) < b.elim ⊤ (↑)) ↔ _
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> simp [lineDet, lineVector, mul_sub_pos_iff]

/-- A matrix sends the spanning vector of a point to a multiple of the spanning vector of its
image. -/
theorem exists_lineVector_smul (g : GL (Fin 2) ℝ) (a : OnePoint ℝ) :
    ∃ l : ℝ, l ≠ 0 ∧
      g 0 0 * (lineVector a).1 + g 0 1 * (lineVector a).2 = l * (lineVector (g • a)).1 ∧
      g 1 0 * (lineVector a).1 + g 1 1 * (lineVector a).2 = l * (lineVector (g • a)).2 := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    rw [← det_fin_two]
    exact g.det_ne_zero
  induction a using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite]
    split_ifs with h
    · refine ⟨g 0 0, fun h0 => hd (by simp [h, h0]), ?_⟩
      simp [lineVector, h]
    · refine ⟨g 1 0, h, ?_⟩
      simp [lineVector]
      field_simp
  | coe x =>
    rw [smul_some_eq_ite]
    split_ifs with h
    · refine ⟨g 0 0 * x + g 0 1, fun h0 => hd ?_, ?_⟩
      · linear_combination g 0 0 * h - g 1 0 * h0
      · simp [lineVector, h]
    · exact ⟨g 1 0 * x + g 1 1, h, by simp [lineVector, mul_div_cancel₀ _ h], by simp [lineVector]⟩

/-- A matrix multiplies the determinants of points by its own determinant, up to the scaling of
the spanning vectors. -/
theorem exists_lineDet_smul (g : GL (Fin 2) ℝ) :
    ∃ l : OnePoint ℝ → ℝ, (∀ a, l a ≠ 0) ∧
      ∀ a b, l a * l b * lineDet (g • a) (g • b) = g.det.val * lineDet a b := by
  choose l hl h1 h2 using exists_lineVector_smul g
  refine ⟨l, hl, fun a b => ?_⟩
  have hd : g.det.val = g 0 0 * g 1 1 - g 0 1 * g 1 0 := det_fin_two _
  rw [hd]
  calc l a * l b * lineDet (g • a) (g • b) =
      l a * (lineVector (g • a)).1 * (l b * (lineVector (g • b)).2) -
        l a * (lineVector (g • a)).2 * (l b * (lineVector (g • b)).1) := by
        unfold lineDet
        ring
    _ = _ := by
        rw [← h1, ← h1, ← h2, ← h2, lineDet]
        ring

/-- A matrix of positive determinant keeps the cyclic order of the projective line. -/
theorem sbtw_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {a b c : OnePoint ℝ} :
    sbtw (g • a) (g • b) (g • c) ↔ sbtw a b c := by
  obtain ⟨l, hl, h⟩ := exists_lineDet_smul g
  have key : (l a * l b * l c) ^ 2 *
      (lineDet (g • a) (g • b) * lineDet (g • b) (g • c) * lineDet (g • c) (g • a)) =
      g.det.val ^ 3 * (lineDet a b * lineDet b c * lineDet c a) := by
    linear_combination
      l b * l c * lineDet (g • b) (g • c) * (l c * l a * lineDet (g • c) (g • a)) * h a b +
      g.det.val * lineDet a b * (l c * l a * lineDet (g • c) (g • a)) * h b c +
      g.det.val * lineDet a b * (g.det.val * lineDet b c) * h c a
  have hp : 0 < (l a * l b * l c) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (hl a) (hl b)) (hl c))
  rw [sbtw_iff_lineDet_pos, sbtw_iff_lineDet_pos, ← mul_pos_iff_of_pos_left hp, key,
    mul_pos_iff_of_pos_left (pow_pos hg 3)]

end ComplementaryLemmas.CyclicSet
