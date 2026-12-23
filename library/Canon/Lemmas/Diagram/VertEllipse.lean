/-
Ellipses in vertical planes.
-/
import Canon.Lemmas.Diagram.OfLink

/-!
# Ellipses in vertical planes

An ellipse in `ℝ³` with a horizontal and a vertical half axis, and the flat disc inside of it.

## Main definition and results

* `Diagram.vertEllipse`: the points of such an ellipse.
* `Diagram.mem_image_vertProj_vertEllipse`: its vertical projection is a segment.
* `Diagram.mem_convexHull_vertEllipse_diff_iff`: the points inside of it on its vertical axis.
-/

open Real Set

noncomputable section

namespace Diagram

/-- The points of the ellipse in a vertical plane over `p` with the half axes `u` and `r` and the
centre at the height `c`. -/
def vertEllipse (p u : EuclideanSpace ℝ (Fin 2)) (c r θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 + cos θ * u 0, p 1 + cos θ * u 1, c + sin θ * r]

variable {p u : EuclideanSpace ℝ (Fin 2)} {c r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The vertical projection of a point of an ellipse. -/
theorem vertProj_vertEllipse (p u : EuclideanSpace ℝ (Fin 2)) (c r θ : ℝ) :
    vertProj (vertEllipse p u c r θ) = p + cos θ • u := by
  ext k
  fin_cases k <;> simp [vertProj, vertEllipse]

/-- The vertical projection of an ellipse is a segment. -/
theorem mem_image_vertProj_vertEllipse {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ vertProj '' range (vertEllipse p u c r) ↔ ∃ a : ℝ, |a| ≤ 1 ∧ q = p + a • u := by
  constructor
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact ⟨cos θ, abs_cos_le_one θ, vertProj_vertEllipse p u c r θ⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨_, ⟨arccos a, rfl⟩, ?_⟩
    rw [vertProj_vertEllipse, cos_arccos (abs_le.1 ha).1 (abs_le.1 ha).2]

/-- The flat disc inside an ellipse lies over the same segment as the ellipse. -/
theorem vertProj_mem_of_mem_convexHull_vertEllipse
    (hx : x ∈ convexHull ℝ (range (vertEllipse p u c r))) :
    vertProj x ∈ vertProj '' range (vertEllipse p u c r) := by
  have h : vertProj '' range (vertEllipse p u c r) =
      AffineMap.lineMap p (p + u) '' Icc (-1 : ℝ) 1 := by
    ext q
    rw [mem_image_vertProj_vertEllipse]
    refine exists_congr fun a => ?_
    rw [mem_Icc, ← abs_le, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm,
      eq_comm (a := q)]
  rw [h]
  refine convexHull_min ?_ (((convex_Icc _ _).affine_image _).linear_preimage
    vertProjL.toLinearMap) hx
  exact fun y hy => h.subset (mem_image_of_mem vertProj hy)

/-- The flat disc inside an ellipse is not higher than the ellipse. -/
theorem abs_sub_le_of_mem_convexHull_vertEllipse
    (hx : x ∈ convexHull ℝ (range (vertEllipse p u c r))) :
    |x 2 - c| ≤ |r| := by
  have h : range (vertEllipse p u c r) ⊆
      EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) ⁻¹' Icc (c - |r|) (c + |r|) := by
    rintro _ ⟨θ, rfl⟩
    have : |sin θ * r| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg r) (abs_sin_le_one θ)
    obtain ⟨h1, h2⟩ := abs_le.1 this
    exact ⟨by simp [vertEllipse]; linarith, by simp [vertEllipse]; linarith⟩
  obtain ⟨h1, h2⟩ := convexHull_min h ((convex_Icc _ _).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap) hx
  exact abs_le.2 ⟨neg_le_sub_iff_le_add.2 (sub_le_iff_le_add.1 h1), sub_le_iff_le_add'.2 h2⟩

/-- On the vertical axis of an ellipse the points inside are those between the two ends. -/
theorem mem_convexHull_vertEllipse_diff_iff (hu : u ≠ 0) (hr : 0 < r) (hx : vertProj x = p) :
    x ∈ convexHull ℝ (range (vertEllipse p u c r)) \ range (vertEllipse p u c r) ↔
      |x 2 - c| < r := by
  have hmem : x ∈ range (vertEllipse p u c r) ↔ |x 2 - c| = r := by
    constructor
    · rintro ⟨θ, rfl⟩
      rw [vertProj_vertEllipse, add_eq_left, smul_eq_zero, or_iff_left hu] at hx
      have h3 : |sin θ| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sin_sq, hx]
        simp
      simp [vertEllipse, abs_mul, h3, abs_of_pos hr]
    · intro h
      rcases eq_or_eq_neg_of_abs_eq h with h | h
      · refine ⟨π / 2, eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩
        · rw [vertProj_vertEllipse, cos_pi_div_two, zero_smul, add_zero, hx]
        · simp [vertEllipse, ← h]
      · refine ⟨-(π / 2), eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩
        · rw [vertProj_vertEllipse, cos_neg, cos_pi_div_two, zero_smul, add_zero, hx]
        · simp [vertEllipse, ← h]
  constructor
  · rintro ⟨h1, h2⟩
    have := abs_sub_le_of_mem_convexHull_vertEllipse h1
    rw [abs_of_pos hr] at this
    exact this.lt_of_ne (hmem.not.1 h2)
  · intro h
    refine ⟨?_, hmem.not.2 h.ne⟩
    obtain ⟨h1, h2⟩ := abs_le.1 h.le
    have h3 : (c + r - x 2) / (2 * r) + (x 2 - c + r) / (2 * r) = 1 := by
      field_simp
      ring
    refine segment_subset_convexHull (mem_range_self (-(π / 2))) (mem_range_self (π / 2))
      ⟨(c + r - x 2) / (2 * r), (x 2 - c + r) / (2 * r), div_nonneg (by linarith) (by positivity),
        div_nonneg (by linarith) (by positivity), h3, ?_⟩
    subst hx
    ext k
    fin_cases k
    · simp [vertEllipse, vertProj, ← add_mul, h3]
    · simp [vertEllipse, vertProj, ← add_mul, h3]
    · simp [vertEllipse]
      field_simp
      ring

end Diagram
