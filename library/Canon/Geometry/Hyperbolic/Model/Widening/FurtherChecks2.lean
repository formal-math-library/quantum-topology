import Canon.Geometry.Hyperbolic.Model

namespace PoincareBallOrthogonality

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The sphere of centre `c` and radius `r > 0` in a linear subspace `V` of dimension at least `2`
containing `c`, with `‖c‖² = 1 + r²`, meets the unit sphere: at `c / ‖c‖² + (r / ‖c‖) u`, for a unit
vector `u` of `V` orthogonal to `c`.
Catalogue: qt-def-poincar-disk-model. -/
theorem sphere_inter_unitSphere_nonempty (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : 2 ≤ Module.finrank ℝ V) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ V) {r : ℝ}
    (hr : 0 < r) (hcr : ‖c‖ ^ 2 = 1 + r ^ 2) :
    ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1).Nonempty := by
  have hle : (ℝ ∙ c) ≤ V := (Submodule.span_singleton_le_iff_mem c V).2 hc
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hle
  have hcn : 0 < ‖c‖ := by nlinarith [norm_nonneg c]
  have h1 : Module.finrank ℝ (ℝ ∙ c) = 1 := finrank_span_singleton (norm_pos_iff.1 hcn)
  have hpos : 0 < Module.finrank ℝ ↥((ℝ ∙ c)ᗮ ⊓ V) := by omega
  obtain ⟨⟨w, hwK⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hw : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hwc : ⟪c, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hwK.1
  have hwV : w ∈ V := hwK.2
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set s := ‖c‖ with hs
  set t := r / (s * ‖w‖) with ht
  refine ⟨(1 / s ^ 2) • c + t • w, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact V.add_mem (V.smul_mem _ hc) (V.smul_mem _ hwV)
  · have hsq : ‖(1 / s ^ 2) • c + t • w - c‖ ^ 2 = r ^ 2 := by
      have he : (1 / s ^ 2) • c + t • w - c = (1 / s ^ 2 - 1) • c + t • w := by
        rw [sub_smul, one_smul]; abel
      rw [he, norm_add_sq_real, inner_smul_left, inner_smul_right, hwc, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ht, ← hs]
      field_simp
      rw [hcr]
      ring
    rw [mem_sphere_iff_norm]
    nlinarith [norm_nonneg ((1 / s ^ 2) • c + t • w - c)]
  · have hsq : ‖(1 / s ^ 2) • c + t • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hwc, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ht, ← hs]
      field_simp
      rw [hcr]
      ring
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg ((1 / s ^ 2) • c + t • w)]

/-- A linear subspace `W` of dimension at least `1` meets the unit sphere: at `w / ‖w‖`, for a
nonzero vector `w` of `W`.
Catalogue: qt-def-poincar-disk-model. -/
theorem submodule_inter_unitSphere_nonempty (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : 1 ≤ Module.finrank ℝ W) :
    ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1).Nonempty := by
  have hpos : 0 < Module.finrank ℝ W := by omega
  obtain ⟨⟨w, hwW⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hw : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  exact ⟨‖w‖⁻¹ • w, W.smul_mem _ hwW, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)⟩

/-- An affine subspace `A` through `0` whose direction has dimension at least `1` meets the unit
sphere.
Catalogue: qt-def-poincar-disk-model. -/
theorem affineSubspace_inter_unitSphere_nonempty
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) (hA : 1 ≤ Module.finrank ℝ A.direction) :
    ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1).Nonempty := by
  obtain ⟨p, hpD, hp⟩ := submodule_inter_unitSphere_nonempty A.direction hA
  exact ⟨p, by simpa using AffineSubspace.vadd_mem_of_mem_direction hpD h0, hp⟩

end PoincareBallOrthogonality
