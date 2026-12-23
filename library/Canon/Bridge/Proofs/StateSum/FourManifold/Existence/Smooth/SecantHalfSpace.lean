import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Secant

/-!
# Secant maps and half-spaces

For fine lattices the rounded points of a point of a compact set stay in a neighbourhood of the
set and in each face of the point, so the secant map has there the sign, for a linear function,
that the map has on the part of the face in the neighbourhood.

## Main results

* `Canon.eventually_roundedPoint_mem`
* `Canon.secantMap_nonneg`
-/

open Set MeasureTheory Filter Geometry
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {N : ℕ} {e : Fin N → E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For fine lattices the rounded points of the points of a compact set lie in a given
neighbourhood of it. -/
theorem eventually_roundedPoint_mem (he : IsVertexNumbering K e) {Z U : Set E} (hZ : IsCompact Z)
    (hZK : Z ⊆ K.space) (hU : IsOpen U) (hZU : Z ⊆ U) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ x ∈ Z, ∀ t : ℝ, roundedPoint K e n x t ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := hZ.exists_cthickening_subset_open hU hZU
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (∑ i, 2 * ‖e i‖)).eventually_lt_const hδ]
    with n hn hsmall
  refine ⟨hn, fun x hx t ↦ hδU (Metric.mem_cthickening_of_dist_le _ x δ _ hx ?_)⟩
  rw [dist_eq_norm]
  exact (norm_roundedPoint_sub_le he (t := t) hn (hZK hx)).trans hsmall.le

/-- The secant map is nonnegative for a linear function which is nonnegative at the values at
the rounded points. -/
theorem secantMap_nonneg [CompleteSpace F] (he : IsVertexNumbering K e) {n : ℕ} {x : E}
    (hx : x ∈ K.space) (ℓ : F →L[ℝ] ℝ) {u : E → F}
    (h : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ ℓ (u (roundedPoint K e n x t))) :
    0 ≤ ℓ (secantMap K e n u x) := by
  rw [secantMap, ← ℓ.intervalIntegral_comp_comm (intervalIntegrable_comp_roundedPoint he u hx)]
  refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (Real.volume_singleton (a := 1)))] with t ht ht1
  exact h t ⟨ht.1, ht.2.lt_of_ne ht1⟩

end Canon
