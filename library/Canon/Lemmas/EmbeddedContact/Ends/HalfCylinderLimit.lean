/-
The derivatives of holomorphic half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LongCylinderBounds

/-!
# The derivatives of half-cylinders

A holomorphic half-cylinder that converges to the cylinder over a closed orbit converges with its
derivative. The orbit need not be nondegenerate.

## Main result

* `EmbeddedContact.Ends.IsHalfCylinder.tendsto_fderiv`
-/

open Filter Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {u : ℝ × ℝ → ℝ × ℝ × ℂ}

/-- **The derivatives of a half-cylinder** tend to those of the cylinder over the orbit. -/
theorem IsHalfCylinder.tendsto_fderiv (hu : IsHalfCylinder K s₀ u) (hK : IsTubeStructure K)
    (e : ℝ × ℝ) :
    Tendsto (fun z => fderiv ℝ u z e) (comap Prod.fst atTop) (𝓝 (e.1, e.2, 0)) := by
  have h0 : ∀ᶠ z in comap Prod.fst atTop, s₀ < (z : ℝ × ℝ).1 :=
    (eventually_gt_atTop s₀).comap _
  have h1 : Tendsto (fun z => fderiv ℝ u z (0, 1)) (comap Prod.fst atTop) (𝓝 (0, 1, 0)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨ε, hε, h⟩ := exists_norm_fderiv_angle_sub_le hK (half_pos hη) one_pos
    have h1 := (Metric.tendsto_nhds.1 hu.tendsto ε hε).and h0
    obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1 h1)
    filter_upwards [(eventually_gt_atTop (S + 1)).comap Prod.fst] with z hz
    have h2 (y : ℝ × ℝ) (hy : |y.1| < 1) := hS (y + (z.1, 0)).1
      (by linarith [neg_abs_le y.1, show (y + (z.1, 0)).1 = y.1 + z.1 from rfl]) _ rfl
    have h3 : IsLongCylinder K ε 1 fun y => u (y + (z.1, 0)) := by
      refine ⟨hu.contDiffOn.comp (by fun_prop) fun y hy => (h2 y hy).2, fun y hy => ?_,
        fun s t hs => ?_, fun y hy => ?_⟩
      · rw [fderiv_comp_add_right]
        exact hu.holomorphic _ (h2 y hy).2
      · exact (congrArg u (by simp)).trans (hu.map_add_one _ _ (h2 (s, t) hs).2)
      · have h4 := (h2 y hy).1.le
        rw [dist_zero_right] at h4
        exact ⟨by simpa using (norm_fst_le _).trans h4, (le_max_right _ _).trans h4⟩
    have h4 := h 1 _ h3 (0, z.2) (by simp)
    rw [fderiv_comp_add_right] at h4
    have h5 : ((0, z.2) + (z.1, 0) : ℝ × ℝ) = z := by simp
    rw [h5] at h4
    exact (dist_eq_norm _ _).trans_lt (h4.trans_lt (half_lt_self hη))
  have h2 : Tendsto (fun z => fderiv ℝ u z (1, 0)) (comap Prod.fst atTop) (𝓝 (1, 0, 0)) := by
    have h3 : Tendsto (fun z => K (u z).2 - K ((u z).2.1, 0)) (comap Prod.fst atTop) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      obtain ⟨ε, hε, h⟩ := hK.exists_norm_sub_le (half_pos hη)
      filter_upwards [Metric.tendsto_nhds.1 hu.tendsto ε hε] with z hz
      rw [dist_zero_right] at hz ⊢
      exact (h (u z).2 ((le_max_right _ _).trans hz.le)).trans_lt (half_lt_self hη)
    have h4 := ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (h3.prodMk_nhds h1)).add
      (h1.snd_nhds.fst_nhds.neg.prodMk_nhds
        (h1.fst_nhds.prodMk_nhds (h1.snd_nhds.snd_nhds.const_mul Complex.I)))
    refine (h4.neg.congr' ?_).trans_eq (by simp)
    filter_upwards [h0] with z hz
    rw [← hK.apply_zero (u z).2.1]
    dsimp only [Function.comp_apply]
    rw [sub_apply, sub_add_cancel]
    exact (eq_neg_of_add_eq_zero_left (hu.holomorphic z hz)).symm
  have h3 := (h2.const_smul e.1).add (h1.const_smul e.2)
  simp only [← map_smul, ← map_add] at h3
  simpa using h3

end EmbeddedContact.Ends
