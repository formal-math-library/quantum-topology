/-
General position on a sphere: small sets of smooth maps miss points near any given point.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# General position on the unit sphere

The range of a `C¹` map from a space of dimension `d` has Hausdorff dimension at most `d`, and so
has the cone over it dimension at most `d + 1`.  Hence countably many `C¹` maps from a space of
dimension at most `dim E - 2` into `E` cannot cover any open piece of the unit sphere of `E`:
`GeneralPosition.exists_mem_sphere_notMem_range`.  For curves and for one-parameter families of
curves in the three-sphere this gives points of the sphere, as close as we wish to a given point,
that lie on none of the curves.
-/

open Set Module Metric

namespace GeneralPosition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The cone `{r • G y}` over the range of a `C¹` map `G : F → E` has Hausdorff dimension at most
`finrank F + 1`. -/
theorem dimH_range_smul_le {G : F → E} (hG : ContDiff ℝ 1 G) :
    dimH (range fun q : ℝ × F => q.1 • G q.2) ≤ (finrank ℝ F + 1 : ℕ) := by
  have h : ContDiff ℝ 1 fun q : ℝ × F => q.1 • G q.2 :=
    contDiff_fst.smul (hG.comp contDiff_snd)
  refine h.dimH_range_le.trans ?_
  rw [Module.finrank_prod, Module.finrank_self, add_comm]

/-- **General position on the unit sphere.** Let `G i : F → E` be countably many `C¹` maps from a
space of dimension at most `dim E - 2`. Then every point `x` of the unit sphere of `E` has, in any
neighbourhood, a point `p` of the unit sphere lying on none of the ranges of the `G i`. -/
theorem exists_mem_sphere_notMem_range [FiniteDimensional ℝ E] {ι : Type*} [Countable ι]
    {G : ι → F → E}
    (hG : ∀ i, ContDiff ℝ 1 (G i)) (hdim : finrank ℝ F + 1 < finrank ℝ E)
    {x : E} (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : E, ‖p‖ = 1 ∧ dist p x < δ ∧ ∀ i, p ∉ range (G i) := by
  -- the union of the cones over the ranges has dimension `< dim E`, so its complement is dense
  have hdimH : dimH (⋃ i, range fun q : ℝ × F => q.1 • G i q.2) < finrank ℝ E := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => dimH_range_smul_le (hG i)) ?_
    exact_mod_cast hdim
  have hdense := dense_compl_of_dimH_lt_finrank hdimH
  set ε : ℝ := min (δ / 2) (1 / 2) with hε
  have hεpos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨z, hz, hzx⟩ := hdense.exists_mem_open isOpen_ball (⟨x, mem_ball_self hεpos⟩ : (ball x ε).Nonempty)
  have hzx' : ‖z - x‖ < ε := by simpa [dist_eq_norm] using hzx
  have hnorm : |‖z‖ - 1| ≤ ‖z - x‖ := by
    have := abs_norm_sub_norm_le z x
    rwa [hx] at this
  have hzpos : 0 < ‖z‖ := by
    have h1 : ε ≤ 1 / 2 := min_le_right _ _
    have := abs_le.1 hnorm
    linarith
  refine ⟨‖z‖⁻¹ • z, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzpos.ne']
  · have h2 : ‖‖z‖⁻¹ • z - z‖ = |‖z‖ - 1| := by
      have : ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs]
      have h3 : ‖z‖⁻¹ - 1 = (1 - ‖z‖) / ‖z‖ := by field_simp
      rw [h3, abs_div, abs_of_pos (a := ‖z‖) hzpos, div_mul_cancel₀ _ hzpos.ne', abs_sub_comm]
    calc dist (‖z‖⁻¹ • z) x ≤ dist (‖z‖⁻¹ • z) z + dist z x := dist_triangle _ _ _
      _ = |‖z‖ - 1| + ‖z - x‖ := by rw [dist_eq_norm, dist_eq_norm, h2]
      _ ≤ ‖z - x‖ + ‖z - x‖ := by gcongr
      _ < ε + ε := by gcongr
      _ ≤ δ / 2 + δ / 2 := by gcongr <;> exact min_le_left _ _
      _ = δ := by ring
  · rintro i ⟨y, hy⟩
    apply hz
    refine mem_iUnion.2 ⟨i, ⟨(‖z‖, y), ?_⟩⟩
    simp only
    rw [hy, smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]

end GeneralPosition
