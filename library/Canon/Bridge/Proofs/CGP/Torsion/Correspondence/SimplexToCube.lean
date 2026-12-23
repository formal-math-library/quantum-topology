/-
The two radial parametrisations of the cube by the simplex.
-/
import Canon.Lemmas.Topology.SimplexToClosedBall
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex

/-!
# The two radial parametrisations agree

`stdSimplex.toClosedBall` rescales the barycentric chart by gauges, `Canon.simplexToCube` by an
explicit formula.  They are the same map, so singular simplices of cells are the same in the two
parts of the library.

## Main results

* `stdSimplex.gauge_chartRegion_barycentricChart`: the gauge of the simplex in coordinates.
* `stdSimplex.toClosedBall_eq_simplexToCube`: the two maps agree.
-/

noncomputable section

open Set Metric

namespace stdSimplex

variable {n : ℕ}

/-- The gauge of the simplex in barycentric coordinates: the largest defect of a coordinate. -/
theorem gauge_chartRegion_barycentricChart (t : stdSimplex ℝ (Fin (n + 1))) :
    gauge (chartRegion n) (barycentricChart n t) = Canon.simplexGauge n t := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set g := Canon.simplexGauge n t with hgdef
  have hle : ∀ i, 1 - ((n : ℝ) + 1) * t.1 i ≤ g := fun i =>
    Finset.le_sup' (fun i : Fin (n + 1) => 1 - ((n : ℝ) + 1) * t.1 i) (Finset.mem_univ i)
  have hsum := t.2.2
  rcases (Canon.simplexGauge_nonneg n t).eq_or_lt with h0 | hg
  · have hall : ∀ i, t.1 i = ((n : ℝ) + 1)⁻¹ := by
      have hge : ∀ i, 0 ≤ ((n : ℝ) + 1) * t.1 i - 1 := fun i => by
        have := hle i; linarith
      have hs : ∑ i, (((n : ℝ) + 1) * t.1 i - 1) = 0 := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hge i).1 hs i (Finset.mem_univ i)
      exact eq_inv_of_mul_eq_one_right (by linarith)
    rw [show barycentricChart n t = 0 from funext fun i => sub_eq_zero.2 (hall i.succ),
      gauge_zero]
    exact h0
  · change 0 < g at hg
    have hg0 : g ≠ 0 := hg.ne'
    let s : Fin (n + 1) → ℝ := fun i => ((n : ℝ) + 1)⁻¹ + g⁻¹ * (t.1 i - ((n : ℝ) + 1)⁻¹)
    have hs : ∀ i, s i = g⁻¹ * (g - (1 - ((n : ℝ) + 1) * t.1 i)) * ((n : ℝ) + 1)⁻¹ := fun i => by
      simp only [s]; field_simp; ring
    have hs0 : ∀ i, 0 ≤ s i := fun i => by
      rw [hs]
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 hg.le) (sub_nonneg.2 (hle i)))
        (inv_nonneg.2 hpos.le)
    have hs1 : ∑ i, s i = 1 := by
      simp only [s, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_inv_cancel₀ hpos.ne', sub_self, mul_zero, add_zero]
    let u : stdSimplex ℝ (Fin (n + 1)) := ⟨s, hs0, hs1⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i : Fin (n + 1) => 1 - ((n : ℝ) + 1) * t.1 i
    have hui : u.1 i = 0 := by
      show s i = 0
      rw [hs, ← hi, show Finset.univ.sup' _ _ = g from rfl, sub_self, mul_zero, zero_mul]
    have hchart : barycentricChart n t = g • barycentricChart n u := funext fun j => by
      simp only [barycentricChart, Pi.smul_apply, smul_eq_mul, u, s]
      field_simp
      ring
    rw [hchart, gauge_smul_of_nonneg hg.le, gauge_barycentricChart_of_apply_eq_zero n u i hui,
      smul_eq_mul, mul_one]

/-- The radial maps of the two parts of the library from the simplex onto the cube agree. -/
theorem toClosedBall_eq_simplexToCube (n : ℕ) : toClosedBall n = Canon.simplexToCube n := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  rw [coe_toClosedBall, gaugeRescale_def, gauge_closedBall zero_le_one, div_one,
    gauge_chartRegion_barycentricChart]
  rfl

end stdSimplex
