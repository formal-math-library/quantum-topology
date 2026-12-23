/-
The reduction of local curvature bounds to the star of one vertex.
-/
import Canon.Lemmas.Braid.OrthoschemeComplex.LocalToGlobal
import Canon.Lemmas.Geometry.CATZero.Chart
import Canon.Lemmas.Geometry.OrthoschemeComplex.LocalLipschitz

/-!
# Balls from charts in one star

The braid group moves every point of the complex to one with positive weight at the vertex `1`,
and it acts by isometries. So the balls need to be studied in the star of this vertex only, where a chart that does not
stretch the segments and has an inverse of the same kind carries them to a CAT(0) space.

## Main results

* `Braid.OrthoschemeComplex.forall_isCATZeroSet_ball_of_pos`: the reduction.
* `Braid.OrthoschemeComplex.exists_isCATZeroSet_ball_of_chart`: balls from a chart.
-/

open Geometry.OrthoschemeComplex

namespace Braid.OrthoschemeComplex

variable {n : ℕ}

attribute [local instance] metricSpace

/-- Left multiplication keeps the real distance. -/
theorem dist_smul (g : BraidGroup n) (p q : OrthoschemeComplex n) :
    dist (g • p) (g • q) = dist p q :=
  (isometry_smul g).dist_eq p q

/-- The weight of a translate at the translate of a vertex. -/
theorem weight_smul_mul (g : BraidGroup n) (p : OrthoschemeComplex n) (v : BraidGroup n) :
    (g • p).weight (g * v) = p.weight v :=
  Finsupp.embDomain_apply_self (⟨(g * ·), mul_right_injective g⟩) p.weight v

/-- A translate of a ball with the midpoint inequality has it. -/
theorem isCATZeroSet_ball_smul (g : BraidGroup n) {x : OrthoschemeComplex n} {r : ℝ}
    (h : Metric.IsCATZeroSet (Metric.ball x r)) :
    Metric.IsCATZeroSet (Metric.ball (g • x) r) := by
  have mem : ∀ {p}, p ∈ Metric.ball (g • x) r → g⁻¹ • p ∈ Metric.ball x r := fun {p} hp => by
    have := dist_smul g (g⁻¹ • p) x
    rw [smul_inv_smul] at this
    rwa [Metric.mem_ball, ← this]
  have hd : ∀ p q : OrthoschemeComplex n, dist (g⁻¹ • p) (g⁻¹ • q) = dist p q := dist_smul g⁻¹
  refine ⟨fun y hy z hz => ?_, fun p hp y hy z hz m hm hmid => ?_⟩
  · obtain ⟨m, hm, h1, h2⟩ := h.exists_midpoint _ (mem hy) _ (mem hz)
    have hm' : g • m ∈ Metric.ball (g • x) r := by rwa [Metric.mem_ball, dist_smul]
    rw [← dist_smul g, smul_inv_smul, hd] at h1
    rw [← dist_smul g, smul_inv_smul, hd] at h2
    exact ⟨g • m, hm', h1, h2⟩
  · have := h.sq_dist_le _ (mem hp) _ (mem hy) _ (mem hz) _ (mem hm)
      ⟨by rw [hd, hd]; exact hmid.1, by rw [hd, hd]; exact hmid.2⟩
    rwa [hd, hd, hd, hd] at this

/-- **Balls in one star suffice.** If each point with positive weight at `1` has a ball with the
midpoint inequality, then each point has. -/
theorem forall_isCATZeroSet_ball_of_pos
    (h : ∀ p : OrthoschemeComplex n, 0 < p.weight 1 →
      ∃ r > 0, Metric.IsCATZeroSet (Metric.ball p r))
    (p : OrthoschemeComplex n) : ∃ r > 0, Metric.IsCATZeroSet (Metric.ball p r) := by
  obtain ⟨v, hv⟩ : p.weight.support.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun he => ?_
    have := p.sum_weight
    simp [Finsupp.sum, he] at this
  have hpos : 0 < p.weight v :=
    (p.weight_nonneg v).lt_of_ne' (Finsupp.mem_support_iff.1 hv)
  obtain ⟨r, hr, hball⟩ := h (v⁻¹ • p) (by
    have := weight_smul_mul v⁻¹ p v
    rw [inv_mul_cancel] at this
    rwa [this])
  exact ⟨r, hr, by simpa using isCATZeroSet_ball_smul v hball⟩

/-- **A chart gives a ball.** A map to a CAT(0) space that does not stretch the segments within
`R` of `x` and that has, on the ball of radius `R`, an inverse that does not increase distances,
shows that a ball about `x` has the midpoint inequality. -/
theorem exists_isCATZeroSet_ball_of_chart {Y : Type*} [PseudoMetricSpace Y]
    (hY : Metric.IsCATZeroSet (Set.univ : Set Y)) {φ : OrthoschemeComplex n → Y}
    {ψ : Y → OrthoschemeComplex n} {x : OrthoschemeComplex n} {R : ℝ} (hR : 0 < R)
    (hφ : ∀ p q, dist x p ≤ R → dist x q ≤ R →
      (∃ t ∈ (dualComplex n).faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) →
      dist (φ p) (φ q) ≤ coordDist p q)
    (hψ : ∀ y ∈ Metric.ball (φ x) R, ∀ z ∈ Metric.ball (φ x) R, dist (ψ y) (ψ z) ≤ dist y z)
    (hψφ : ∀ p ∈ Metric.ball x R, ψ (φ p) = p)
    (hφψ : ∀ y ∈ Metric.ball (φ x) R, φ (ψ y) = y) :
    ∃ r > 0, Metric.IsCATZeroSet (Metric.ball x r) := by
  refine ⟨R / 4, by positivity, hY.ball_of_chart (fun p hp q hq => ?_)
    (fun y hy z hz => hψ y (Metric.ball_subset_ball (by linarith) hy) z
      (Metric.ball_subset_ball (by linarith) hz))
    (fun p hp => hψφ p (Metric.ball_subset_ball (by linarith) hp))
    fun y hy => hφψ y (Metric.ball_subset_ball (by linarith) hy)⟩
  have key := edist_le_edist_of_segments (φ := φ) (x := x) (R := ENNReal.ofReal R)
    (fun p q hp hq ht => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (hφ p q ((edist_le_ofReal hR.le).1 hp) ((edist_le_ofReal hR.le).1 hq) ht))
    (p := p) (q := q) (by
      show edist (α := OrthoschemeComplex n) x p + edist (α := OrthoschemeComplex n) p q < _
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_lt_ofReal_iff hR]
      have h1 := Metric.mem_ball'.1 hp
      have h2 := Metric.mem_ball'.1 hq
      linarith [dist_triangle p x q, dist_comm p x])
  change _ ≤ edist (α := OrthoschemeComplex n) p q at key
  rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at key

end Braid.OrthoschemeComplex
