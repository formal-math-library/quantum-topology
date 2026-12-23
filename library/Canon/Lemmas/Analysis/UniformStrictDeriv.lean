/-
Uniform strict differentiability on compact sets, and the interpolation estimate it gives.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform strict differentiability on compact sets

A real function of class `C¹` on an open set is strictly differentiable at each point; on a
compact subset this is uniform: for every `ε` there is a radius `η` such that on each ball of
radius `η` centred on the compact set the function differs from a continuous linear functional
by a function with Lipschitz constant `ε`.  For such a function, the affine interpolation of
its values at nearby points changes almost as the function itself does.

## Main results

* `exists_forall_closedBall_abs_sub_sub_le`: uniform strict differentiability on compact sets.
* `abs_sum_sub_mul_sub_le`: the interpolation estimate.
-/

/-- A function of class `C¹` on an open set is uniformly strictly differentiable on compact
subsets: on all small balls centred on the compact set it differs from a continuous linear
functional by a function with small Lipschitz constant. -/
theorem exists_forall_closedBall_abs_sub_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {U Z : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U)
    (hZ : IsCompact Z) (hZU : Z ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Z, ∃ A : E →L[ℝ] ℝ, ∀ y ∈ Metric.closedBall x η,
      ∀ z ∈ Metric.closedBall x η, |h y - h z - A (y - z)| ≤ ε * ‖y - z‖ := by
  -- around each point of `Z` the strict derivative gives the estimate on a small ball
  have hloc : ∀ x : Z, ∃ r > 0, ∀ y ∈ Metric.ball (x : E) r, ∀ z ∈ Metric.ball (x : E) r,
      |h y - h z - fderiv ℝ h x (y - z)| ≤ ε * ‖y - z‖ := by
    intro x
    have hstrict : HasStrictFDerivAt h (fderiv ℝ h x) x :=
      ((hh.contDiffAt (hU.mem_nhds (hZU x.2))).hasStrictFDerivAt one_ne_zero)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hstrict.isLittleO.bound hε)
    refine ⟨r, hr, fun y hy z hz => ?_⟩
    have hyz : dist (y, z) ((x : E), (x : E)) < r := by
      rw [Prod.dist_eq]
      exact max_lt hy hz
    simpa only [Real.norm_eq_abs] using hball hyz
  choose r hr hball using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hZ
    (c := fun i : Z => Metric.ball (i : E) (r i)) (fun i => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩)
  refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hleb x hx
  have hsub : Metric.closedBall x (δ / 2) ⊆ Metric.ball (i : E) (r i) :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hi
  exact ⟨fderiv ℝ h i, fun y hy z hz => hball i y (hsub hy) z (hsub hz)⟩

/-- The affine interpolation of a function that is close to a linear functional.  If `h`
differs from `A` by a function with Lipschitz constant `ε` on a set `S` that contains the points
`p v` of non-zero coefficient, which are pairwise within `D`, and the two combinations, then the
difference of the interpolated values is close to the difference of the values of `h`. -/
theorem abs_sum_sub_mul_sub_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {A : E →L[ℝ] ℝ} {ε D : ℝ} {S : Set E} (p : V → E)
    {x y : V → ℝ}
    (hS : ∀ u ∈ S, ∀ u' ∈ S, |h u - h u' - A (u - u')| ≤ ε * ‖u - u'‖)
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V)
    (hpS : ∀ v, (x v ≠ 0 ∨ y v ≠ 0) → p v ∈ S)
    (hD : ∀ v w, (x v ≠ 0 ∨ y v ≠ 0) → (x w ≠ 0 ∨ y w ≠ 0) → ‖p v - p w‖ ≤ D)
    (hxS : ∑ v, x v • p v ∈ S) (hyS : ∑ v, y v • p v ∈ S) (hε : 0 ≤ ε) :
    |(∑ v, (x v - y v) * h (p v)) - (h (∑ v, x v • p v) - h (∑ v, y v • p v))| ≤
      ε * D * ∑ v, |x v - y v| + ε * ‖∑ v, x v • p v - ∑ v, y v • p v‖ := by
  -- a vertex of non-zero weight serves as base point
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, x v₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum := hx.2
    simp only [hcon, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  have hd : ∑ v, (x v - y v) = 0 := by
    rw [Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
  -- the difference of the two combinations in terms of the differences from the base point
  have hXY : ∑ v, x v • p v - ∑ v, y v • p v = ∑ v, (x v - y v) • (p v - p v₀) := by
    have h1 : ∑ v, (x v - y v) • (p v - p v₀) =
        ∑ v, (x v • p v - y v • p v) - (∑ v, (x v - y v)) • p v₀ := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_sub, sub_smul]
    rw [h1, hd, zero_smul, sub_zero, Finset.sum_sub_distrib]
  -- the identity behind the estimate
  have hid : (∑ v, (x v - y v) * h (p v)) - (h (∑ v, x v • p v) - h (∑ v, y v • p v)) =
      ∑ v, (x v - y v) * (h (p v) - h (p v₀) - A (p v - p v₀)) -
        (h (∑ v, x v • p v) - h (∑ v, y v • p v) - A (∑ v, x v • p v - ∑ v, y v • p v)) := by
    have h2 : A (∑ v, x v • p v - ∑ v, y v • p v) = ∑ v, (x v - y v) * A (p v - p v₀) := by
      rw [hXY, map_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    have h3 : ∑ v, (x v - y v) * (h (p v) - h (p v₀) - A (p v - p v₀)) =
        ∑ v, (x v - y v) * h (p v) - (∑ v, (x v - y v)) * h (p v₀) -
          ∑ v, (x v - y v) * A (p v - p v₀) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h3, h2, hd]
    ring
  -- each term of the sum is small
  have hterm : ∀ v, |(x v - y v) * (h (p v) - h (p v₀) - A (p v - p v₀))| ≤
      |x v - y v| * (ε * D) := by
    intro v
    rw [abs_mul]
    by_cases hv : x v ≠ 0 ∨ y v ≠ 0
    · exact mul_le_mul_of_nonneg_left
        ((hS _ (hpS v hv) _ (hpS v₀ (Or.inl hv₀))).trans
          (mul_le_mul_of_nonneg_left (hD v v₀ hv (Or.inl hv₀)) hε)) (abs_nonneg _)
    · push Not at hv
      rw [hv.1, hv.2, sub_self, abs_zero, zero_mul, zero_mul]
  rw [hid]
  refine (abs_sub _ _).trans (add_le_add ?_ (hS _ hxS _ hyS))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => (hterm v).trans (mul_comm _ _).le
