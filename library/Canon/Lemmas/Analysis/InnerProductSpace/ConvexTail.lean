/-
Convergent convex combinations of the tails of a bounded sequence in a Hilbert space.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convex combinations of tails

The points of least norm of the closed convex hulls of the tails of a bounded sequence in a
Hilbert space form a Cauchy sequence, by the parallelogram identity.  So a bounded sequence has
convex combinations of its tails that converge in norm.

## Main results

* `InnerProductSpace.exists_tendsto_mem_convexHull_tail`
-/

open Filter Set Topology

namespace InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded sequence has convex combinations of its tails converging in norm. -/
theorem exists_tendsto_mem_convexHull_tail {x : ℕ → H} {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ (y : ℕ → H) (a : H), (∀ n, y n ∈ convexHull ℝ (x '' Ici n)) ∧ Tendsto y atTop (𝓝 a) := by
  set K := fun n => closure (convexHull ℝ (x '' Ici n))
  have hsub : ∀ {n k}, n ≤ k → K k ⊆ K n := fun h =>
    closure_mono (convexHull_mono (image_mono (Ici_subset_Ici.2 h)))
  have hmem : ∀ n, x n ∈ K n := fun n =>
    subset_closure (subset_convexHull ℝ _ ⟨n, self_mem_Ici, rfl⟩)
  have hconv : ∀ n, Convex ℝ (K n) := fun n => (convex_convexHull ℝ _).closure
  choose p hp hpmin using fun n =>
    exists_norm_eq_iInf_of_complete_convex ⟨x n, hmem n⟩
      (isClosed_closure (s := convexHull ℝ (x '' Ici n))).isComplete (hconv n) 0
  have hle : ∀ n, ∀ q ∈ K n, ‖p n‖ ≤ ‖q‖ := fun n q hq => by
    have h : ‖(0 : H) - p n‖ ≤ ‖(0 : H) - q‖ := (hpmin n).le.trans
      (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨q, hq⟩ : K n))
    simpa using h
  have hmono : Monotone fun n => ‖p n‖ ^ 2 := fun n k hnk =>
    pow_le_pow_left₀ (norm_nonneg _) (hle n _ (hsub hnk (hp k))) 2
  have hbdd : BddAbove (range fun n => ‖p n‖ ^ 2) := ⟨R ^ 2, by
    rintro _ ⟨n, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((hle n _ (hmem n)).trans (hx n)) 2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hcauchy : CauchySeq p := by
    refine Metric.cauchySeq_iff'.2 fun e he => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (e ^ 2 / 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hle N _ ((hconv N) (hp N) (hsub hk (hp k)) (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    have h2 := parallelogram_law_with_norm ℝ (p N) (p k)
    have h3 := hN N le_rfl
    have h4 := le_ciSup hbdd k
    have h5 := le_ciSup hbdd N
    simp only [Real.dist_eq, abs_lt] at h3 h4 h5
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
    nlinarith [norm_nonneg (p N)]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  choose y hy hyd using fun n => Metric.mem_closure_iff.1 (hp n) (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨y, a, hy, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
    (fun n => (dist_triangle_left _ _ (p n)).trans (add_le_add (hyd n).le le_rfl)) ?_)⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.1 ha)

end InnerProductSpace
