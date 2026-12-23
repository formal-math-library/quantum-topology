import Canon.Lemmas.Analysis.SmoothAverage
import Canon.Lemmas.Triangulation.CoordinateCurves
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local smoothing of barycentric coordinates

Near an interior point of a manifold with a `C¹` triangulation the barycentric coordinates are
approximated by smooth functions, averages over small balls in a chart.  In the directions of the
simplex that carries the point the averages grow as the coordinates do, up to a small error.

## Main results

* `TriangulationB.IsOfClass.exists_local_smoothing`: the approximation.
-/

open Set Filter Topology Metric AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

variable [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Local smoothing of barycentric coordinates.**  Near an interior point `x` of the manifold the
barycentric coordinates of a `C¹` triangulation are approximated by smooth functions, as closely as
one likes, such that the error changes slowly in the directions of the carrier of `x`. -/
theorem IsOfClass.exists_local_smoothing (hT : T.IsOfClass I 1) {x : M} (hx : I.IsInteriorPoint x)
    {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝 x, ∀ ε > 0, ∃ l : M → Fin T.numVertices → ℝ,
      ContMDiffOn I 𝓘(ℝ, Fin T.numVertices → ℝ) ∞ l U ∧
      (∀ y ∈ U, ‖l y - coordinates T y‖ ≤ ε) ∧
      ∀ y ∈ U, ∀ z ∈ U, (∀ v, coordinates T x v = 0 → coordinates T y v = coordinates T z v) →
        ‖l y - l z - (coordinates T y - coordinates T z)‖ ≤
          η * ‖coordinates T y - coordinates T z‖ := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_coordinates_sub_le x
  obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le (h := extChartAt I x)
    (contMDiffAt_extChartAt (n := 1))
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at this
  have hsymm : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    have := continuousAt_extChartAt_symm (I := I) x
    rwa [ContinuousAt, extChartAt_to_inv] at this
  have hsource : (extChartAt I x).source ∈ 𝓝 x := extChartAt_source_mem_nhds (I := I) x
  have hcont : ContinuousAt (extChartAt I x) x := continuousAt_extChartAt (I := I) x
  have hsmooth : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (extChartAt I x).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  generalize extChartAt I x = φ at *
  set X := coordinates T x with hX
  obtain ⟨η₁, hη₁0, hη₁⟩ : ∃ η₁ > 0, C * (2 * η₁) ≤ η :=
    ⟨η / (2 * C + 1), by positivity, by
      rw [← mul_assoc, mul_comm C, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith⟩
  obtain ⟨W, hW, hWp⟩ : ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W,
      ‖coordinates T y - coordinates T z‖ ≤ C * ‖φ y - φ z‖ ∧
      ((∀ v, X v = 0 → coordinates T y v = coordinates T z v) →
        ‖φ y - φ z - L (coordinates T y - coordinates T z)‖ ≤
          η₁ * ‖coordinates T y - coordinates T z‖) := by
    have h := hC.and (hL η₁ hη₁0)
    rw [nhds_prod_eq, eventually_prod_self_iff'] at h
    exact h
  -- a ball in the chart on which the coordinates are Lipschitz
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.1 (inter_mem htarget (hsymm hW))
  obtain ⟨F, hF, hFeq⟩ := LipschitzOnWith.extend_pi (f := fun q => coordinates T (φ.symm q))
    (s := ball (φ x) R) (K := ⟨C, hC0⟩) (LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      have := (hWp _ (hRW hp).2 _ (hRW hq).2).1
      rwa [φ.right_inv (hRW hp).1, φ.right_inv (hRW hq).1, ← dist_eq_norm, ← dist_eq_norm] at this)
  have hFc : ∀ y ∈ φ.source, φ y ∈ ball (φ x) R → F (φ y) = coordinates T y := fun y hy hyR => by
    rw [← hFeq hyR]
    exact congrArg _ (φ.left_inv hy)
  have hFd : ∀ p q, ‖F p - F q‖ ≤ C * ‖p - q‖ := fun p q => by
    have := hF.dist_le_mul p q
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  -- points whose coordinates are near those of `x`
  have hX0 : ∀ v, 0 ≤ X v := fun v => by
    obtain ⟨s, -, hs⟩ := exists_coordinates_mem (T := T) x
    exact hs.1.1 v
  obtain ⟨β, hβ, hβX, hβW⟩ : ∃ β > 0, (∀ v, X v ≠ 0 → β ≤ X v) ∧
      ∀ y, ‖coordinates T y - X‖ < β → y ∈ φ.source ∧ φ y ∈ ball (φ x) R ∧ y ∈ W := by
    obtain ⟨β₀, hβ₀, h⟩ := exists_forall_norm_coordinates_sub_lt (T := T) (inter_mem hsource
      (inter_mem (hcont (ball_mem_nhds _ hR)) hW))
    have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ≤ β₀ ∧ ∀ v, X v ≠ 0 → β ≤ X v :=
      eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds hβ₀).and
        (eventually_all.2 fun v => by
          by_cases hv : X v = 0
          · exact Eventually.of_forall fun _ h => absurd hv h
          · exact (eventually_le_nhds ((hX0 v).lt_of_ne' hv)).mono fun β h _ => h))
    obtain ⟨β, hβ, hβ0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨β, hβ0, hβ.2, fun y hy => h y (hy.trans_le hβ.1)⟩
  have hnear : ∀ δ > 0, {y | ‖coordinates T y - X‖ < δ} ∈ 𝓝 x := fun δ hδ => by
    have := (continuous_coordinates (T := T)).tendsto x (ball_mem_nhds _ hδ)
    simpa only [mem_map, preimage, mem_ball, dist_eq_norm] using this
  obtain ⟨R₁, hR₁, hR₁X⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (φ x) hR)
    (hsymm (hnear (β / 2) (by positivity))))
  refine ⟨{y | y ∈ φ.source ∧ φ y ∈ ball (φ x) (R₁ / 2)} ∩ {y | ‖coordinates T y - X‖ < β / 4},
    inter_mem (inter_mem hsource (hcont (ball_mem_nhds _ (by positivity))))
      (hnear _ (by positivity)), fun ε hε => ?_⟩
  obtain ⟨r, hr, hrR, hrε⟩ : ∃ r > 0, r ≤ R₁ / 2 ∧ C * r ≤ ε :=
    ⟨min (R₁ / 2) (ε / (C + 1)), lt_min (by positivity) (by positivity), min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0).trans (by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith)⟩
  obtain ⟨g, hg, hg1, hg2⟩ := hF.continuous.exists_contDiff_average hr
  have hball : ∀ y, φ y ∈ ball (φ x) (R₁ / 2) → ∀ t ∈ ball (0 : E) r,
      φ y - t ∈ ball (φ x) R₁ := fun y hy t ht => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [mem_ball_zero_iff] at ht
    calc ‖φ y - t - φ x‖ = ‖φ y - φ x - t‖ := by rw [sub_right_comm]
      _ ≤ ‖φ y - φ x‖ + ‖t‖ := norm_sub_le _ _
      _ < R₁ := by linarith
  refine ⟨fun y => g (φ y), hg.contMDiff.comp_contMDiffOn (hsmooth.mono fun y hy => hy.1.1),
    fun y hy => ?_, fun y hy z hz hyz => ?_⟩
  · rw [← hFc y hy.1.1 (hR₁X (ball_subset_ball (by linarith) hy.1.2)).1]
    refine hg1 _ _ _ fun t ht => (hFd _ _).trans ((mul_le_mul_of_nonneg_left ?_ hC0).trans hrε)
    rw [sub_sub_cancel_left, norm_neg]
    exact (mem_ball_zero_iff.1 ht).le
  · set d := coordinates T y - coordinates T z with hd
    have hdβ : ‖d‖ < β / 2 := by
      calc ‖d‖ = ‖(coordinates T y - X) - (coordinates T z - X)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖coordinates T y - X‖ + ‖coordinates T z - X‖ := norm_sub_le _ _
        _ < β / 2 := by linarith [hy.2.out, hz.2.out]
    refine hg2 _ _ _ _ fun t ht => ?_
    -- a point near `z` and its translate by `d`
    have hq := hR₁X (hball z hz.1.2 t ht)
    set q := φ z - t
    have hqn : ‖coordinates T (φ.symm q) - X‖ < β / 2 := hq.2
    obtain ⟨s, hs, hqs⟩ := exists_coordinates_mem (T := T) (φ.symm q)
    have hdX : ∀ v, X v = 0 → d v = 0 := fun v hv => sub_eq_zero.2 (hyz v hv)
    have hcoord : ∀ w : Fin T.numVertices → ℝ, ∀ v, |w v| ≤ ‖w‖ := fun w v => norm_le_pi_norm w v
    obtain ⟨q', hq'⟩ := exists_coordinates_eq hs (y := coordinates T (φ.symm q) + d)
      (add_mem_closedFace hqs (fun v hv => hdX v (by
        by_contra h
        have h1 := (abs_le.1 ((hcoord (coordinates T (φ.symm q) - X) v).trans hqn.le)).1
        rw [Pi.sub_apply, hqs.2 v hv] at h1
        linarith [hβX v h])) (by
          obtain ⟨_, -, h1⟩ := exists_coordinates_mem (T := T) y
          obtain ⟨_, -, h2⟩ := exists_coordinates_mem (T := T) z
          simp [hd, Finset.sum_sub_distrib, h1.1.2, h2.1.2]) fun v _ => by
        by_cases h : X v = 0
        · rw [hdX v h, add_zero]
          exact hqs.1.1 v
        · have h1 := (abs_le.1 ((hcoord (coordinates T (φ.symm q) - X) v).trans hqn.le)).1
          have h2 := (abs_le.1 ((hcoord d v).trans hdβ.le)).1
          rw [Pi.sub_apply] at h1
          linarith [hβX v h])
    have hq'β := hβW q' (by
      rw [hq', add_sub_right_comm]
      exact (norm_add_le _ _).trans_lt (by linarith))
    have hqR := ball_subset_ball (x := φ x) le_rfl hq.1
    have hφq : φ (φ.symm q) = q := φ.right_inv (hRW hqR).1
    have h1 := (hWp _ hq'β.2.2 _ (hRW hqR).2).2 fun v hv => by
      rw [hq', Pi.add_apply, hdX v hv, add_zero]
    have h2 := (hWp _ (hβW y (hy.2.out.trans (by linarith))).2.2 _
      (hβW z (hz.2.out.trans (by linarith))).2.2).2 hyz
    rw [hq', add_sub_cancel_left, hφq] at h1
    have h3 : F (φ y - t) - F q - d = F (φ y - t) - F (φ q') := by
      rw [hFc q' hq'β.1 hq'β.2.1, hq', ← hFeq hqR]
      simp only [sub_sub]
    rw [h3]
    refine (hFd _ _).trans ?_
    have h4 : φ y - t - φ q' = (φ y - φ z - L d) - (φ q' - q - L d) := by
      simp only [q]
      abel
    rw [h4]
    calc C * ‖(φ y - φ z - L d) - (φ q' - q - L d)‖ ≤ C * (η₁ * ‖d‖ + η₁ * ‖d‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h2 h1)) hC0
      _ = C * (2 * η₁) * ‖d‖ := by ring
      _ ≤ η * ‖d‖ := mul_le_mul_of_nonneg_right hη₁ (norm_nonneg _)

end TriangulationB
