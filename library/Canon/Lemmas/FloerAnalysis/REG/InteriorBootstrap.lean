/-
Interior bounds on all derivatives from a gradient bound.
-/
import Canon.Lemmas.FloerAnalysis.REG.Bootstrap
import Canon.Lemmas.FloerAnalysis.REG.Interior

/-!
# Interior bootstrap

Solutions of `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` on a disc with bounded gradient have all
derivatives bounded on smaller discs, independently of the index: the bootstrap at the edge,
applied to the doubled family.
-/

open Set Filter
open scoped ContDiff Topology

namespace FloerAnalysis

/-- Solutions with bounded gradient on the square of radius `r`, with values in the bounded convex
open set `O`, have bounds on all derivatives on the closed square of radius `r'`, `0 < r' < r`,
that do not depend on the index. -/
theorem hasUniformDerivBounds_interior {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} {r r' L : ℝ}
    {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E}
    (hO : IsOpen O) (hOc : Convex ℝ O) (hOb : Bornology.IsBounded O)
    (hr' : 0 < r') (hr : r' < r)
    (hA : HasUniformDerivBounds ⊤ A (Metric.ball (0 : ℝ × ℝ) r ×ˢ O))
    (hB : HasUniformDerivBounds ⊤ B (Metric.ball (0 : ℝ × ℝ) r ×ˢ O))
    (hsq : ∀ i, ∀ x ∈ Metric.ball (0 : ℝ × ℝ) r ×ˢ O, ∀ v, A i x (A i x v) = -v)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (Metric.ball 0 r))
    (hmaps : ∀ i, MapsTo (u i) (Metric.ball 0 r) O)
    (hL : ∀ i, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, ‖fderiv ℝ (u i) z‖ ≤ L)
    (heq : ∀ i, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r,
      dirDeriv (1, 0) (u i) z + A i (z, u i z) (dirDeriv (0, 1) (u i) z) = B i (z, u i z)) :
    HasUniformDerivBounds ⊤ u (Metric.closedBall 0 r') := by
  obtain ⟨ρ, hρ, ε, hε, hfam, hgrad⟩ :=
    exists_isEdgeFamily_doubled hO hOc hOb hr hA hB hsq hu hmaps hL heq
  have hs := uniqueDiffOn_closedRect (half_pos hρ) (half_pos hρ)
  have hb := (hfam.hasUniformDerivBounds hgrad (half_pos hρ) (half_lt_self hρ) (half_pos hρ)
    (half_lt_self hρ)).clm_comp (ContinuousLinearMap.fst ℝ E E) hs
  have hsub : Metric.closedBall (0 : ℝ × ℝ) r' ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball hr
  refine ⟨fun i => ((hu i).mono hsub).of_le le_rfl, fun n _ => ?_⟩
  obtain ⟨C, hC⟩ := hb.2 n le_top
  obtain ⟨R, hR⟩ := hOb.exists_norm_le
  refine ⟨max C R, fun i c hc => ?_⟩
  have hus : UniqueDiffOn ℝ (Metric.closedBall (0 : ℝ × ℝ) r') :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0, mem_interior_iff_mem_nhds.2
      (Metric.closedBall_mem_nhds _ hr')⟩
  have hcd : ContDiffAt ℝ n (u i) c :=
    ((hu i).contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hc))).of_le
      (WithTop.coe_le_coe.2 le_top)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hus hcd hc]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [norm_iteratedFDeriv_zero]
    exact (hR _ (hmaps i (hsub hc))).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left C R)
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ closedRect (ρ / 2) (ρ / 2) :=
      ⟨⟨le_rfl, by linarith⟩, by linarith, by linarith⟩
    have h : ‖iteratedFDerivWithin ℝ n (fun z => u i (c + z))
        (closedRect (ρ / 2) (ρ / 2)) (0, 0)‖ ≤ C := hC (i, ⟨c, hc⟩) (0, 0) h0
    have hc0 : c + ((0 : ℝ), (0 : ℝ)) = c := add_zero c
    have hshift : ContDiffAt ℝ n (fun z => u i (c + z)) ((0 : ℝ), (0 : ℝ)) := by
      refine ContDiffAt.comp (g := u i) _ ?_ (contDiffAt_const.add contDiffAt_id)
      rw [hc0]
      exact hcd
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hs hshift h0, iteratedFDeriv_comp_add_left,
      hc0] at h

end FloerAnalysis
