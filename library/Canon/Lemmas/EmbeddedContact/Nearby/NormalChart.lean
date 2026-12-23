/-
Coordinates in which an invariant structure is the standard one at a point.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoxCongr
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Coordinates for an invariant structure

A smooth map whose differential at a point is complex gives coordinates in which the structure is
the standard one at this point.

## Main result

* `EmbeddedContact.IsInvariantStructure.exists_isBox_of_injective`: the coordinates.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ P : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

variable [IsManifold (𝓡 3) ∞ M]

/-- **Coordinates** from a smooth map whose differential at one point is complex. -/
theorem IsInvariantStructure.exists_isBox_of_injective (hX : IsInvariantStructure X)
    (hP : ∀ᶠ p in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ P p)
    (hi : Injective (boxDeriv P 0)) (hI : ∀ x, boxDeriv P 0 (I • x) = X (P 0).2 (boxDeriv P 0 x)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, IsBox X (ball 0 3) (fun q => P (r • q)) J ∧
      (∀ x, J 0 x = I • x) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ x, ‖J q x - I • x‖ ≤ ‖x‖ / 9 := by
  set x₀ := (P 0).2
  let F (p : ℂ × ℂ) : ℝ × Space := ((P p).1, extChartAt (𝓡 3) x₀ (P p).2)
  have h0 := hP.self_of_nhds
  obtain ⟨h1, h2⟩ := contDiffAt_chart h0
  let L := (LinearEquiv.ofInjectiveOfFinrankEq (boxDeriv P 0 : ℂ × ℂ →ₗ[ℝ] ℝ × Space) hi
    (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  have hs : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), (P p).2 ∈ (extChartAt (𝓡 3) x₀).source :=
    h0.snd.continuousAt (extChartAt_source_mem_nhds x₀)
  have hF : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ F p := by
    filter_upwards [hP, hs] with p hp hps
    rw [extChartAt_source] at hps
    exact (contMDiffAt_iff_contDiffAt.1 hp.fst).prodMk (contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' hps).comp p hp.snd))
  have hx : x₀ ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source x₀
  have h3 (x : ℂ × ℂ) : boxDeriv P 0 x = lineChange x₀ x₀ x₀ (boxDeriv P 0 x) :=
    DFunLike.congr_fun (h2.fderiv.symm.trans
      (fderiv_extChartAt_eq (h0.mdifferentiableAt (by simp)) hx)) x
  have h4 := hX.exists_isBox_of_equiv (F := F) (L := L) hF (mem_extChartAt_target x₀) h2
    (fun x => ?_) univ_mem
  · obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 hs
    filter_upwards [h4, Ioo_mem_nhdsGT (show 0 < ρ / 3 by positivity)] with r ⟨J, h5, _, h6⟩ hr
    refine ⟨J, h5.congr isOpen_ball fun q hq => Prod.ext rfl ((extChartAt (𝓡 3) x₀).left_inv
      (hρs _ ?_)).symm, h6⟩
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, hr.2, norm_nonneg q]
  · change boxDeriv P 0 (I • x) = chartStructure X x₀ (extChartAt (𝓡 3) x₀ x₀) (boxDeriv P 0 x)
    rw [chartStructure, extChartAt_to_inv]
    change _ = lineChange x₀ x₀ x₀ (X x₀ (lineChange x₀ x₀ x₀ (boxDeriv P 0 x)))
    rw [← h3 x, ← hI]
    exact h3 _

end EmbeddedContact
