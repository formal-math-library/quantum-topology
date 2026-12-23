/-
The velocity of a non-constant disc in a chart.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartCentre
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints

/-!
# The velocity of a non-constant disc

A non-constant disc takes two values on some line of constant `s` inside the strip, since it tends
to its first end along every such line; so its velocity in a chart along it is somewhere non-zero.
This is the element of the kernel that a centre functional pairs with.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The velocity of a non-constant disc in a chart family along it is non-zero at some point of
the open strip. -/
theorem exists_chartVelocity_ne_zero_of_disc (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : IsWhitneyDisk Tα Tβ x y u) (hne : ∃ z, u z ≠ x)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hfW : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → (p, stripForm u p) ∈ W) :
    ∃ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 ∧ GLUB.chartVelocity Ψ (stripForm u) p ≠ 0 := by
  obtain ⟨p, hp, hpx⟩ := IsOpenStripSolution.exists_ne_of_nonconstant hne
  have hlim : Tendsto (fun t : ℝ => stripForm u (p.1, t)) atBot (𝓝 x) :=
    (GLUB.tendsto_stripForm_atBot hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
      tendsto_principal.2 (.of_forall fun t => ⟨Ioo_subset_Icc_self hp.1, mem_univ t⟩)⟩)
  obtain ⟨t, ht⟩ : ∃ t, stripForm u (p.1, t) ≠ stripForm u p := by
    by_contra! hall
    exact hpx (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hall t).symm) hlim)
  exact GLUB.exists_chartVelocity_ne_zero hD.isOpen_target hD.contMDiffOn_inverse hf hfW
    hD.isOpen_source hD.contMDiffOn hD.right_inv hp.1 ht

end FloerAnalysis.GLUA
