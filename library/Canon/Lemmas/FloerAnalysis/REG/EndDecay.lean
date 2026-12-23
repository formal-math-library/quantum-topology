/-
From bounded derivatives in straightened coordinates to exponential convergence in the chart.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.REG.DecayTransfer
import Canon.Lemmas.FloerAnalysis.REG.EndAction
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus

/-!
# Exponential convergence at an end

Let `f` map a half strip into a manifold, near a point `x`, and let `g` be `f` in coordinates `z`
near `x`, with `extChartAt x = G z` and `G 0` the coordinates of `x`.  Suppose that in these
coordinates the edges lie in two transverse subspaces, that `g` solves `g_s + A (s, g) g_t = 0`
with `A` tamed by a constant alternating form that vanishes on both subspaces, and that all
derivatives of `g` are bounded.  Then `f` converges to `x` exponentially fast with all
derivatives.

## Main results

* `FloerAnalysis.isTamedEnd_of_equation`: the taming inequality holds up to the edges.
* `FloerAnalysis.convergesExponentially_of_hasBoundedDerivs`: the convergence.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed half strip lies in the closure of the open one. -/
theorem halfStrip_subset_closure (R : ℝ) :
    halfStrip R ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ Ioi R) := by
  rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioi]
  exact Subset.rfl

/-- A bounded-derivative solution of `g_s + A (s, g) g_t = 0` with tamed `A` and edges in `L₀`
and `L₁` is a tamed end. -/
theorem isTamedEnd_of_equation {L₀ L₁ : Submodule ℝ E} {Ω : E →L[ℝ] E →L[ℝ] ℝ} {c R : ℝ}
    {g : ℝ × ℝ → E} {A : ℝ × E → E →L[ℝ] E} (hg : HasBoundedDerivs g R)
    (h₀ : ∀ t, R ≤ t → g (0, t) ∈ L₀) (h₁ : ∀ t, R ≤ t → g (1, t) ∈ L₁)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R,
      dirDeriv (1, 0) g p + A (p.1, g p) (dirDeriv (0, 1) g p) = 0)
    (hsq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R, ∀ v, A (p.1, g p) (A (p.1, g p) v) = -v)
    (htame : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R, ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (A (p.1, g p) v)) :
    ∃ M, IsTamedEnd L₀ L₁ Ω c M g R := by
  obtain ⟨M₀, hM₀⟩ := hg.2 0
  obtain ⟨M₁, hM₁⟩ := hg.2 1
  obtain ⟨M₂, hM₂⟩ := hg.2 2
  have hU := uniqueDiffOn_halfStrip R
  have hC2 : ContDiffOn ℝ 2 g (halfStrip R) := hg.1.of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
  have hD : ContinuousOn (fderivWithin ℝ g (halfStrip R)) (halfStrip R) :=
    hC2.continuousOn_fderivWithin hU (by norm_num)
  refine ⟨max M₀ (max M₁ M₂), hC2, h₀, h₁, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hs : ContinuousOn (stripDs g R) (halfStrip R) := hD.clm_apply continuousOn_const
    have ht : ContinuousOn (stripDt g R) (halfStrip R) := hD.clm_apply continuousOn_const
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioi R ⊆ halfStrip R :=
      prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self
    have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ Ioi R) = halfStrip R :=
      (closure_minimal hsub (isClosed_Icc.prod isClosed_Ici)).antisymm
        (halfStrip_subset_closure R)
    intro p hp
    refine le_on_closure (f := fun q => c * ‖stripDs g R q‖ ^ 2)
      (g := fun q => Ω (stripDs g R q) (stripDt g R q)) ?_ ?_ ?_ (halfStrip_subset_closure R hp)
    · intro q hq
      have hmem : halfStrip R ∈ 𝓝 q :=
        Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds hq) hsub
      simp only [stripDs, stripDt, fderivWithin_of_mem_nhds hmem]
      exact le_apply_of_tamed_equation (hsq q hq) (heq q hq) (htame q hq _)
    · rw [hcl]; exact continuousOn_const.mul (hs.norm.pow 2)
    · rw [hcl]; exact (Ω.continuous.comp_continuousOn hs).clm_apply ht
  · have h := hM₀ p hp
    rw [norm_iteratedFDerivWithin_zero] at h
    exact h.trans (le_max_left _ _)
  · rw [← norm_iteratedFDerivWithin_one g (hU p hp)]
    exact (hM₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← norm_iteratedFDerivWithin_one _ (hU p hp),
      norm_iteratedFDerivWithin_fderivWithin hU hp]
    exact (hM₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Exponential convergence at an end**, from bounded derivatives in straightened
coordinates. -/
theorem convergesExponentially_of_hasBoundedDerivs {x : X} {G : OpenPartialHomeomorph E E}
    (hG : ContDiffOn ℝ ∞ G G.source) (hG0 : G 0 = extChartAt 𝓘(ℝ, E) x x) {r : ℝ}
    (hr : Metric.closedBall (0 : E) r ⊆ G.source) {L₀ L₁ : Submodule ℝ E} (hd : Disjoint L₀ L₁)
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ v w, Ω v w = -Ω w v)
    (hΩ₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, Ω v w = 0) (hΩ₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, Ω v w = 0)
    {c : ℝ} (hc : 0 < c) {A : ℝ × E → E →L[ℝ] E} {f : ℝ × ℝ → X} {g : ℝ × ℝ → E} {R : ℝ}
    (hR : 0 ≤ R) (hf : MapsTo f (halfStrip R) (extChartAt 𝓘(ℝ, E) x).source)
    (hfg : ∀ p ∈ halfStrip R, extChartAt 𝓘(ℝ, E) x (f p) = G (g p))
    (hmaps : MapsTo g (halfStrip R) (Metric.closedBall 0 r)) (hg : HasBoundedDerivs g R)
    (h₀ : ∀ t, R ≤ t → g (0, t) ∈ L₀) (h₁ : ∀ t, R ≤ t → g (1, t) ∈ L₁)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R,
      dirDeriv (1, 0) g p + A (p.1, g p) (dirDeriv (0, 1) g p) = 0)
    (hsq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R, ∀ v, A (p.1, g p) (A (p.1, g p) v) = -v)
    (htame : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R, ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (A (p.1, g p) v)) :
    ConvergesExponentially 𝓘(ℝ, E) f x := by
  obtain ⟨M, hM⟩ := isTamedEnd_of_equation hg h₀ h₁ heq hsq htame
  obtain ⟨δ, hδ, C, hC⟩ := exists_norm_le_exp_at_end L₀ L₁ hd Ω hΩ hΩ₀ hΩ₁ hc M
  obtain ⟨δ', hδ', hD⟩ := exists_rate_forall_iteratedFDerivWithin_le hg hδ (hC g R hM)
  refine ⟨δ', hδ', R, hf, ?_, fun n => ?_⟩
  · exact ((hG.mono hr).comp hg.1 hmaps).congr hfg
  · obtain ⟨D, hD'⟩ := exists_comp_exp_decay G.open_source hr hG hR hδ'.le hg.1 hmaps hD n
    refine ⟨D, fun p hp => ?_⟩
    have hcongr : EqOn (fun q => extChartAt 𝓘(ℝ, E) x (f q) - extChartAt 𝓘(ℝ, E) x x)
        (fun q => G (g q) - G 0) (halfStrip R) := fun q hq => by
      simp only [hfg q hq, hG0]
    rw [iteratedFDerivWithin_congr hcongr hp n]
    exact hD' p hp

end FloerAnalysis
