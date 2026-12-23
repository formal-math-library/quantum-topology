/-
Sections of the developing map of a hyperbolic structure and its distance.
-/
import Canon.Lemmas.Checks.HyperbolicPathDistance

/-!
# Sections of the developing map and the distance of a hyperbolic structure

A short path that starts at a value of a section of the developing map develops into the domain of
the section, so the section gives a lift of the path.  Hence the points of the manifold near the
start of the path are images of values of the section.

## Main results

* `ComparisonTheorems.CompleteEnd.exists_tendsto_of_isCompact`: a Cauchy sequence in a compact set
  converges.
* `ComparisonTheorems.CompleteEnd.exists_mem_ball_of_hyperbolicEDist_lt`: the points near the value of a
  section of the developing map are values of the section.
-/

open Filter Set Topology unitInterval
open Hyperbolic

namespace ComparisonTheorems.CompleteEnd

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- A Cauchy sequence for the distance of a hyperbolic structure converges if its points lie in a
compact set from some index on. -/
theorem exists_tendsto_of_isCompact (P : DevelopingPair e) {K : Set X} (hK : IsCompact K)
    {u : ℕ → X} (hu : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, P.hyperbolicEDist (u i) (u j) < ε)
    (huK : ∀ᶠ n in atTop, u n ∈ K) : ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨m, rfl, hm, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
  have hcauchy : CauchySeq u := EMetric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun i hi j hj => (hm _ _).trans_lt (hN i hi j hj)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 huK
  obtain ⟨x, -, hx⟩ := cauchySeq_tendsto_of_isComplete hK.isComplete
    (fun n => hN (n + N) (Nat.le_add_left N n)) (hcauchy.comp_tendsto (tendsto_add_atTop_nat N))
  exact ⟨x, (tendsto_add_atTop_iff_nat N).1 hx⟩

/-- **The points near the value of a section of the developing map are values of the section**: if
`ψ` is a continuous section of the developing map over a ball about `p`, the points of the manifold
at distance less than the radius from the image of `ψ p` are the images of points `ψ q`, with `q` in
this ball. -/
theorem exists_mem_ball_of_hyperbolicEDist_lt (P : DevelopingPair e)
    {ψ : Hyperbolic.UpperHalfSpace → E} {p : Hyperbolic.UpperHalfSpace} {r : ℝ}
    (hψ : ContinuousOn ψ (Metric.ball p r))
    (hdev : ∀ q ∈ Metric.ball p r, P.dev (ψ q) = q) {y : X}
    (hy : P.hyperbolicEDist (e.symm (Quotient.mk _ (ψ p))) y < ENNReal.ofReal r) :
    ∃ q ∈ Metric.ball p r, e.symm (Quotient.mk _ (ψ q)) = y := by
  have hr : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hy)
  have hp : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have := Checks.MetricCompleteness.t2Space_cover P
  rw [DevelopingPair.hyperbolicEDist] at hy
  simp only [iInf_lt_iff] at hy
  obtain ⟨a, h0, rfl, hlt⟩ := hy
  obtain ⟨γ, hγ⟩ := P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h0
  have hγ0 : γ⁻¹ • a 0 = ψ p := (congrArg (γ⁻¹ • ·) hγ).symm.trans (inv_smul_smul γ _)
  have hγc : Continuous fun q : E => γ⁻¹ • q := P.isQuotientCoveringMap.continuous_const_smul γ⁻¹
  have hball : ∀ t, P.dev (γ⁻¹ • a t) ∈ Metric.ball p r := fun t => by
    rw [Metric.mem_ball', ← ENNReal.ofReal_lt_ofReal_iff hr, ← edist_dist]
    refine lt_of_le_of_lt ?_ hlt
    rw [← hdev p hp, ← hγ0, P.dev_apply, P.dev_apply, (P.hol _).isometry.edist_eq]
    exact eVariationOn.edist_le (fun t => P.dev (a t)) (mem_univ 0) (mem_univ t)
  have hlift : (fun t => ψ (P.dev (γ⁻¹ • a t))) = fun t => γ⁻¹ • a t :=
    (T2Space.isSeparatedMap P.dev).eq_of_comp_eq
      (Checks.MetricCompleteness.isLocalHomeomorph_dev P).isLocallyInjective
      (hψ.comp_continuous (P.continuous_dev.comp (hγc.comp a.continuous)) hball)
      (hγc.comp a.continuous) (funext fun t => hdev _ (hball t)) 0 (by
        simp only [hγ0, hdev p hp])
  refine ⟨_, hball 1, ?_⟩
  rw [congrFun hlift 1]
  exact P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.2 ⟨γ⁻¹, rfl⟩

end ComparisonTheorems.CompleteEnd
