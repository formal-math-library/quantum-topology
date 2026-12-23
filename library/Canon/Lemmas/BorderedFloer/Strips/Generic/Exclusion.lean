/-
A regular piece of index zero holds no stratum.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Pieces
import Canon.Lemmas.BorderedFloer.Strips.Generic.Strata

/-!
# Exclusion

The translates of a curve of a stratum are pairwise different and, for small times, members of
the stratum near it.  A piece that covers the stratum near the curve and has only finitely many
zeros therefore cannot exist: so there is no regular piece of index at most zero about a curve of
a stratum.

## Main results

* `BorderedFloer.Strips.not_finite_cover_stratum`: no finite set covers a stratum near a member.
* `BorderedFloer.Strips.not_bijective_piece`: some zero of a covering piece is not regular of
  index zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {t : StratumType H} {J : H.StructureFamily}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **No finite set covers a stratum near one of its members.** -/
theorem not_finite_cover_stratum (hw : w ∈ stratumMaps H t J)
    {S : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} (hS : S.Finite) :
    ¬ ∀ᶠ w' in 𝓝 w, w' ∈ stratumMaps H t J → w' ∈ S := by
  intro hnear
  obtain ⟨X, _, _, Pm, Pp, E, u, v, h, hT, hin⟩ := id hw
  have hcont : Tendsto (fun τ : ℝ => FloerAnalysis.translate τ w) (𝓝 0) (𝓝 w) := by
    have hc : Continuous fun τ : ℝ => FloerAnalysis.translate τ w :=
      continuous_comp_diskShift.comp (continuous_id.prodMk continuous_const)
    have h0 : FloerAnalysis.translate 0 w = w := by
      show w.comp (diskShift 0) = w
      rw [diskShift_zero, ContinuousMap.comp_id]
    simpa [h0] using hc.tendsto 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hcont.eventually hnear).and (eventually_translate_mem_stratumMaps hw))
  refine (Real.ball_eq_Ioo (0 : ℝ) r ▸ Ioo_infinite (by linarith)) ((hS.preimage ?_).subset
    fun τ hτ => ((hball hτ).1 (hball hτ).2 :))
  intro a _ b _ hab
  have hshift : FloerAnalysis.translate (a - b) w = w := by
    have h2 : (w.comp (diskShift a)).comp (diskShift (-b)) =
        (w.comp (diskShift b)).comp (diskShift (-b)) :=
      congrArg (fun z : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) =>
        z.comp (diskShift (-b))) hab
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ← diskShift_add, ← diskShift_add,
      add_neg_cancel, diskShift_zero, ContinuousMap.comp_id, ← sub_eq_add_neg] at h2
    exact h2
  exact sub_eq_zero.1 (h.eq_zero_of_translate_eq hT hin.1 hshift)

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **A piece covering a stratum has a zero at which the derivative is not bijective.** -/
theorem not_bijective_piece (hw : w ∈ stratumMaps H t J) {U : Set W} (hU : IsOpen U) {F : W → L}
    (hF : ContDiffOn ℝ 1 F U) {K : Set W} (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ η ∈ K, F η = 0)
    (Φ : W → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (hnear : ∀ᶠ w' in 𝓝 w, w' ∈ stratumMaps H t J → w' ∈ Φ '' K) :
    ∃ η ∈ K, ¬ Function.Bijective (fderiv ℝ F η) := by
  by_contra hall
  push Not at hall
  exact not_finite_cover_stratum hw ((finite_of_bijective_fderiv hU hF hK hKU hzero hall).image Φ)
    hnear

end BorderedFloer.Strips
