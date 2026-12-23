import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Meromorphic continuation from a half-plane

## Main results

* `ComplementaryLemmas.toMeromorphicNFOn_univ_congr`: two meromorphic functions on `ℂ` that agree on a
  half-plane `Re s > c` have the same meromorphic normal form.
-/

open Filter Topology

namespace ComplementaryLemmas

/-- Two meromorphic functions on `ℂ` that agree on a half-plane agree off a discrete set, so they have
the same meromorphic normal form. -/
theorem toMeromorphicNFOn_univ_congr {f g : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hg : MeromorphicOn g Set.univ) (c : ℝ) (h : ∀ s : ℂ, c < s.re → f s = g s) :
    toMeromorphicNFOn f Set.univ = toMeromorphicNFOn g Set.univ := by
  have hd : MeromorphicOn (f - g) Set.univ := hf.sub hg
  have h2 : meromorphicOrderAt (f - g) ((c + 1 : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show c < ((c + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; exact lt_add_one c)] with s hs
    rw [Pi.sub_apply, h s hs, sub_self]
  ext z
  have hz : f =ᶠ[𝓝[≠] z] g := by
    have hzt : meromorphicOrderAt (f - g) z = ⊤ := by
      by_contra hne
      exact hd.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z)
        (Set.mem_univ _) hne h2
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 hzt] with w hw
    exact sub_eq_zero.1 hw
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ z),
    toMeromorphicNFOn_eq_toMeromorphicNFAt hg (Set.mem_univ z)]
  exact (toMeromorphicNFAt_eventuallyEq_nhds_congr hz).eq_of_nhds

/-- At a point where a meromorphic function is analytic, its normal form has the same value. -/
theorem toMeromorphicNFOn_univ_apply {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {s : ℂ}
    (hs : AnalyticAt ℂ f s) : toMeromorphicNFOn f Set.univ s = f s := by
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
    toMeromorphicNFAt_eq_self.2 hs.meromorphicNFAt]

/-- The Riemann zeta function is analytic away from `1`. -/
theorem analyticAt_riemannZeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  DifferentiableOn.analyticAt (s := {1}ᶜ)
    (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds hs)

/-- The Riemann zeta function is meromorphic on `ℂ`. -/
theorem meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  rcases eq_or_ne s 1 with rfl | hs
  · refine ⟨2, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((differentiableAt_id.sub_const 1).pow 2).smul (differentiableAt_riemannZeta hz)
    · rw [continuousAt_iff_punctured_nhds]
      have h : Tendsto (fun z : ℂ => (z - 1) * ((z - 1) * riemannZeta z)) (𝓝[≠] 1)
          (𝓝 ((1 - 1) * 1)) :=
        (((continuous_id.sub continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds).mul
          riemannZeta_residue_one
      rw [sub_self, zero_mul] at h
      rw [sub_self, zero_pow two_ne_zero, zero_smul]
      refine h.congr fun z => ?_
      rw [smul_eq_mul]
      ring
  · exact (analyticAt_riemannZeta hs).meromorphicAt

end ComplementaryLemmas
