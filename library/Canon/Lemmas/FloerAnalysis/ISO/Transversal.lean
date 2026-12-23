/-
Almost every vertical translate of a graph in a band is transverse to a given curve.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transversal translates of a graph

In a band, let `g` be a periodic function and `α` a smooth curve on the surface.  For almost every
constant `c` the graph of `g + c` is transverse to `α` (Sard's lemma for one real variable), and
it avoids any given countable set.

## Main results

* `FloerAnalysis.Isotopy.IsBand.ae_transverse_graph_add`: transversality for almost every shift.
* `FloerAnalysis.Isotopy.IsBand.ae_graph_add_notMem`: countable sets are avoided for almost every
  shift.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter MeasureTheory
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The shift `c` for which the graph of `g + c` passes through a point of the band. -/
def shiftThrough (G : ℝ × ℝ → S) (g : ℝ → ℝ) (x : S) : ℝ :=
  (invFunOn G {q | |q.2| < 1} x).2 - g (invFunOn G {q | |q.2| < 1} x).1

/-- The shift through a point is the difference of the height and the function. -/
theorem IsBand.shiftThrough_apply (hG : IsBand G) {g : ℝ → ℝ} (hg : Periodic g (2 * π))
    {q : ℝ × ℝ} (hq : |q.2| < 1) : shiftThrough G g (G q) = q.2 - g q.1 := by
  set p := invFunOn G {q | |q.2| < 1} (G q)
  have h1 : |p.2| < 1 := invFunOn_mem (f := G) (s := {r : ℝ × ℝ | |r.2| < 1}) ⟨q, hq, rfl⟩
  have h2 : G p = G q := invFunOn_eq (f := G) (s := {r : ℝ × ℝ | |r.2| < 1}) ⟨q, hq, rfl⟩
  obtain ⟨h3, k, hk⟩ := hG.injective p q h1 hq h2
  show p.2 - g p.1 = _
  rw [h3, show p.1 = q.1 + k * (2 * π) by linarith, hg.int_mul k q.1]

/-- A curve on the surface lifts smoothly to the strip near each of its points in the band, and
the shift through its points is read from the lift. -/
theorem IsBand.exists_lift (hG : IsBand G) {g : ℝ → ℝ} (hgp : Periodic g (2 * π)) {α : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) {σ : ℝ} {q : ℝ × ℝ} (hq : |q.2| < 1)
    (hqα : G q = α σ) :
    ∃ Q : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ Q σ ∧ Q σ = q ∧ α =ᶠ[𝓝 σ] G ∘ Q ∧
      (fun s => shiftThrough G g (α s)) =ᶠ[𝓝 σ] fun s => (Q s).2 - g (Q s).1 := by
  have hloc := hG.isLocalDiffeomorphAt q hq
  have hsrc : α σ ∈ hloc.localInverse.source := hqα ▸ hloc.localInverse_mem_source
  have hval : hloc.localInverse (α σ) = q := by
    rw [← hqα]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hQ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (hloc.localInverse ∘ α) σ :=
    (hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp σ (hα σ)
  have hev : α =ᶠ[𝓝 σ] G ∘ (hloc.localInverse ∘ α) := by
    filter_upwards [hα.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with s hs
    exact (hloc.localInverse_right_inv hs).symm
  refine ⟨hloc.localInverse ∘ α, contMDiffAt_iff_contDiffAt.1 hQ, hval, hev, ?_⟩
  have hin : ∀ᶠ s in 𝓝 σ, |(hloc.localInverse (α s)).2| < 1 :=
    (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp
      hQ.continuousAt)).eventually_lt continuousAt_const (by simpa [hval] using hq)
  filter_upwards [hev, hin] with s hs hs'
  rw [hs]
  exact hG.shiftThrough_apply hgp hs'

/-- **Almost every shift is transverse.** -/
theorem IsBand.ae_transverse_graph_add (hG : IsBand G) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgp : Periodic g (2 * π)) {α : ℝ → S} (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) :
    ∀ᵐ c : ℝ, ∀ σ θ, |g θ + c| < 1 → α σ = G (θ, g θ + c) →
      signedArea (curveVelocity α σ) (curveVelocity (fun u => G (u, g u + c)) θ) ≠ 0 := by
  set U : Set ℝ := {σ | ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = α σ}
  set ψ : ℝ → ℝ := fun σ => shiftThrough G g (α σ)
  have hlift := fun σ (q : ℝ × ℝ) (hq : |q.2| < 1) (hqα : G q = α σ) =>
    hG.exists_lift hgp hα hq hqα
  -- the critical values of `ψ` form a null set
  have hnull : volume (ψ '' {σ | σ ∈ U ∧ deriv ψ σ = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun σ => ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ σ)) (fun σ hσ => ?_)
      fun σ hσ => ?_
    · obtain ⟨q, hq, hqα⟩ := hσ.1
      obtain ⟨Q, hQ, -, -, hψ⟩ := hlift σ q hq hqα
      have hd : ContDiffAt ℝ ∞ ψ σ :=
        ((contDiffAt_snd.comp σ hQ).sub
          (hg.contDiffAt.comp σ (contDiffAt_fst.comp σ hQ))).congr_of_eventuallyEq hψ
      exact (hd.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
    · simp [hσ.2, ContinuousLinearMap.det]
  filter_upwards [compl_mem_ae_iff.2 hnull] with c hc σ θ hθ hαθ
  obtain ⟨Q, hQ, hQσ, hev, hψ⟩ := hlift σ (θ, g θ + c) hθ hαθ.symm
  set v := deriv Q σ
  have hQd : HasDerivAt Q v σ := (hQ.differentiableAt (by simp)).hasDerivAt
  have hgd : HasDerivAt g (deriv g θ) θ := ((hg.differentiable (by simp)) θ).hasDerivAt
  have hψd : HasDerivAt ψ (v.2 - deriv g θ * v.1) σ := by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQd
    have h2 := hgd.comp_of_eq σ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQd) (by simp [hQσ])
    exact (h1.sub h2).congr_of_eventuallyEq hψ
  refine hG.signedArea_curveVelocity_ne_zero hQd
    ((hasDerivAt_id θ).prodMk (hgd.add_const c)) hev EventuallyEq.rfl hQσ (by rw [hQσ]; exact hθ)
    ?_
  intro h0
  refine hc ⟨σ, ⟨⟨(θ, g θ + c), hθ, hαθ.symm⟩, ?_⟩, ?_⟩
  · rw [hψd.deriv]
    simp only at h0
    linarith
  · exact hψ.self_of_nhds.trans (by simp only [hQσ]; ring)

/-- For almost every shift the graph avoids a given countable set. -/
theorem IsBand.ae_graph_add_notMem (hG : IsBand G) {g : ℝ → ℝ} (hgp : Periodic g (2 * π))
    {P : Set S} (hP : P.Countable) :
    ∀ᵐ c : ℝ, ∀ θ, |g θ + c| < 1 → G (θ, g θ + c) ∉ P := by
  filter_upwards [compl_mem_ae_iff.2 ((hP.image (shiftThrough G g)).measure_zero volume)]
    with c hc θ hθ hmem
  refine hc ⟨_, hmem, ?_⟩
  rw [hG.shiftThrough_apply (q := (θ, g θ + c)) hgp hθ]
  ring

end Isotopy

end FloerAnalysis
