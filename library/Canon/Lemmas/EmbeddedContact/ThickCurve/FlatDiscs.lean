/-
Integrals of converging thick curves over flat discs.
-/
import Canon.Lemmas.EmbeddedContact.Ends.SmallCircles
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.ThickCurve.Zeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals over flat discs

## Main results

* `EmbeddedContact.eventually_hasWinding_of_analyticOrderAt`: the order of a zero of a holomorphic
  function is its winding number on small circles.
* `EmbeddedContact.TendstoZeros.eventually_setIntegral_eq`: if thick curves tend to the zeros of a
  holomorphic function, then their integrals over a flat disc are in the end the winding number of
  the function on the boundary.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact

open BorderedFloer.Strips.Adjunction in
/-- **The order of a zero** of a holomorphic function is its winding number on small circles. -/
theorem eventually_hasWinding_of_analyticOrderAt {F : ℂ → ℂ} {a : ℂ} {m : ℕ} (hF : AnalyticAt ℂ F a)
    (hm : analyticOrderAt F a = m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Ends.HasWinding (fun t => F (a + r * exp (2 * π * t * I))) 1 m := by
  obtain ⟨g, hg, h0, he⟩ := hF.analyticOrderAt_eq_natCast.1 hm
  have h1 := (hasOrder_sub_pow a m).mul
    (hasOrder_zero_of_ne (hg.eventually_analyticAt.mono fun z hz => hz.continuousAt) h0)
  rw [add_zero] at h1
  exact Ends.eventually_hasWinding_of_hasOrder
    (h1.congr (he.filter_mono nhdsWithin_le_nhds))

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ}

/-- **The integrals over flat discs** tend to the winding numbers. -/
theorem TendstoZeros.eventually_setIntegral_eq (h : TendstoZeros W Z τ f) {c : ℂ × ℂ}
    {L : ℂ →L[ℝ] ℂ × ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hW : ∀ z ∈ closedBall a r, c + L z ∈ W)
    {m : ℤ} (hm : Ends.HasWinding (fun t => f (c + L (a + r * exp (2 * π * t * I)))) 1 m) :
    ∀ᶠ n in atTop, ∫ z in ball a r, τ n (c + L z) ![L 1, L I] = m := by
  have hD (z : ℂ) : HasFDerivAt (fun z => c + L (a + r • z)) (r • L) z := by
    simpa [Function.comp_def] using
      (L.hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul r).const_add a)).const_add c
  have hW' (z : ℂ) (hz : z ∈ closedBall 0 1) : c + L (a + r • z) ∈ W := hW _ (by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz)
  filter_upwards [h.eventually_eq _ m (by fun_prop) hW' (by simpa using hm)] with n hn
  rw [← hn]
  simp only [(hD _).fderiv, smul_apply, apply_smul_pair, integral_const_mul]
  have h1 := Measure.setIntegral_comp_smul_of_pos volume
    (fun z => τ n (c + L (a + z)) ![L 1, L I]) (ball (0 : ℂ) 1) hr
  have h2 := (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (measurableEmbedding_addLeft a) (fun z => τ n (c + L z) ![L 1, L I]) (ball a r)
  rw [preimage_add_ball, sub_self] at h2
  rw [smul_unitBall_of_pos hr, Complex.finrank_real_complex, h2, smul_eq_mul] at h1
  rw [h1, mul_inv_cancel_left₀ (by positivity)]

end EmbeddedContact
