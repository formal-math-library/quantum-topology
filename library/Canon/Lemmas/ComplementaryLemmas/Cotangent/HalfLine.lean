/-
The graph of `n/x dx` over the half-line has one point at infinity.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.FlatGeodesic
import Canon.Lemmas.ComplementaryLemmas.Cotangent.Line

/-!
# The half-line at infinity

The covectors `n/x dx` over the half-line `x > 0` have one limit at infinity: `dx` over `0`.
-/

open Set Manifold Filter
open MicrolocalSheaf (ofPair toPair continuous_ofPair continuous_toPair)
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CotangentLine

/-- **The graph of `n/x dx` has one point at infinity**: the covector `dx` over `0`. -/
theorem boundaryAtInfinity_halfLineGraph {n : ℝ} (hn : 0 < n) :
    boundaryAtInfinity isRiemannianMetric_flatMetric (halfLineGraph n) = {covector 0 1} := by
  set F := comap (fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ =>
    CotangentSpace.covectorNorm (flatMetric p.proj) p.2) atTop ⊓ 𝓟 (halfLineGraph n) with hF
  have h1 : Tendsto (fun s : ℝ => covector (n / s) s) atTop F := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · refine tendsto_abs_atTop_atTop.congr fun s => ?_
      rw [Function.comp_apply, covectorNorm_eq_abs_coeff, coeff_covector]
    · filter_upwards [eventually_gt_atTop 0] with s hs
      refine ⟨div_pos hn hs, ?_⟩
      rw [coeff_covector, proj_covector, div_div_cancel₀ hn.ne']
  have h2 : F.NeBot := h1.neBot
  have h3 : Tendsto (fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => (⟨p.proj,
      (CotangentSpace.covectorNorm (flatMetric p.proj) p.2)⁻¹ • p.2⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ))
      F (𝓝 (covector 0 1)) := by
    have h4 : Tendsto (fun s : ℝ => covector (n / s) 1) atTop (𝓝 (covector 0 1)) :=
      ((continuous_ofPair.comp (Continuous.prodMk_left (1 • ContinuousLinearMap.id ℝ ℝ))).tendsto
        0).comp (tendsto_const_nhds.div_atTop tendsto_id)
    refine (h4.comp (tendsto_comap.mono_left inf_le_left : Tendsto (fun p : CotangentBundle
      𝓘(ℝ, ℝ) ℝ => CotangentSpace.covectorNorm (flatMetric p.proj) p.2) F atTop)).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
    have h5 : 0 < coeff p := hp.2 ▸ div_pos hn hp.1
    have h6 : CotangentSpace.covectorNorm (flatMetric p.proj) p.2 = coeff p := by
      rw [covectorNorm_eq_abs_coeff, abs_of_pos h5]
    rw [Function.comp_apply, h6]
    refine ext_coeff ?_ ?_
    · change n / coeff p = p.proj
      rw [hp.2, div_div_cancel₀ hn.ne']
    · rw [coeff_covector]
      exact (inv_mul_cancel₀ h5.ne').symm
  ext q
  constructor
  · intro h
    have h4 : ClusterPt (toPair q) (𝓝 (toPair (covector 0 1))) :=
      ClusterPt.mono (h.tendsto_comp (continuous_toPair.tendsto q))
        ((continuous_toPair.tendsto _).comp h3)
    have h5 : toPair q = toPair (covector 0 1) := eq_of_nhds_neBot h4
    exact congrArg ofPair h5
  · rintro rfl
    exact h3.mapClusterPt

end ComplementaryLemmas.CotangentLine
