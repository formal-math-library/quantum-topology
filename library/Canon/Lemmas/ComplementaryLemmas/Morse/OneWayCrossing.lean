/-
Trajectories that cross a hypersurface in one direction only.
-/
import Canon.Lemmas.Links2.Morse.Trajectory
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Trajectories that cross a hypersurface in one direction

Let a closed subset `S` of a manifold be the frontier of two disjoint open sets `U` and `V`, and let
every trajectory of a vector field that meets `S` cross it there from `U` to `V`. Then a trajectory that
meets `S` has been in `U` at all times before and stays in `V` at all times after. The zero level of a
function that increases along the field is such a subset.

## Main results

* `ComplementaryLemmas.Morse.eventually_lt_and_lt`: a trajectory crosses a level of an increasing function;
* `ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Ici`: after the crossing a trajectory stays in `V`;
* `ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Iic`: before the crossing it has been in `U`.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ξ : ∀ x : M, TangentSpace I x} {g : M → ℝ} {γ : ℝ → M} {S U V : Set M} {t : ℝ}

/-- If a function increases along the field at a point, then a trajectory through the point comes from
smaller values and goes to greater ones. -/
theorem eventually_lt_and_lt (hγ : IsMIntegralCurveAt γ ξ 0) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g (γ 0))
    (h : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) g (γ 0) (ξ (γ 0))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g (γ (-t)) < g (γ 0) ∧ g (γ 0) < g (γ t) := by
  have hd : HasDerivAt (fun t => g (γ t)) (mfderiv I 𝓘(ℝ, ℝ) g (γ 0) (ξ (γ 0))) 0 := by
    have h₁ := hg.hasMFDerivAt.comp 0 hγ.self_of_nhds
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℝ, L = (mfderiv I 𝓘(ℝ, ℝ) g (γ 0)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (γ 0))) := ⟨_, rfl⟩
    have h₂ : HasFDerivAt (fun t => g (γ t)) L 0 := hL ▸ hasMFDerivAt_iff_hasFDerivAt.1 h₁
    refine h₂.hasDerivAt.congr_deriv ?_
    rw [hL]
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) g (γ 0)) (one_smul ℝ (ξ (γ 0)))
  have hs := hd.tendsto_slope.eventually_const_lt h
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.2 (mem_Ioi.1 ht).ne'⟩
  filter_upwards [hneg.eventually hs,
    hs.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) => (mem_Ioi.1 ht).ne'),
    self_mem_nhdsWithin] with t h₁ h₂ h0
  rw [slope_def_field, sub_zero] at h₁ h₂
  refine ⟨sub_neg.1 ((div_pos_iff.1 h₁).resolve_left fun h => ?_).1, ?_⟩
  · exact (mem_Ioi.1 h0).not_gt (neg_pos.1 h.2)
  · exact sub_pos.1 ((div_pos_iff_of_pos_right h0).1 h₂)

variable [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- A trajectory that meets the common frontier stays on the second side at all later times, if the
trajectories cross the frontier from the first side to the second only. -/
theorem mem_of_isMIntegralCurveOn_Ici
    (hξ : ContMDiff I I.tangent 1 fun x => (⟨x, ξ x⟩ : TangentBundle I M)) (hV : IsOpen V)
    (hd : Disjoint U V) (hfV : frontier V = S)
    (hcr : ∀ γ : ℝ → M, IsMIntegralCurveAt γ ξ 0 → γ 0 ∈ S → ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (-t) ∈ U ∧ γ t ∈ V)
    (hγ : IsMIntegralCurveOn γ ξ (Ici 0)) (hx : γ 0 ∈ S) (ht : 0 < t) : γ t ∈ V := by
  -- just after the time zero the trajectory is in `V`
  have h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ V := by
    obtain ⟨β, hβ0, hβ⟩ :=
      exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) (hξ (γ 0))
    obtain ⟨ε, hε, hβ⟩ := isMIntegralCurveAt_iff'.1 hβ
    have hβ' : IsMIntegralCurveOn β ξ (Ioc (-ε) 0) := hβ.mono fun t ht => by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ⟨ht.1, ht.2.trans_lt hε⟩
    have h₁ := Published2.Morse.isMIntegralCurveOn_ite (neg_lt_zero.2 hε) one_pos hβ'
      (hγ.mono Ico_subset_Ici_self) hβ0
    filter_upwards [hcr _ (h₁.isMIntegralCurveAt (Ioo_mem_nhds (neg_lt_zero.2 hε) one_pos))
      (by rwa [if_pos le_rfl, hβ0]), self_mem_nhdsWithin] with s hs hs0
    simpa [(mem_Ioi.1 hs0).not_ge] using hs.2
  obtain ⟨s, hs, hs0, hst⟩ := (h0.and (Ioo_mem_nhdsGT ht)).exists
  by_contra hn
  -- the first time at which it would leave `V`
  have hK : IsCompact (Icc s t ∩ γ ⁻¹' Vᶜ) :=
    isCompact_Icc.of_isClosed_subset ((hγ.continuousOn.mono fun r hr => hs0.le.trans hr.1)
      |>.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl) inter_subset_left
  obtain ⟨r, ⟨hr, hrV⟩, hmin⟩ := hK.exists_isLeast ⟨t, ⟨hst.le, le_rfl⟩, hn⟩
  have hsr : s < r := lt_of_le_of_ne hr.1 fun e => hrV (e ▸ hs)
  have hr0 : 0 < r := hs0.trans hsr
  have hev : ∀ᶠ q in 𝓝[<] r, γ q ∈ V := by
    filter_upwards [Ioo_mem_nhdsLT hsr] with q hq
    by_contra hqV
    exact hq.2.not_ge (hmin ⟨⟨hq.1.le, hq.2.le.trans hr.2⟩, hqV⟩)
  have hfr : γ r ∈ S := by
    rw [← hfV, hV.frontier_eq]
    exact ⟨mem_closure_of_tendsto ((hγ.continuousOn.continuousAt (Ici_mem_nhds hr0)).tendsto.mono_left
      nhdsWithin_le_nhds) hev, hrV⟩
  have hcomp := hcr (γ ∘ (· + r)) (by
    simpa using (hγ.isMIntegralCurveAt (Ici_mem_nhds hr0)).comp_add r) (by simpa using hfr)
  have hlim : Tendsto (fun q => r - q) (𝓝[<] r) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' r 0 (sub_self r)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun q hq => mem_Ioi.2 (sub_pos.2 hq)⟩
  obtain ⟨q, hq, hq'⟩ := (hev.and (hlim.eventually hcomp)).exists
  exact disjoint_left.1 hd (by simpa using hq'.1) hq

/-- A trajectory that meets the common frontier has been on the first side at all earlier times, if the
trajectories cross the frontier from the first side to the second only. -/
theorem mem_of_isMIntegralCurveOn_Iic
    (hξ : ContMDiff I I.tangent 1 fun x => (⟨x, ξ x⟩ : TangentBundle I M)) (hU : IsOpen U)
    (hd : Disjoint U V) (hfU : frontier U = S)
    (hcr : ∀ γ : ℝ → M, IsMIntegralCurveAt γ ξ 0 → γ 0 ∈ S → ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (-t) ∈ U ∧ γ t ∈ V)
    (hγ : IsMIntegralCurveOn γ ξ (Iic 0)) (hx : γ 0 ∈ S) (ht : t < 0) : γ t ∈ U := by
  have hrev : IsMIntegralCurveOn (γ ∘ (· * (-1))) (-ξ) (Ici 0) := by
    have h := hγ.comp_mul (-1)
    rw [neg_smul, one_smul] at h
    exact h.mono fun t ht => by simpa using ht
  have h := mem_of_isMIntegralCurveOn_Ici (t := -t) hξ.neg_section hU hd.symm hfU (fun δ hδ h0 => ?_)
    hrev (by simpa using hx) (neg_pos.2 ht)
  · simpa using h
  · have h₁ := hδ.comp_mul_ne_zero (neg_ne_zero.2 one_ne_zero)
    rw [neg_smul, one_smul, neg_neg, zero_div] at h₁
    filter_upwards [hcr _ h₁ (by simpa using h0)] with s hs
    simpa [and_comm] using hs

end ComplementaryLemmas.Morse
