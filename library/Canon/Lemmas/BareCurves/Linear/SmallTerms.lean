/-
Small terms of order one in operators along a curve.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.Fields
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Small terms of order one

Operators along a curve are compared with those along nearby curves up to terms of order one that
tend to zero.

## Main definition

* `BareCurves.IsSmallTerm u τ₀ G`: operators of order one that tend to zero.

## Main results

* `BareCurves.continuous_field_apply`: smooth fields of linear maps carry continuous fields to
  continuous fields.
* `BareCurves.IsSmallTerm.comp`: small terms between fields of linear maps are small.
* `BareCurves.exists_norm_tgt_le`: small combinations of forms are small.
-/

open Filter FloerAnalysis.Orientation Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The operators `G τ` of order at most one on the fields along `u` are linear, depend continuously
on `τ` and are zero for `τ₀`. -/
structure IsSmallTerm (u : S → X) {Θ : Type*} [TopologicalSpace Θ] (τ₀ : Θ)
    (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) : Prop where
  map_add : ∀ τ w w', IsSmoothAlong u w → IsSmoothAlong u w' → G τ (w + w') = G τ w + G τ w'
  map_smul : ∀ τ (c : ℝ) w, IsSmoothAlong u w → G τ (c • w) = c • G τ w
  apply_eq_zero : ∀ τ w p, IsSmoothAlong u w → w p = 0 → alongDeriv u w p = 0 → G τ w p = 0
  continuous : ∀ w, IsSmoothAlong u w → Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
    (⟨u q.2.1, G q.1 w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)
  apply_self : ∀ w, IsSmoothAlong u w → G τ₀ w = 0

section Maps

variable [FiniteDimensional ℝ E] [T2Space S] {u : S → X} {I : S → E →L[ℝ] E}
  (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
  (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p))
include hu hI

/-- Smooth fields of linear maps carry continuous fields over other spaces to continuous fields. -/
theorem continuous_field_apply {Z : Type*} [TopologicalSpace Z] {h : Z → S} {w : Z → E}
    (hh : Continuous h)
    (hw : Continuous fun q => (⟨u (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    Continuous fun q => (⟨u (h q), I (h q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  continuous_iff_continuousAt.2 fun q => (FiberBundle.continuousAt_totalSpace E _).2
    ⟨(hu.continuous.comp hh).continuousAt, by
      refine (((contMDiffAt_inChart hu hI (h q)).continuousAt.comp hh.continuousAt).clm_apply
        ((FiberBundle.continuousAt_totalSpace E _).1
          hw.continuousAt).2).congr_of_eventuallyEq ?_
      filter_upwards [(hu.continuous.comp hh).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u (h q)))] with r hr
      have hr' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u (h r))
      refine congrArg (fun e => tangentCoordChange 𝓘(ℝ, E) (u (h r)) (u (h q)) (u (h r))
        (I (h r) e)) ?_
      exact ((tangentCoordChange_comp ⟨⟨hr', hr⟩, hr'⟩).trans (tangentCoordChange_self hr')).symm⟩

/-- Smooth fields of linear maps keep zeros of order two. -/
theorem alongDeriv_apply_eq_zero {w : S → E} {p : S} (hw : IsSmoothAlong u w) (h0 : w p = 0)
    (h1 : alongDeriv u w p = 0) : alongDeriv u (fun q => I q (w q)) p = 0 := by
  have h2 := hasMFDerivAt_clm_apply
    ((contMDiffAt_inChart hu hI p).mdifferentiableAt (by simp)).hasMFDerivAt
    ((contMDiffAt_field_iff.1 (hw p)).2.mdifferentiableAt (by simp)).hasMFDerivAt
  refine (h2.congr_of_eventuallyEq ?_).mfderiv.trans ?_
  · filter_upwards [(hu p).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))] with q hq
    have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u q)
    simp only [ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩, tangentCoordChange_self hq']
  · have h3 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, E)
      (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q)) p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] E) = 0 := h1
    rw [h3, h0, map_zero, map_zero, add_zero]
    exact ContinuousLinearMap.comp_zero _

end Maps

/-- Small terms between smooth fields of linear maps are small. -/
theorem IsSmallTerm.comp [FiniteDimensional ℝ E] [T2Space S] {u : S → X} {Θ : Type*}
    [TopologicalSpace Θ] {τ₀ : Θ} {G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hG : IsSmallTerm u τ₀ G) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {B C : S → E →L[ℝ] E}
    (hB : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => B p (w p))
    (hC : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => C p (w p)) :
    IsSmallTerm u τ₀ fun τ w p => (B p).comp (G τ (fun q => C q (w q)) p) where
  map_add τ w w' hw hw' := by
    have h1 : (fun q => C q ((w + w') q)) = (fun q => C q (w q)) + fun q => C q (w' q) :=
      funext fun q => (C q).map_add _ _
    beta_reduce
    rw [h1, hG.map_add τ _ _ (hC _ hw) (hC _ hw')]
    exact funext fun p => ContinuousLinearMap.comp_add _ _ _
  map_smul τ c w hw := by
    have h1 : (fun q => C q ((c • w) q)) = c • fun q => C q (w q) :=
      funext fun q => (C q).map_smul c _
    beta_reduce
    rw [h1, hG.map_smul τ c _ (hC _ hw)]
    exact funext fun p => ContinuousLinearMap.comp_smul _ _ _
  apply_eq_zero τ w p hw h0 h1 := by
    beta_reduce
    rw [hG.apply_eq_zero τ _ p (hC _ hw) (by rw [h0, map_zero])
      (alongDeriv_apply_eq_zero hu hC hw h0 h1), ContinuousLinearMap.comp_zero]
  continuous w hw := continuous_field_apply hu hB
    ((FiberBundle.continuous_proj _ _).comp continuous_snd) (hG.continuous _ (hC _ hw))
  apply_self w hw := by
    beta_reduce
    rw [hG.apply_self _ (hC _ hw)]
    exact funext fun p => ContinuousLinearMap.comp_zero _

/-- Small combinations of forms along a curve are small. -/
theorem exists_norm_tgt_le {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {u : S → X} (hu : Continuous u)
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT : ∀ f ∈ T0, Continuous fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {A : T0 →ₗ[ℝ] V} (hA : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → T0),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
          Continuous fun τ => A (f τ)) {m : ℕ}
    {η : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hη : ∀ j, η j ∈ T0) :
    ∃ C, ∀ (a : Fin m → S → ℝ) (c : ℝ), 0 ≤ c → (∀ j p, |a j p| ≤ c) → ∀ f : T0,
      (∀ p, f.1 p = ∑ j, a j p • η j p) → ‖A f‖ ≤ C * c := by
  open UniformConvergence in
  let Θ : Type := {a : (Fin m × S) →ᵤ ℝ // ∃ f : T0, ∀ p, f.1 p = ∑ j, a (j, p) • η j p}
  choose F hF using fun a : Θ => a.2
  have h1 : Continuous fun τ => A (F τ) := by
    refine hA F (continuous_iff_continuousAt.2 fun q₀ =>
      (FiberBundle.continuousAt_totalSpace E _).2 ⟨?_, ?_⟩)
    · exact (hu.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)).continuousAt
    let T (q : Θ × TangentBundle (𝓡∂ 2) S) : E →L[ℝ] E :=
      tangentCoordChange 𝓘(ℝ, E) (u q.2.1) (u q₀.2.1) (u q.2.1)
    have h2 {f} (hf : f ∈ T0) : ContinuousAt (fun q => T q (f q.2.1 q.2.2)) q₀ :=
      ((FiberBundle.continuousAt_totalSpace E _).1 ((hT f hf).comp continuous_snd).continuousAt).2
    have h3 (j) : Tendsto (fun q : Θ × TangentBundle (𝓡∂ 2) S => q.1.1 (j, q.2.1) -
        q₀.1.1 (j, q.2.1)) (𝓝 q₀) (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        (Metric.eball_mem_nhds q₀.1 (ENNReal.ofReal_pos.2 hε))] with q hq
      rw [dist_zero_right, ← dist_eq_norm, ← edist_lt_ofReal]
      exact UniformFun.edist_eval_le.trans_lt hq
    have h4 : ContinuousAt (fun q => T q ((F q₀.1).1 q.2.1 q.2.2) + ∑ j, (q.1.1 (j, q.2.1) -
        q₀.1.1 (j, q.2.1)) • T q (η j q.2.1 q.2.2)) q₀ := by
      refine (h2 (F q₀.1).2).add ?_
      have h5 := tendsto_finsetSum Finset.univ fun j _ => (h3 j).smul (h2 (hη j))
      simp only [zero_smul, Finset.sum_const_zero] at h5
      simpa [ContinuousAt] using h5
    refine h4.congr (.of_forall fun q => ?_)
    have h5 (b : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
        T q ((∑ j, b j • η j q.2.1) v) = ∑ j, b j • T q (η j q.2.1 v) := by simp
    change T q ((F q₀.1).1 q.2.1 q.2.2) + _ = T q ((F q.1).1 q.2.1 q.2.2)
    rw [hF, hF]
    refine (congrArg (· + _) (h5 (fun j => q₀.1.1 (j, q.2.1)) q.2.2)).trans
      (Eq.trans ?_ (h5 (fun j => q.1.1 (j, q.2.1)) q.2.2).symm)
    simp only [sub_smul, Finset.sum_sub_distrib, add_sub_cancel]
  have hF' (a : Θ) (f : T0) (hf : ∀ p, f.1 p = ∑ j, a.1 (j, p) • η j p) : F a = f :=
    Subtype.ext (funext fun p => (hF a p).trans (hf p).symm)
  let a₀ : Θ := ⟨fun _ => 0, 0, fun p => by simp⟩
  have h2 : A (F a₀) = 0 := by rw [hF' a₀ 0 fun p => by simp [a₀], map_zero]
  obtain ⟨r, hr, hr'⟩ := EMetric.mem_nhds_iff.1
    (h1.norm.continuousAt.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [h2] :
      ‖A (F a₀)‖ < 1))
  obtain ⟨δ, hδ, hδr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  refine ⟨(δ : ℝ)⁻¹, fun a c hc ha f hf => ?_⟩
  rcases hc.eq_or_lt with rfl | hc
  · have h3 : f = 0 := Subtype.ext (funext fun p => (hf p).trans (by
      simp [abs_nonpos_iff.1 (ha _ p)]))
    rw [h3, map_zero, norm_zero, mul_zero]
  let b : Θ := ⟨fun q => δ / c * a q.1 q.2, (δ / c : ℝ) • f, fun p => by
    simp [hf, Finset.smul_sum, mul_smul]⟩
  have h3 : edist b a₀ ≤ δ := UniformFun.edist_le.2 fun q => by
    change edist (δ / c * a q.1 q.2) 0 ≤ δ
    rw [edist_dist, dist_zero_right, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal, div_mul_eq_mul_div, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (ha _ _) δ.2
  have h4 : ‖A (F b)‖ < 1 := hr' (h3.trans_lt hδr)
  rw [hF' b ((δ / c : ℝ) • f) fun p => by simp [b, hf, Finset.smul_sum, mul_smul], map_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_lt_one hc] at h4
  rw [inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast hδ), mul_comm]
  exact h4.le

end BareCurves

end
