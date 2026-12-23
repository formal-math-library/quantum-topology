/-
Functions of a vector that converge with their first derivatives.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Functions that converge with their first derivatives

A family of smooth functions on a convex set with nonempty interior, such as a half space,
converges at a point with its first derivatives. Such limits may be composed, and a factor of a
composition converges if the other factor has an invertible derivative.

## Main definitions

* `BareCurves.TendstoDeriv`: functions that converge at a point with their first derivatives.

## Main results

* `BareCurves.TendstoDeriv.comp`: the chain rule.
* `BareCurves.TendstoDeriv.isLittleO`: differences of values.
* `BareCurves.TendstoDeriv.of_comp_left`: factors of functions that converge.
-/

open Filter Set Topology
open scoped ContDiff

namespace BareCurves

variable {T V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The functions `f t` are smooth on `H` near `y₀`, and tend to the value `w₀` with the derivative
`A` when `t` tends to the limit of `l` and the point to `y₀` in `H`. -/
structure TendstoDeriv (l : Filter T) (H : Set V) (y₀ : V) (f : T → V → W) (w₀ : W)
    (A : V →L[ℝ] W) : Prop where
  contDiffWithinAt : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, ContDiffWithinAt ℝ ∞ (f q.1) H q.2
  tendsto : Tendsto (fun q : T × V => f q.1 q.2) (l ×ˢ 𝓝[H] y₀) (𝓝 w₀)
  tendsto_fderivWithin :
    Tendsto (fun q : T × V => fderivWithin ℝ (f q.1) H q.2) (l ×ˢ 𝓝[H] y₀) (𝓝 A)

variable {l : Filter T} {H : Set V} {y₀ : V} {f : T → V → W} {w₀ : W} {A : V →L[ℝ] W}

/-- Properties of near points hold near them. -/
theorem eventually_eventually_prod {Y : Type*} [TopologicalSpace Y] {H : Set Y} {y₀ : Y}
    {P : T → Y → Prop} (h : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, P q.1 q.2) :
    ∀ᶠ q in l ×ˢ 𝓝[H] y₀, ∀ᶠ y in 𝓝[H] q.2, P q.1 y := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h
  filter_upwards [prod_mem_prod hs (eventually_eventually_nhdsWithin.2 ht)] with q hq
  exact Eventually.mono (show ∀ᶠ y in 𝓝[H] q.2, y ∈ t from hq.2) fun y hy =>
    hst (mk_mem_prod hq.1 hy)

/-- A smooth function does not change. -/
theorem tendstoDeriv_const {g : V → W} (hH : UniqueDiffOn ℝ H) (hy₀ : y₀ ∈ H)
    (hg : ∀ᶠ y in 𝓝[H] y₀, ContDiffWithinAt ℝ ∞ g H y) :
    TendstoDeriv l H y₀ (fun _ => g) (g y₀) (fderivWithin ℝ g H y₀) where
  contDiffWithinAt := tendsto_snd.eventually hg
  tendsto := (hg.self_of_nhdsWithin hy₀).continuousWithinAt.tendsto.comp tendsto_snd
  tendsto_fderivWithin := ((hg.self_of_nhdsWithin hy₀).fderivWithin_right (m := 0) hH (by simp)
    hy₀).continuousWithinAt.tendsto.comp tendsto_snd

/-- A linear function does not change. -/
theorem tendstoDeriv_clm (L : V →L[ℝ] W) (hH : UniqueDiffOn ℝ H) (hy₀ : y₀ ∈ H) :
    TendstoDeriv l H y₀ (fun _ => L) (L y₀) L := by
  have h := tendstoDeriv_const (l := l) (g := L) hH hy₀ (.of_forall fun y =>
    L.contDiff.contDiffWithinAt)
  rwa [L.fderivWithin (hH _ hy₀)] at h

namespace TendstoDeriv

/-- Functions that are equal near a point. -/
theorem congr {f' : T → V → W} (hf : TendstoDeriv l H y₀ f w₀ A)
    (h : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, f' q.1 q.2 = f q.1 q.2) : TendstoDeriv l H y₀ f' w₀ A := by
  have h1 := eventually_eventually_prod (P := fun t y => f' t y = f t y) h
  refine ⟨?_, hf.tendsto.congr' (h.mono fun q hq => hq.symm), hf.tendsto_fderivWithin.congr' ?_⟩
  · filter_upwards [h, h1, hf.contDiffWithinAt] with q h h1 h2
    exact h2.congr_of_eventuallyEq h1 h
  · filter_upwards [h, h1] with q h h1
    exact (EventuallyEq.fderivWithin_eq h1 h).symm

/-- The chain rule. -/
theorem comp {H' : Set W} {g : T → W → W'} {c : W'} {B : W →L[ℝ] W'}
    (hg : TendstoDeriv l H' w₀ g c B) (hf : TendstoDeriv l H y₀ f w₀ A) (hH : UniqueDiffOn ℝ H)
    (hfH : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, f q.1 q.2 ∈ H') :
    TendstoDeriv l H y₀ (fun t y => g t (f t y)) c (B.comp A) := by
  have h1 : Tendsto (fun q : T × V => (q.1, f q.1 q.2)) (l ×ˢ 𝓝[H] y₀) (l ×ˢ 𝓝[H'] w₀) :=
    tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨hf.tendsto, hfH⟩)
  have h2 := h1.eventually hg.contDiffWithinAt
  have h3 := eventually_eventually_prod (P := fun t y => f t y ∈ H') hfH
  have h4 : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, q.2 ∈ H := tendsto_snd.eventually self_mem_nhdsWithin
  refine ⟨?_, hg.tendsto.comp h1, ?_⟩
  · filter_upwards [h2, h3, hf.contDiffWithinAt] with q h2 h3 h5
    exact h2.comp_of_preimage_mem_nhdsWithin _ h5 h3
  · refine ((isBoundedBilinearMap_comp.continuous.tendsto (B, A)).comp
      ((hg.tendsto_fderivWithin.comp h1).prodMk_nhds hf.tendsto_fderivWithin)).congr' ?_
    filter_upwards [h2, h3, hf.contDiffWithinAt, h4] with q h2 h3 h5 h4
    exact (((h2.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_of_tendsto _
      (h5.differentiableWithinAt (by simp)).hasFDerivWithinAt
        (tendsto_nhdsWithin_iff.2 ⟨h5.continuousWithinAt, h3⟩)).fderivWithin (hH _ h4)).symm

/-- A smooth function of functions that converge. -/
theorem comp_contDiffAt {g : W → W'} (hf : TendstoDeriv l H y₀ f w₀ A) (hH : UniqueDiffOn ℝ H)
    (hg : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ g w) :
    TendstoDeriv l H y₀ (fun t y => g (f t y)) (g w₀) ((fderiv ℝ g w₀).comp A) := by
  have h := tendstoDeriv_const (l := l) uniqueDiffOn_univ (mem_univ w₀) (g := g) (by
    simpa [contDiffWithinAt_univ] using hg)
  rw [fderivWithin_univ] at h
  exact h.comp hf hH (.of_forall fun _ => mem_univ _)

/-- Pairs of functions. -/
theorem prodMk {f' : T → V → W'} {w' : W'} {A' : V →L[ℝ] W'} (hf : TendstoDeriv l H y₀ f w₀ A)
    (hf' : TendstoDeriv l H y₀ f' w' A') (hH : UniqueDiffOn ℝ H) :
    TendstoDeriv l H y₀ (fun t y => (f t y, f' t y)) (w₀, w') (A.prod A') := by
  refine ⟨(hf.contDiffWithinAt.and hf'.contDiffWithinAt).mono fun q hq => hq.1.prodMk hq.2,
    hf.tendsto.prodMk_nhds hf'.tendsto, ?_⟩
  refine (((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := W) (G := W') ℝ).continuous.tendsto
    (A, A')).comp (hf.tendsto_fderivWithin.prodMk_nhds hf'.tendsto_fderivWithin)).congr' ?_
  filter_upwards [hf.contDiffWithinAt, hf'.contDiffWithinAt,
    tendsto_snd.eventually self_mem_nhdsWithin] with q h1 h2 h3
  exact (((h1.differentiableWithinAt (by simp)).hasFDerivWithinAt.prodMk
    (h2.differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin (hH _ h3)).symm

/-- **The mean value theorem**: differences of values. -/
theorem isLittleO (hf : TendstoDeriv l H y₀ f w₀ A) (hH : Convex ℝ H) :
    (fun q : T × V × V => f q.1 q.2.1 - f q.1 q.2.2 - A (q.2.1 - q.2.2))
      =o[l ×ˢ (𝓝[H] y₀ ×ˢ 𝓝[H] y₀)] fun q => q.2.1 - q.2.2 := by
  refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (hf.contDiffWithinAt.and
    (hf.tendsto_fderivWithin (Metric.closedBall_mem_nhds A hε)))
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 ht
  have hb : Metric.ball y₀ r ∩ H ∈ 𝓝[H] y₀ := inter_comm H _ ▸
    inter_mem_nhdsWithin H (Metric.ball_mem_nhds y₀ hr)
  filter_upwards [prod_mem_prod hs (prod_mem_prod hb hb)] with q hq
  refine ((convex_ball y₀ r).inter hH).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fderivWithin ℝ (f q.1) H) (fun y hy => ?_) (fun y hy => ?_) hq.2.2 hq.2.1
  · exact ((hst (mk_mem_prod hq.1 (hrt hy))).1.differentiableWithinAt
      (by simp)).hasFDerivWithinAt.mono inter_subset_right
  · exact mem_closedBall_iff_norm.1 (hst (mk_mem_prod hq.1 (hrt hy))).2

/-- **Cancellation.** If `h t` is a factor of functions that converge, and the other factors
converge with an invertible derivative, then `h t` converges. -/
theorem of_comp_left [CompleteSpace W] {H' : Set W} {g : T → W → W'} {c : W'} {A : W ≃L[ℝ] W'}
    {h : T → V → W} {k : T → V → W'} {B : V →L[ℝ] W'}
    (hg : TendstoDeriv l H' w₀ g c (A : W →L[ℝ] W')) (hH' : Convex ℝ H') (hU' : UniqueDiffOn ℝ H')
    (hU : UniqueDiffOn ℝ H) (hk : TendstoDeriv l H y₀ k c B)
    (hh : Tendsto (fun q : T × V => h q.1 q.2) (l ×ˢ 𝓝[H] y₀) (𝓝 w₀))
    (hhH : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, h q.1 q.2 ∈ H')
    (hc : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, g q.1 (h q.1 q.2) = k q.1 q.2) :
    TendstoDeriv l H y₀ h w₀ ((A.symm : W' →L[ℝ] W).comp B) := by
  have h1 : Tendsto (fun q : T × V => (q.1, h q.1 q.2)) (l ×ˢ 𝓝[H] y₀) (l ×ˢ 𝓝[H'] w₀) :=
    tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨hh, hhH⟩)
  -- the factor is continuous
  have h2 : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, ContinuousWithinAt (h q.1) H q.2 := by
    set K := ‖(A.symm : W' →L[ℝ] W)‖
    have hK : 0 ≤ K := norm_nonneg (A.symm : W' →L[ℝ] W)
    have h3 := Asymptotics.isLittleO_iff.1 (hg.isLittleO hH') (c := 1 / (2 * (K + 1)))
      (by positivity)
    have h4 : Tendsto (fun q : T × V × V => (q.1, h q.1 q.2.1, h q.1 q.2.2))
        (l ×ˢ (𝓝[H] y₀ ×ˢ 𝓝[H] y₀)) (l ×ˢ (𝓝[H'] w₀ ×ˢ 𝓝[H'] w₀)) :=
      tendsto_fst.prodMk (((tendsto_snd.comp h1).comp
        (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))).prodMk ((tendsto_snd.comp h1).comp
          (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd))))
    obtain ⟨O, hO, a, ha, h5⟩ := mem_prod_iff.1 (h4.eventually h3)
    obtain ⟨b, hb, hba⟩ := mem_prod_same_iff.1 ha
    obtain ⟨O', hO', b', hb', h6⟩ := mem_prod_iff.1 (hc.and
      (hk.contDiffWithinAt.mono fun q hq => hq.continuousWithinAt))
    filter_upwards [prod_mem_prod (inter_mem hO hO') (inter_mem (inter_mem hb hb')
      (eventually_eventually_nhdsWithin.2 (inter_mem hb hb')))] with q ⟨hq1, hq2, hq3⟩
    have h7 : ∀ᶠ y in 𝓝[H] q.2, ‖h q.1 y - h q.1 q.2‖ ≤ 2 * K * ‖k q.1 y - k q.1 q.2‖ := by
      filter_upwards [hq3] with y hy
      have h8 : ‖g q.1 (h q.1 y) - g q.1 (h q.1 q.2) - A (h q.1 y - h q.1 q.2)‖ ≤
          1 / (2 * (K + 1)) * ‖h q.1 y - h q.1 q.2‖ :=
        h5 (mk_mem_prod hq1.1 (hba (mk_mem_prod hy.1 hq2.1)))
      have h9 : g q.1 (h q.1 y) = k q.1 y := (h6 (mk_mem_prod hq1.2 hy.2)).1
      have h10 : g q.1 (h q.1 q.2) = k q.1 q.2 := (h6 (mk_mem_prod hq1.2 hq2.2)).1
      rw [h9, h10] at h8
      have h11 : ‖h q.1 y - h q.1 q.2‖ ≤ K * ‖A (h q.1 y - h q.1 q.2)‖ := by
        have h12 := (A.symm : W' →L[ℝ] W).le_opNorm (A (h q.1 y - h q.1 q.2))
        rwa [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h12
      have h12 : ‖A (h q.1 y - h q.1 q.2)‖ ≤ ‖k q.1 y - k q.1 q.2‖ +
          1 / (2 * (K + 1)) * ‖h q.1 y - h q.1 q.2‖ := by
        have h13 := norm_le_norm_add_norm_sub (k q.1 y - k q.1 q.2) (A (h q.1 y - h q.1 q.2))
        linarith
      have h13 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
        linarith
      have h14 := mul_le_mul_of_nonneg_left h12 hK
      have h15 := mul_le_mul_of_nonneg_right h13 (norm_nonneg (h q.1 y - h q.1 q.2))
      linarith
    have h8 : ContinuousWithinAt (k q.1) H q.2 := (h6 (mk_mem_prod hq1.2 hq2.2)).2
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at h8 ⊢
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) h7 ?_
    simpa using h8.const_mul (2 * K)
  have h3 : ∀ᶠ q in l ×ˢ 𝓝[H'] w₀, ContDiffWithinAt ℝ ∞ (g q.1) H' q.2 ∧
      (fderivWithin ℝ (g q.1) H' q.2).IsInvertible := hg.contDiffWithinAt.and
    (hg.tendsto_fderivWithin.eventually (ContinuousLinearEquiv.nhds A))
  have h4 : ∀ᶠ q in l ×ˢ 𝓝[H] y₀, ContDiffWithinAt ℝ ∞ (h q.1) H q.2 := by
    obtain ⟨O, hO, b, hb, h5⟩ := mem_prod_iff.1 h3
    obtain ⟨U', hU'o, hU'w, hU'b⟩ := mem_nhdsWithin.1 hb
    obtain ⟨O', hO', b', hb', h6⟩ := mem_prod_iff.1 (((hh.eventually
      (hU'o.mem_nhds hU'w)).and hhH).and ((hk.contDiffWithinAt.and h2).and hc))
    obtain ⟨U, hUo, hUy, hUb⟩ := mem_nhdsWithin.1 hb'
    filter_upwards [prod_mem_prod (inter_mem hO hO')
      (inter_mem_nhdsWithin H (hUo.mem_nhds hUy))] with q ⟨hq, hqU⟩
    have h7 {y} (hy : y ∈ H ∩ U) := h6 (mk_mem_prod hq.2 (hUb ⟨hy.2, hy.1⟩))
    have h8 {w} (hw : w ∈ H' ∩ U') := h5 (mk_mem_prod hq.1 (hU'b ⟨hw.2, hw.1⟩))
    refine (Manifold.contDiffOn_of_comp_left (hU.inter hUo) (hU'.inter hU'o) (G := g q.1)
      (fun w hw => (h8 hw).1.mono inter_subset_left) (fun w hw => ?_)
      (fun y hy => ⟨(h7 hy).1.2, (h7 hy).1.1⟩) (fun y hy => (h7 hy).2.1.2.mono inter_subset_left)
      (ContDiffOn.congr (f := k q.1) (fun y hy => (h7 hy).2.1.1.mono inter_subset_left)
        fun y hy => (h7 hy).2.2) q.2 hqU).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin H (hUo.mem_nhds hqU.2))
    rw [fderivWithin_inter (hU'o.mem_nhds hw.2)]
    exact (h8 hw).2
  refine ⟨h4, hh, ?_⟩
  have h5 : ContinuousAt (ContinuousLinearMap.inverse : (W →L[ℝ] W') → W' →L[ℝ] W) A :=
    (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) A).continuousAt
  rw [ContinuousAt, ContinuousLinearMap.inverse_equiv] at h5
  refine ((isBoundedBilinearMap_comp.continuous.tendsto ((A.symm : W' →L[ℝ] W), B)).comp
    ((h5.comp (hg.tendsto_fderivWithin.comp h1)).prodMk_nhds hk.tendsto_fderivWithin)).congr' ?_
  filter_upwards [h1.eventually h3, eventually_eventually_prod (P := fun t y => h t y ∈ H' ∧
    g t (h t y) = k t y) (hhH.and hc), h4, hk.contDiffWithinAt,
    tendsto_snd.eventually self_mem_nhdsWithin] with q ⟨h6, h7⟩ h8 h9 h10 h11
  have h12 := ((h6.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_of_tendsto _
    (h9.differentiableWithinAt (by simp)).hasFDerivWithinAt
      (tendsto_nhdsWithin_iff.2 ⟨h9.continuousWithinAt, h8.mono fun y hy => hy.1⟩))
  have h13 := (hU _ h11).eq h12 ((h10.differentiableWithinAt
    (by simp)).hasFDerivWithinAt.congr_of_eventuallyEq (h8.mono fun y hy => hy.2)
      (h8.self_of_nhdsWithin h11).2)
  refine ContinuousLinearMap.ext fun v => ?_
  have h14 := congrArg (fun L : V →L[ℝ] W' => (fderivWithin ℝ (g q.1) H' (h q.1 q.2)).inverse (L v))
    h13
  exact h14.symm.trans (h7.inverse_apply_self _)

end TendstoDeriv

end BareCurves
