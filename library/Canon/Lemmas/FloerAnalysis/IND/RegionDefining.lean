/-
Defining functions of a family of smooth circles on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.Bands
import Canon.Lemmas.FloerAnalysis.IND.RegionGradient
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Defining functions of a family of circles

A family of disjoint smooth circles on a compact Riemann surface is the zero set of a smooth
non-negative function that is, near the circles, the square of a function without critical
points: the second band coordinate, and one away from the bands.

## Main results

* `FloerAnalysis.RegionIndex.exists_defining`: the two functions.
* `FloerAnalysis.RegionIndex.re_conj_gradient_mul_velocity`: a function that vanishes on a curve
  has its gradient orthogonal to the velocity.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The velocity of a closed curve read as a periodic curve on the line. -/
theorem curveVelocity_comp_exp {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (θ : ℝ) :
    curveVelocity (fun θ : ℝ => c (Circle.exp θ)) θ = velocity c (Circle.exp θ) := by
  unfold curveVelocity
  rw [((hc θ).mdifferentiableAt one_ne_zero).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, id]
  exact (hasDerivAt_velocity hc θ).hasFDerivAt.fderiv ▸ one_smul ℝ _

/-- A smooth function on a neighbourhood of a point, read in a holomorphic chart, is
differentiable. -/
theorem differentiableAt_comp_symm {f : S → ℝ} {p : S}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 f p) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hp : p ∈ φ.source) :
    DifferentiableAt ℝ (f ∘ φ.symm) (φ p) := by
  obtain ⟨U, hU, hfU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  have hc := contDiffOn_comp_symm (n := 1) (hfU.mono hVU) hφ
  exact ((hc.differentiableOn one_ne_zero) _ ⟨φ.map_source hp, by simpa [φ.left_inv hp] using hpV⟩)
    |>.differentiableAt ((φ.isOpen_inter_preimage_symm hV).mem_nhds
      ⟨φ.map_source hp, by simpa [φ.left_inv hp] using hpV⟩)

/-- The gradient of a function that vanishes on a curve is orthogonal to the velocity. -/
theorem re_conj_gradient_mul_velocity {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {f : S → ℝ} {s : Circle}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 f (c s)) (h0 : ∀ᶠ u in 𝓝 s, f (c u) = 0) :
    (conj (chartGradient f (c s)) * velocity c s).re = 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  set φ := chartAt ℂ (c (Circle.exp θ)) with hφ
  have hd := differentiableAt_comp_symm hf (chartAt_mem _) (mem_chart_source ℂ (c (Circle.exp θ)))
  rw [← hφ] at hd
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_velocity hc θ)
  have hzero : ((f ∘ φ.symm) ∘ fun u : ℝ => φ (c (Circle.exp u))) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (mem_chart_source ℂ (c (Circle.exp θ)))),
      Circle.exp.continuous.continuousAt.eventually h0] with u hu hu0
    simp [φ.left_inv hu, hu0]
  have h := (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hzero
  have := hcomp.unique h
  rwa [chartGradient, ← apply_eq_re]

/-- A smooth real function equal to the square near zero, positive away from zero and one far
from zero. -/
theorem exists_cutSquare : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, 0 ≤ b t) ∧
    (∀ t, b t = 0 ↔ t = 0) ∧ (∀ t, |t| ≤ 1 / 4 → b t = t ^ 2) ∧ ∀ t, 1 / 2 ≤ |t| → b t = 1 := by
  set β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ with hβ
  refine ⟨fun t => β t * t ^ 2 + (1 - β t), ?_, fun t => ?_, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩ <;> (try dsimp only)
  · exact (β.contDiff.mul (contDiff_id.pow 2)).add (contDiff_const.sub β.contDiff)
  · exact add_nonneg (mul_nonneg β.nonneg (sq_nonneg t)) (sub_nonneg.2 β.le_one)
  · have h1 := mul_nonneg (β.nonneg (x := t)) (sq_nonneg t)
    have h2 := sub_nonneg.2 (β.le_one (x := t))
    constructor
    · intro h
      have h3 : β t = 1 := by linarith [(add_eq_zero_iff_of_nonneg h1 h2).1 h]
      rw [h3] at h
      exact eq_zero_of_pow_eq_zero (by linarith : t ^ 2 = 0)
    · rintro rfl
      simp [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]
  · rw [β.one_of_mem_closedBall (by simpa [hβ] using ht)]
    ring
  · rw [β.zero_of_le_dist (by simpa [hβ] using ht)]
    ring

/-- **Defining functions of a family of circles.** -/
theorem exists_defining [CompactSpace S] {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    ∃ (U : Set S) (T H : S → ℝ), IsOpen U ∧ (⋃ k, range (c k)) ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T U ∧ (∀ x ∈ U, T x = 0 ↔ x ∈ ⋃ k, range (c k)) ∧
      (∀ x ∈ U, chartGradient T x ≠ 0) ∧
      (∀ k s, (conj (chartGradient T (c k s)) * velocity (c k) s).re = 0) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, 0 ≤ H x) ∧
      (∀ x, H x = 0 ↔ x ∈ ⋃ k, range (c k)) ∧ ∀ x ∈ U, H x = T x ^ 2 := by
  classical
  set γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ) with hγ
  have hper : ∀ k, Periodic (γ k) (2 * Real.pi) := fun k θ => by
    simp only [hγ, Circle.periodic_exp θ]
  have hne : ∀ k s, curveVelocity (γ k) s ≠ 0 := fun k s => by
    rw [curveVelocity_comp_exp (hc.contMDiff k)]
    exact hc.velocity_ne_zero k _
  have hinj : ∀ k s t, γ k s = γ k t → ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun k s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective k h)
    exact ⟨m, by linarith⟩
  have hrange : ∀ k, range (γ k) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hGper, hG0, hGloc, hGinj, hGsame⟩ := exists_bands hs hper hne hinj
    (fun i j hij => by
      show Disjoint (range (γ i)) (range (γ j))
      rw [hrange, hrange]; exact hc.disjoint hij)
    isClosed_empty (fun _ => disjoint_bot_right)
  -- the second coordinate on the bands
  set T : S → ℝ := fun x =>
    if h : ∃ (k : Fin d) (q : ℝ × ℝ), |q.2| < 1 ∧ G k q = x then h.choose_spec.choose.2 else 0
    with hT
  have hTG : ∀ k q, |q.2| < 1 → T (G k q) = q.2 := by
    intro k q hq
    have h : ∃ (k' : Fin d) (q' : ℝ × ℝ), |q'.2| < 1 ∧ G k' q' = G k q := ⟨k, q, hq, rfl⟩
    simp only [hT, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
    have hk := hGsame _ k _ q h1 hq h2
    have h3 : G k h.choose_spec.choose = G k q := (congrFun (congrArg G hk.symm) _).trans h2
    exact (hGinj k _ q h1 hq h3).1
  set strip : Set (ℝ × ℝ) := {q | |q.2| < 1} with hstrip
  have hstripo : IsOpen strip := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  -- near a point of a band the function is smooth
  have hlocal : ∀ k q, q ∈ strip → ∀ W : Set (ℝ × ℝ), IsOpen W → q ∈ W → W ⊆ strip →
      G k '' W ∈ 𝓝 (G k q) ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T (G k q) ∧
      chartGradient T (G k q) ≠ 0 := by
    intro k q hq W hW hqW hWs
    obtain ⟨Φ, hqΦ, hΦ⟩ := (hGloc k q hq).2
    have hGq : G k q = Φ q := hΦ hqΦ
    have hO : Φ '' (Φ.source ∩ W) ∈ 𝓝 (Φ q) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Φ.open_source.inter hW) inter_subset_left).mem_nhds ⟨q, ⟨hqΦ, hqW⟩, rfl⟩
    have hO' : G k '' W ∈ 𝓝 (Φ q) := mem_of_superset hO (by
      rintro _ ⟨r, ⟨hr, hrW⟩, rfl⟩
      exact ⟨r, hrW, hΦ hr⟩)
    have hev : ∀ᶠ y in 𝓝 (Φ q), T y = (Φ.symm y).2 := by
      filter_upwards [hO] with y hy
      obtain ⟨r, ⟨hr, hrW⟩, rfl⟩ := hy
      have hl : Φ.symm.toPartialEquiv (Φ.toPartialEquiv r) = r := Φ.left_inv' hr
      rw [hl]
      exact (congrArg T (hΦ hr).symm).trans (hTG k r (hWs hrW))
    have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T (Φ q) :=
      ((contDiff_snd.contMDiff.contMDiffAt).comp _
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source' hqΦ))))
        |>.congr_of_eventuallyEq hev
    rw [hGq]
    refine ⟨hO', hsm, fun h0 => ?_⟩
    set φ := chartAt ℂ (Φ q) with hφ
    have hd := differentiableAt_comp_symm (hsm.of_le (by simp)) (chartAt_mem _)
      (mem_chart_source ℂ (Φ q))
    rw [← hφ] at hd
    have hin : DifferentiableAt ℝ (φ ∘ Φ) q := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 (φ ∘ Φ) q :=
        ((contMDiffOn_chart (H := ℂ) (I := 𝓘(ℝ, ℂ)) (n := 1) (x := Φ q)).contMDiffAt
          (φ.open_source.mem_nhds (mem_chart_source ℂ (Φ q)))).comp q
            ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hqΦ)).of_le (by simp))
      exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt one_ne_zero
    have hcomp := hd.hasFDerivAt.comp q hin.hasFDerivAt
    have hsnd : (T ∘ φ.symm) ∘ (φ ∘ Φ) =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [(Φ.contMDiffOn_toFun.continuousOn.continuousAt
        (Φ.open_source.mem_nhds hqΦ)).preimage_mem_nhds
          (φ.open_source.mem_nhds (mem_chart_source ℂ (Φ q))),
        (Φ.open_source.inter hW).mem_nhds ⟨hqΦ, hqW⟩] with r hr hrW
      simp only [comp_apply, φ.left_inv hr]
      exact (congrArg T (hΦ hrW.1).symm).trans (hTG k r (hWs hrW.2))
    have h1 := (hsnd.hasFDerivAt_iff.1 hcomp).unique hasFDerivAt_snd
    rw [chartGradient, dualVector_eq_zero] at h0
    have h2 := DFunLike.congr_fun h1 ((0 : ℝ), (1 : ℝ))
    rw [ContinuousLinearMap.comp_apply, h0] at h2
    simp at h2
  set U : Set S := ⋃ k, G k '' {q | |q.2| < 1 / 4} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact mem_of_superset (hlocal k q (show |q.2| < 1 by linarith [show |q.2| < 1 / 4 from hq]) _
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) hq
      fun r hr => show |r.2| < 1 by linarith [show |r.2| < 1 / 4 from hr]).1
      fun y hy => mem_iUnion.2 ⟨k, hy⟩
  have hcurve : ∀ k q, |q.2| < 1 → (G k q ∈ ⋃ j, range (c j) ↔ q.2 = 0) := by
    intro k q hq
    constructor
    · intro hm
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rw [← hrange] at hj
      obtain ⟨u, hu⟩ := hj
      replace hu : G j (u, 0) = G k q := (hG0 j u).trans hu
      have hk := hGsame j k (u, 0) q (by simp) hq hu
      subst hk
      exact ((hGinj j (u, 0) q (by simp) hq hu).1).symm
    · intro h0
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [← hrange, show q = (q.1, (0 : ℝ)) from Prod.ext rfl h0, hG0]
      exact mem_range_self _
  obtain ⟨b, hb, hb0, hbz, hbsq, hb1⟩ := exists_cutSquare
  set H : S → ℝ := fun x => if ∃ k, x ∈ G k '' strip then b (T x) else 1 with hH
  have hK : IsClosed (⋃ k, G k '' {q | |q.2| ≤ 1 / 2}) := by
    refine isClosed_iUnion_of_finite fun k => ?_
    have : G k '' {q | |q.2| ≤ 1 / 2} =
        G k '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      refine Subset.antisymm ?_ (image_mono fun q hq => abs_le.2 ⟨hq.2.1, hq.2.2⟩)
      rintro _ ⟨q, hq, rfl⟩
      have hpq : Periodic (fun u => G k (u, q.2)) (2 * Real.pi) := fun u => hGper k u q.2
      obtain ⟨r, hr, hrq⟩ := hpq.exists_mem_Ico₀ Real.two_pi_pos q.1
      exact ⟨(r, q.2), ⟨Ico_subset_Icc_self hr, abs_le.1 hq⟩, hrq.symm⟩
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image (hG k).continuous).isClosed
  have hHsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H := by
    intro x
    by_cases hx : ∃ k, x ∈ G k '' strip
    · obtain ⟨k, q, hq, rfl⟩ := hx
      obtain ⟨hnb, hsm, -⟩ := hlocal k q hq strip hstripo hq Subset.rfl
      refine ((hb.contMDiff.contMDiffAt).comp _ hsm).congr_of_eventuallyEq ?_
      filter_upwards [hnb] with y hy
      simp only [hH, comp_apply]
      exact if_pos ⟨k, hy⟩
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have hxK : x ∉ ⋃ k, G k '' {q | |q.2| ≤ 1 / 2} := fun h => hx (by
        obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
        exact ⟨k, q, show |q.2| < 1 by linarith [show |q.2| ≤ 1 / 2 from hq], rfl⟩)
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      simp only [hH]
      split_ifs with h
      · obtain ⟨k, q, hq, rfl⟩ := h
        rw [hTG k q hq]
        refine hb1 _ (le_of_not_gt fun hlt => hy (mem_iUnion.2 ⟨k, q, ?_, rfl⟩))
        exact hlt.le
      · rfl
  refine ⟨U, T, H, hUo, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun k s => ?_, hHsm, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [← hrange] at hk
    obtain ⟨u, rfl⟩ := hk
    exact mem_iUnion.2 ⟨k, (u, 0), by simp, hG0 k u⟩
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hq1 : q ∈ strip := show |q.2| < 1 by linarith [show |q.2| < 1 / 4 from hq]
    exact (hlocal k q hq1 strip hstripo hq1 Subset.rfl).2.1.contMDiffWithinAt
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hq1 : |q.2| < 1 := by linarith [show |q.2| < 1 / 4 from hq]
    rw [hTG k q hq1, hcurve k q hq1]
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hq1 : q ∈ strip := show |q.2| < 1 by linarith [show |q.2| < 1 / 4 from hq]
    exact (hlocal k q hq1 strip hstripo hq1 Subset.rfl).2.2
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have hval : ∀ u : Circle, T (c k u) = 0 := fun u => by
      obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      show T (γ k v) = 0
      rw [show γ k v = G k (v, 0) from (hG0 k v).symm, hTG k _ (by simp)]
    have hsm := (hlocal k (θ, 0) (by simp [hstrip]) strip hstripo (by simp [hstrip]) Subset.rfl).2.1
    rw [hG0] at hsm
    exact re_conj_gradient_mul_velocity (hc.contMDiff k) (hsm.of_le (by simp))
      (Eventually.of_forall hval)
  · simp only [hH]
    split_ifs
    exacts [hb0 _, zero_le_one]
  · simp only [hH]
    split_ifs with h
    · obtain ⟨k, q, hq, rfl⟩ := h
      rw [hTG k q hq, hbz, hcurve k q hq]
    · refine ⟨fun h1 => absurd h1 one_ne_zero, fun hm => absurd ?_ h⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      rw [← hrange] at hk
      obtain ⟨u, rfl⟩ := hk
      exact ⟨k, (u, 0), by simp [hstrip], hG0 k u⟩
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hq1 : |q.2| < 1 := by linarith [show |q.2| < 1 / 4 from hq]
    simp only [hH, show ∃ j, G k q ∈ G j '' strip from ⟨k, q, hq1, rfl⟩, if_true]
    rw [hTG k q hq1]
    exact hbsq _ (le_of_lt hq)

end RegionIndex

end FloerAnalysis

end
