/-
Coordinates on a surface in which one smooth circle, or two crossing ones, are straight lines.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SymmetricProduct.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
# Straightening smooth circles on a surface

By the inverse function theorem a smooth self-map of a finite-dimensional space with injective
derivative at a point is a local diffeomorphism there.  Applied to `a + i b ↦ γ a + δ b - γ 0` it
gives, for two smooth curves through a point of the plane with independent velocities, coordinates
in which they are the two axes.  For injective closed curves on a surface the axes are then the
whole trace of the two curves near the point.

## Main results

* `FloerAnalysis.TorusChart.exists_localDiffeo`: the inverse function theorem as a local diffeomorphism.
* `FloerAnalysis.TorusChart.exists_crossingStraightening`: coordinates straightening two crossing circles.
* `FloerAnalysis.TorusChart.exists_circleStraightening`: coordinates straightening one circle.
-/

open Filter Topology Set
open scoped Manifold ContDiff

namespace FloerAnalysis.TorusChart

section LocalDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth map of a finite-dimensional space into itself whose derivative at a point is injective
restricts to a diffeomorphism of an open neighbourhood of the point onto an open set. -/
theorem exists_localDiffeo {F : E → E} {U : Set E} {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (h : Function.Injective (fderiv ℝ F a)) :
    ∃ H : OpenPartialHomeomorph E E, a ∈ H.source ∧ H.source ⊆ U ∧ ⇑H = F ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt (hU.mem_nhds ha)
  have hder : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F a).toLinearMap h).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = fderiv ℝ F a := by
    ext v
    rfl
  have hda : HasFDerivAt F (e : E →L[ℝ] E) a := he ▸ hder a ha
  set H₀ := hFa.toOpenPartialHomeomorph F hda (by simp) with hH₀
  set U' := U ∩ fderiv ℝ F ⁻¹' {x | IsUnit x} with hU'
  have hU'o : IsOpen U' :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU Units.isOpen
  have ha' : a ∈ U' := ⟨ha, by
    rw [mem_preimage, ← he]
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E).symm e, rfl⟩⟩
  have hcoe : ⇑(H₀.restrOpen U' hU'o) = F := by
    show ⇑H₀ = F
    exact hFa.toOpenPartialHomeomorph_coe hda (by simp)
  have hsub : (H₀.restrOpen U' hU'o).source ⊆ U' := fun x hx => hx.2
  refine ⟨H₀.restrOpen U' hU'o, ⟨hFa.mem_toOpenPartialHomeomorph_source hda (by simp), ha'⟩,
    fun x hx => (hsub hx).1, hcoe, ?_, ?_⟩
  · rw [hcoe]
    exact hF.mono fun x hx => (hsub hx).1
  · intro b hb
    have hx : (H₀.restrOpen U' hU'o).symm b ∈ U' :=
      hsub ((H₀.restrOpen U' hU'o).map_target hb)
    obtain ⟨u, hu⟩ := (hx.2 : IsUnit (fderiv ℝ F ((H₀.restrOpen U' hU'o).symm b)))
    refine ((H₀.restrOpen U' hU'o).contDiffAt_symm
      (f₀' := ContinuousLinearEquiv.unitsEquiv ℝ E u) hb ?_ ?_).contDiffWithinAt
    · rw [hcoe]
      rw [show ((ContinuousLinearEquiv.unitsEquiv ℝ E u : E ≃L[ℝ] E) : E →L[ℝ] E) = ↑u from rfl, hu]
      exact hder _ hx.1
    · rw [hcoe]
      exact hF.contDiffAt (hU.mem_nhds hx.1)

end LocalDiffeo

section Plane

/-- Two smooth curves in the plane through a common point at time zero, with independent velocities
there, are the images of the two axes under a diffeomorphism defined near the origin. -/
theorem exists_curvesStraightening {γ δ : ℝ → ℂ} {W : Set ℝ} (hW : IsOpen W) (h0 : (0 : ℝ) ∈ W)
    (hγ : ContDiffOn ℝ ∞ γ W) (hδ : ContDiffOn ℝ ∞ δ W) (hγδ : δ 0 = γ 0)
    (hind : ((starRingEnd ℂ) (deriv γ 0) * deriv δ 0).im ≠ 0) :
    ∃ H : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ H.source ∧ H 0 = γ 0 ∧
      (∀ᶠ a : ℝ in 𝓝 0, H a = γ a ∧ H (a * Complex.I) = δ a) ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target := by
  set G : ℂ → ℂ := fun z => γ z.re + δ z.im - γ 0 with hG
  set U : Set ℂ := Complex.re ⁻¹' W ∩ Complex.im ⁻¹' W with hU
  have hUo : IsOpen U := (hW.preimage Complex.continuous_re).inter (hW.preimage Complex.continuous_im)
  have hU0 : (0 : ℂ) ∈ U := ⟨by simpa using h0, by simpa using h0⟩
  have hre : ContDiffOn ℝ ∞ (fun z : ℂ => γ z.re) U :=
    hγ.comp (Complex.reCLM.contDiff.contDiffOn) fun z hz => hz.1
  have him : ContDiffOn ℝ ∞ (fun z : ℂ => δ z.im) U :=
    hδ.comp (Complex.imCLM.contDiff.contDiffOn) fun z hz => hz.2
  have hGs : ContDiffOn ℝ ∞ G U := (hre.add him).sub contDiffOn_const
  have hγd : HasDerivAt γ (deriv γ 0) (Complex.reCLM (0 : ℂ)) := by
    rw [map_zero]
    exact ((hγ.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hδd : HasDerivAt δ (deriv δ 0) (Complex.imCLM (0 : ℂ)) := by
    rw [map_zero]
    exact ((hδ.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hGd : HasFDerivAt G
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ 0)).comp Complex.reCLM +
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv δ 0)).comp Complex.imCLM) 0 :=
    ((hγd.hasFDerivAt.comp (0 : ℂ) Complex.reCLM.hasFDerivAt).add
      (hδd.hasFDerivAt.comp (0 : ℂ) Complex.imCLM.hasFDerivAt)).sub_const (γ 0)
  have hinj : Function.Injective (fderiv ℝ G 0) := by
    rw [hGd.fderiv, injective_iff_map_eq_zero]
    intro z hz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.real_smul] at hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp at hr hi
    have hdet : (deriv γ 0).re * (deriv δ 0).im - (deriv γ 0).im * (deriv δ 0).re ≠ 0 := by
      intro h
      apply hind
      simp [Complex.mul_im]
      linarith
    refine Complex.ext ?_ ?_
    · show z.re = 0
      refine (mul_eq_zero.1 ?_).resolve_right hdet
      linear_combination (deriv δ 0).im * hr - (deriv δ 0).re * hi
    · show z.im = 0
      refine (mul_eq_zero.1 ?_).resolve_right hdet
      linear_combination (deriv γ 0).re * hi - (deriv γ 0).im * hr
  obtain ⟨H, hH0, -, hHG, hHs, hHs'⟩ := exists_localDiffeo hUo hU0 hGs hinj
  refine ⟨H, hH0, by simp [hHG, hG, hγδ], Eventually.of_forall fun a => ⟨?_, ?_⟩, hHs, hHs'⟩
  · simp [hHG, hG, hγδ]
  · simp [hHG, hG]

end Plane

section Circles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A smooth closed curve on a surface, read in the chart at one of its points and parametrised
from there, is smooth on a neighbourhood of zero. -/
theorem exists_contDiffOn_chartAt_comp {c : Circle → S} {s : Circle}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) :
    ∃ W : Set ℝ, IsOpen W ∧ (0 : ℝ) ∈ W ∧
      ContDiffOn ℝ ∞ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) W := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex S
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  have hshift : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      fun θ : ℝ => c (Circle.exp θ₀ * Circle.exp θ) := by
    simp_rw [← Circle.exp_add]
    exact hc.comp (contDiff_const.add contDiff_id).contMDiff
  refine ⟨(fun θ : ℝ => c (Circle.exp θ₀ * Circle.exp θ)) ⁻¹'
      (chartAt ℂ (c (Circle.exp θ₀))).source,
    (chartAt ℂ _).open_source.preimage hshift.continuous, by simp, ?_⟩
  rw [← contMDiffOn_iff_contDiffOn]
  exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := c (Circle.exp θ₀))).comp hshift.contMDiffOn
    fun θ hθ => hθ

omit [RiemannSurface S] in
/-- Coordinates near a point of an injective closed curve that carry a segment of an axis onto a
piece of the curve carry no other point near the origin to the curve. -/
theorem eventually_mem_range_iff [T2Space S] {c : Circle → S} (hc : Continuous c)
    (hinj : Function.Injective c) (s : Circle) {H : OpenPartialHomeomorph ℂ ℂ}
    (h0 : (0 : ℂ) ∈ H.source) (hH0 : H 0 = chartAt ℂ (c s) (c s)) {u : ℂ} (hu : ‖u‖ = 1)
    (hline : ∀ᶠ a : ℝ in 𝓝 0, H (a * u) = chartAt ℂ (c s) (c (s * Circle.exp a))) :
    ∀ᶠ z : ℂ in 𝓝 0,
      (chartAt ℂ (c s)).symm (H z) ∈ range c ↔ ∃ a : ℝ, z = a * u := by
  set φ := chartAt ℂ (c s) with hφ
  have hcs : c s ∈ φ.source := mem_chart_source ℂ (c s)
  have hlu : Continuous fun a : ℝ => (a : ℂ) * u := by fun_prop
  have hgood : ∀ᶠ a : ℝ in 𝓝 0, H (a * u) = φ (c (s * Circle.exp a)) ∧
      (a : ℂ) * u ∈ H.source ∧ c (s * Circle.exp a) ∈ φ.source := by
    refine hline.and ((hlu.continuousAt.eventually_mem ?_).and
      ((Continuous.continuousAt (by fun_prop : Continuous fun a : ℝ =>
        c (s * Circle.exp a))).eventually_mem ?_))
    · simpa using H.open_source.mem_nhds h0
    · simpa using φ.open_source.mem_nhds hcs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  -- nearby parameters are `s * exp a` with `a` small
  have hparam : ∀ᶠ t : Circle in 𝓝 s, ∃ a : ℝ, |a| < ε ∧ t = s * Circle.exp a := by
    have hopen : IsOpen (Circle.exp '' Metric.ball (0 : ℝ) ε) :=
      isLocalHomeomorph_circleExp.isOpenMap _ Metric.isOpen_ball
    have hmem : s⁻¹ * s ∈ Circle.exp '' Metric.ball (0 : ℝ) ε :=
      ⟨0, Metric.mem_ball_self hε, by simp⟩
    filter_upwards [(continuous_const_mul s⁻¹).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hmem)] with t ⟨a, ha, ht⟩
    exact ⟨a, by simpa using ha, by rw [ht]; group⟩
  rw [((hc.isClosedEmbedding hinj).isEmbedding.isInducing.nhds_eq_comap s),
    eventually_comap] at hparam
  have hzsrc : ∀ᶠ z : ℂ in 𝓝 0, z ∈ H.source ∧ H z ∈ φ.target :=
    (H.open_source.eventually_mem h0).and
      ((H.continuousAt h0).preimage_mem_nhds
        (φ.open_target.mem_nhds (hH0 ▸ φ.map_source hcs)))
  have hback : Tendsto (fun z => φ.symm (H z)) (𝓝 0) (𝓝 (c s)) := by
    have h1 : ContinuousAt φ.symm (H 0) :=
      φ.symm.continuousAt (hH0 ▸ φ.map_source hcs)
    have h2 := h1.tendsto.comp (H.continuousAt h0).tendsto
    rwa [hH0, φ.left_inv hcs] at h2
  filter_upwards [hzsrc, hback.eventually hparam, Metric.ball_mem_nhds (0 : ℂ) hε]
    with z hz hp hzε
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨a, ha, rfl⟩ := hp t ht
    obtain ⟨h1, h2, h3⟩ := hball (show dist a 0 < ε by simpa using ha)
    refine ⟨a, H.injOn hz.1 h2 ?_⟩
    rw [h1, ← φ.right_inv hz.2, ← ht]
  · rintro ⟨a, rfl⟩
    obtain ⟨h1, -, h3⟩ := hball (show dist a 0 < ε by simpa [hu] using hzε)
    exact ⟨s * Circle.exp a, by rw [h1, φ.left_inv h3]⟩

/-- Near a transverse crossing of two smooth injective closed curves of a surface there are
coordinates, written over the chart at the crossing, in which the first curve is the real axis and
the second the imaginary one. -/
theorem exists_crossingStraightening {c c' : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c' (Circle.exp θ))
    (hcc : Continuous c) (hcc' : Continuous c') (hinj : Function.Injective c)
    (hinj' : Function.Injective c') {s t : Circle} (hst : c' t = c s)
    (hind : ((starRingEnd ℂ) (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0) *
      deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0).im ≠ 0) :
    ∃ H : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ H.source ∧ H 0 = chartAt ℂ (c s) (c s) ∧
      H.target ⊆ (chartAt ℂ (c s)).target ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      (∀ z ∈ H.source, (chartAt ℂ (c s)).symm (H z) ∈ range c ↔ z.im = 0) ∧
      ∀ z ∈ H.source, (chartAt ℂ (c s)).symm (H z) ∈ range c' ↔ z.re = 0 := by
  obtain ⟨W, hWo, hW0, hγ⟩ := exists_contDiffOn_chartAt_comp (s := s) hc
  obtain ⟨W', hWo', hW0', hδ⟩ := exists_contDiffOn_chartAt_comp (s := t) hc'
  rw [hst] at hδ hind
  obtain ⟨H, hH0, hH, hline, hHs, hHs'⟩ :=
    exists_curvesStraightening (hWo.inter hWo') ⟨hW0, hW0'⟩ (hγ.mono inter_subset_left)
      (hδ.mono inter_subset_right) (by simp [hst]) hind
  have hH' : H 0 = chartAt ℂ (c s) (c s) := by simpa using hH
  have h1 := eventually_mem_range_iff hcc hinj s hH0 hH' (u := 1) (by simp)
    (hline.mono fun a ha => by simpa using ha.1)
  have h2 := eventually_mem_range_iff hcc' hinj' t hH0 (by rw [hst]; exact hH') (u := Complex.I)
    (by simp) (hline.mono fun a ha => by rw [hst]; exact ha.2)
  rw [hst] at h2
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 ((h1.and h2).and
    ((H.continuousAt hH0).preimage_mem_nhds ((chartAt ℂ (c s)).open_target.mem_nhds
      (hH' ▸ (chartAt ℂ (c s)).map_source (mem_chart_source ℂ (c s))))))
  refine ⟨H.restrOpen O hOo, ⟨hH0, hO0⟩, hH', ?_, hHs.mono fun z hz => hz.1,
    hHs'.mono fun z hz => hz.1, fun z hz => ?_, fun z hz => ?_⟩
  · intro b hb
    have := (hO _ ((H.restrOpen O hOo).map_target hb).2).2
    rwa [show H ((H.restrOpen O hOo).symm b) = b from
      (H.restrOpen O hOo).right_inv hb] at this
  · refine ((hO z hz.2).1.1).trans ⟨fun ⟨a, ha⟩ => by simp [ha], fun h => ⟨z.re, ?_⟩⟩
    apply Complex.ext <;> simp [h]
  · refine ((hO z hz.2).1.2).trans ⟨fun ⟨a, ha⟩ => by simp [ha], fun h => ⟨z.im, ?_⟩⟩
    apply Complex.ext <;> simp [h]

/-- Near a point of a smooth injective closed curve with non-zero velocity on a surface there are
coordinates, written over the chart at the point, in which the curve is the real axis. -/
theorem exists_circleStraightening {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hcc : Continuous c) (hinj : Function.Injective c) {s : Circle}
    (hv : deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 ≠ 0) :
    ∃ H : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ H.source ∧ H 0 = chartAt ℂ (c s) (c s) ∧
      H.target ⊆ (chartAt ℂ (c s)).target ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      ∀ z ∈ H.source, (chartAt ℂ (c s)).symm (H z) ∈ range c ↔ z.im = 0 := by
  set γ := fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ)) with hγd
  obtain ⟨W, hWo, hW0, hγ⟩ := exists_contDiffOn_chartAt_comp (s := s) hc
  set δ : ℝ → ℂ := fun b => γ 0 + b • (Complex.I * deriv γ 0) with hδd
  have hδ' : deriv δ 0 = Complex.I * deriv γ 0 := by
    refine HasDerivAt.deriv ?_
    simpa [hδd] using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I * deriv γ 0)).const_add (γ 0)
  obtain ⟨H, hH0, hH, hline, hHs, hHs'⟩ :=
    exists_curvesStraightening (δ := δ) hWo hW0 hγ
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (by simp [hδd, hγd])
      (by
        rw [hδ', ← mul_assoc, mul_comm _ Complex.I, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
        simpa using hv)
  have hH' : H 0 = chartAt ℂ (c s) (c s) := by simpa [hγd] using hH
  have h1 := eventually_mem_range_iff hcc hinj s hH0 hH' (u := 1) (by simp)
    (hline.mono fun a ha => by simpa using ha.1)
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 (h1.and
    ((H.continuousAt hH0).preimage_mem_nhds ((chartAt ℂ (c s)).open_target.mem_nhds
      (hH' ▸ (chartAt ℂ (c s)).map_source (mem_chart_source ℂ (c s))))))
  refine ⟨H.restrOpen O hOo, ⟨hH0, hO0⟩, hH', ?_, hHs.mono fun z hz => hz.1,
    hHs'.mono fun z hz => hz.1, fun z hz => ?_⟩
  · intro b hb
    have := (hO _ ((H.restrOpen O hOo).map_target hb).2).2
    rwa [show H ((H.restrOpen O hOo).symm b) = b from
      (H.restrOpen O hOo).right_inv hb] at this
  · refine ((hO z hz.2).1).trans ⟨fun ⟨a, ha⟩ => by simp [ha], fun h => ⟨z.re, ?_⟩⟩
    apply Complex.ext <;> simp [h]

end Circles

end FloerAnalysis.TorusChart
