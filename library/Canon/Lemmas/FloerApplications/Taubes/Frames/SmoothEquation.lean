/-
The linearised equation of a holomorphic curve along smooth sections is smooth.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Leibniz
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Canon.Lemmas.FloerApplications.Taubes.Frames.TangentFields

/-!
# Smoothness of the linearised equation

The linearised Cauchy–Riemann equation is defined at each point in the chart of the manifold there.
In one chart it depends smoothly on the point.

## Main results

* `FarFloer.Taubes.IsSmoothAlong.linearisedEquation`: the linearised equation along a smooth
  section.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter GaugeAnalysis Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}
  {η : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {U : Set v.Domain}

theorem IsSmoothAlong.contMDiffAt_sectionInChart (hU : U ∈ 𝓝 z) (hη : IsSmoothAlong v η U) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞ (sectionInChart v η z) z :=
  (hη.1.contMDiffAt hU).prodMk_space
    (Bundle.contMDiffAt_totalSpace.1 (hη.2.contMDiffAt hU)).2

theorem isSmoothAlong_of_sectionInChart [T1Space v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (h : ∀ z ∈ v.interior,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞ (sectionInChart v η z) z) :
    IsSmoothAlong v η v.interior := by
  have hvo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := Space)).contMDiff.contMDiffAt.comp z
      (h z hz)).contMDiffWithinAt
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) ∞ (fun y => (sectionInChart v η z y).2) z :=
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Space)).contMDiff.contMDiffAt.comp z (h z hz)
    exact (Bundle.contMDiffAt_totalSpace.2 ⟨(hv.contMDiffAt (hvo.mem_nhds hz)).snd,
      h1⟩).contMDiffWithinAt

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem exists_hasMFDerivAt_field [IsManifold 𝓘(ℂ) ω v.Domain] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ξ : v.Domain → F} (hξ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ ξ z)
    (hX : ContDiffAt ℝ ∞ (fieldInChart v X z) (chartAt ℂ z z)) :
    ∃ L : v.Domain → ℂ →L[ℝ] F, (∀ᶠ y in 𝓝 z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ξ y (L y)) ∧
      ∀ k : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ (fun y => L y (k * X y)) z := by
  let c := chartAt ℂ z
  have hcz : z ∈ c.source := mem_chart_source ℂ z
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) hcz
  have hf : ContDiffAt ℝ ∞ (ξ ∘ c.symm) (c z) := by
    refine (ContMDiffAt.comp (c z) (g := ξ) ?_ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hcz)))).contDiffAt
    rwa [c.left_inv hcz]
  have hd (y : v.Domain) (hy : y ∈ c.source) := exists_hasMFDerivAt_chart hy
  choose! d hd0 hd using hd
  refine ⟨fun y => (fderiv ℝ (ξ ∘ c.symm) (c y)).comp (d y • ContinuousLinearMap.id ℝ ℂ), ?_,
    fun k => ?_⟩
  · filter_upwards [c.open_source.mem_nhds hcz, hc.continuousAt.eventually
      ((hf.of_le (m := 1) (by simp)).eventually (by simp))] with y h1 h2
    exact ((h2.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp y
      (hd y h1)).congr_of_eventuallyEq ((c.eventually_left_inverse h1).mono fun y' h => by
        simp only [Function.comp_apply, h])
  · have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (ξ ∘ c.symm) w (k * fieldInChart v X z w)) (c z) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const.mul hX)
    refine (h1.contMDiffAt.comp z hc).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hcz] with y h2
    have h3 : fieldInChart v X z (c y) = d y * X y := by
      unfold fieldInChart
      rw [c.left_inv h2, (hd y h2).mfderiv]
      rfl
    change fderiv ℝ (ξ ∘ c.symm) (c y) (d y * (k * X y)) = _
    rw [Function.comp_apply, h3, mul_left_comm]

/-- The differential of the inverse of a chart. -/
theorem modelDeriv_extChartAt_symm {x₀ : M} {q : ℝ × Space}
    (hq : q.2 ∈ (extChartAt (𝓡 3) x₀).target) (x : ℝ × Space) :
    modelDeriv (fun q : ℝ × Space => (extChartAt (𝓡 3) x₀).symm q.2) q x =
      tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm q.2) ((extChartAt (𝓡 3) x₀).symm q.2)
        x.2 := by
  have hs : (extChartAt (𝓡 3) x₀).symm q.2 ∈ (extChartAt (𝓡 3) x₀).source :=
    (extChartAt (𝓡 3) x₀).map_target hq
  have ht : (extChartAt (𝓡 3) x₀).target ∈ 𝓝 q.2 := (isOpen_extChartAt_target x₀).mem_nhds hq
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × Space) (𝓡 3)
      (fun q : ℝ × Space => (extChartAt (𝓡 3) x₀).symm q.2) q _ :=
    (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt ht).comp q
      contDiff_snd.contMDiff.contMDiffAt).mdifferentiableAt (by simp) |>.hasMFDerivAt
  rw [extChartAt_source] at hs
  have h2 := hasMFDerivAt_extChartAt (I := 𝓡 3) hs
  rw [mfderiv_chartAt_eq_tangentCoordChange hs] at h2
  have h3 := (h2.comp q h1).congr_of_eventuallyEq
    ((continuous_snd.continuousAt.eventually ht).mono fun q' h =>
      ((extChartAt (𝓡 3) x₀).right_inv h).symm)
  have h4 : HasFDerivAt (fun q : ℝ × Space => q.2) ((tangentCoordChange (𝓡 3) _ x₀ _).comp
      (modelDeriv (fun q : ℝ × Space => (extChartAt (𝓡 3) x₀).symm q.2) q)) q :=
    hasMFDerivAt_iff_hasFDerivAt.1 h3
  refine Eq.trans ?_ (congrArg (fun L : ℝ × Space →L[ℝ] Space => tangentCoordChange (𝓡 3) x₀ _ _
    (L x)) (h4.unique hasFDerivAt_snd))
  exact (tangentCoordChange_apply_apply ((extChartAt (𝓡 3) x₀).map_target hq) _).symm

/-- **The linearised equation along a smooth section** in the direction of a smooth vector field on
the surface is smooth. -/
theorem IsSmoothAlong.linearisedEquation (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hh : ∀ y ∈ v.interior, v.IsHolomorphicAt α J y) (hη : IsSmoothAlong v η v.interior)
    (hX : ∀ z₀, ContDiffOn ℝ ∞ (fieldInChart v X z₀)
      ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior)) :
    IsSmoothAlong v (fun y => linearisedEquation α J v η y (X y)) v.interior := by
  have hvo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  refine isSmoothAlong_of_sectionInChart hv fun z hz => ?_
  set x₀ := (v.map z).2
  let K (q : ℝ × Space) : ℝ × Space →L[ℝ] ℝ × Space := structureInChart α J x₀ q.2
  let w (y : v.Domain) : ℝ × Space := ((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2)
  have hw : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞ w z := by
    have h1 := hv.contMDiffAt (hvo.mem_nhds hz)
    exact h1.fst.prodMk_space (contMDiffAt_extChartAt.comp z h1.snd)
  have hξ := hη.contMDiffAt_sectionInChart (hvo.mem_nhds hz)
  have hXz : ContDiffAt ℝ ∞ (fieldInChart v X z) (chartAt ℂ z z) := by
    refine (hX z).contDiffAt (((chartAt ℂ z).isOpen_inter_preimage_symm hvo).mem_nhds ⟨?_, ?_⟩)
    · exact mem_chart_target ℂ z
    · rwa [mem_preimage, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
  obtain ⟨Lw, hLw, hLw'⟩ := exists_hasMFDerivAt_field hw hXz
  obtain ⟨Lξ, hLξ, hLξ'⟩ := exists_hasMFDerivAt_field hξ hXz
  have hK : ContDiffAt ℝ ∞ K (w z) :=
    ((contDiffOn_structureInChart hα hJ x₀).contDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 3) _)).comp (w z) contDiffAt_snd
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞ (fun y => Lξ y (1 * X y) +
      K (w y) (Lξ y (I * X y)) + fderiv ℝ K (w y) (sectionInChart v η z y) (Lw y (I * X y))) z :=
    ((hLξ' 1).add ((hK.contMDiffAt.comp z hw).clm_apply (hLξ' I))).add
      ((((hK.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp z hw).clm_apply hξ).clm_apply
        (hLw' I))
  refine h1.congr_of_eventuallyEq ?_
  have hN : ∀ᶠ y in 𝓝 z, y ∈ v.interior ∧ (v.map y).2 ∈ (extChartAt (𝓡 3) x₀).source :=
    (hvo.eventually_mem hz).and ((hv.contMDiffAt (hvo.mem_nhds hz)).snd.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := 𝓡 3) x₀))
  have hb {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (u : Space) :
      tangentCoordChange (𝓡 3) x x₀ x (tangentCoordChange (𝓡 3) x₀ x x u) = u :=
    (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  have hD {q : ℝ × Space} (hq : q.2 ∈ (extChartAt (𝓡 3) x₀).target) (u : ℝ × Space) :
      (fderiv ℝ Prod.fst q u,
          modelDeriv (fun q : ℝ × Space => (extChartAt (𝓡 3) x₀).symm q.2) q u) =
        Prod.map id (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm q.2)
          ((extChartAt (𝓡 3) x₀).symm q.2)) u := by
    rw [modelDeriv_extChartAt_symm hq, fderiv_fst]
    rfl
  filter_upwards [hN.eventually_nhds, hLw, hLξ] with y h2 h3 h4
  have hs := h2.self_of_nhds.2
  have ht : (w y).2 ∈ (extChartAt (𝓡 3) x₀).target := (extChartAt (𝓡 3) x₀).map_source hs
  have ht' := (isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds ht
  have key := linearisedEquation_eq hα hJ (a := Prod.fst) (K := K) (w := w) (η := η)
    (Ψ := fun q : ℝ × Space => (extChartAt (𝓡 3) x₀).symm q.2) (ξ := sectionInChart v η z)
    contDiffAt_fst (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt ht').comp (w y)
      contDiff_snd.contMDiff.contMDiffAt) ?_ ?_ ?_ ?_ h3 h4 ?_ (X y)
  · refine (congrArg (Prod.map id (tangentCoordChange (𝓡 3) (v.map y).2 x₀ (v.map y).2))
      (key.trans (hD ht _))).trans ?_
    rw [(extChartAt (𝓡 3) x₀).left_inv hs, one_mul]
    exact Prod.ext rfl (hb hs _)
  · exact (((contDiffOn_structureInChart hα hJ x₀).contDiffAt ht').comp (w y)
      contDiffAt_snd).differentiableAt (by simp)
  · filter_upwards [continuous_snd.continuousAt.eventually (eventually_mem_set.2 ht')] with q hq x
    refine (congrArg (Taubes.complexStructure α J _) (hD hq x)).trans (Eq.trans ?_ (hD hq _).symm)
    exact Prod.ext rfl
      (tangentCoordChange_apply_apply ((extChartAt (𝓡 3) x₀).map_target hq) _).symm
  · filter_upwards [h2] with y' hy'
    exact Prod.ext rfl ((extChartAt (𝓡 3) x₀).left_inv hy'.2).symm
  · filter_upwards [h2] with y' hy'
    refine Eq.trans ?_ (hD ((extChartAt (𝓡 3) x₀).map_source hy'.2) _).symm
    rw [(extChartAt (𝓡 3) x₀).left_inv hy'.2]
    exact Prod.ext rfl (tangentCoordChange_apply_apply hy'.2 _).symm
  · intro h
    have h5 (h : ℂ) : Lw y h = Prod.map id (tangentCoordChange (𝓡 3) (v.map y).2 x₀ (v.map y).2)
        (curveDeriv v y h) := by
      have hs' := hs
      rw [extChartAt_source] at hs'
      have h6 := hasMFDerivAt_extChartAt (I := 𝓡 3) hs'
      rw [mfderiv_chartAt_eq_tangentCoordChange hs'] at h6
      have h7 := h6.comp y ((hv.contMDiffAt (hvo.mem_nhds h2.self_of_nhds.1)).snd.mdifferentiableAt
        (by simp)).hasMFDerivAt
      have h8 := (hasFDerivAt_fst (𝕜 := ℝ) (p := w y)).hasMFDerivAt.comp y h3
      have h9 := (hasFDerivAt_snd (𝕜 := ℝ) (p := w y)).hasMFDerivAt.comp y h3
      exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L h) h8.mfderiv).symm
        (congrArg (fun L : ℂ →L[ℝ] Space => L h) (h9.mfderiv.symm.trans h7.mfderiv))
    rw [h5, h5]
    refine (congrArg (_ + ·) (structureInChart_extChartAt hs _)).trans ?_
    rw [complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ)
      (hh y h2.self_of_nhds.1), ← mul_assoc, I_mul_I, neg_one_mul, map_neg]
    exact Prod.ext (add_neg_cancel _) (by simp)

end FarFloer.Taubes
