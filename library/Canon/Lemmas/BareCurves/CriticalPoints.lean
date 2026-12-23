/-
The critical points of holomorphic bare maps are isolated.
-/
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Canon.Lemmas.RiemannSurface.ComponentInterior

/-!
# Critical points of holomorphic maps

The almost complex structure may depend on the point of the surface.  In charts the equation is one
for maps of the plane, so its solutions have isolated critical points, unless they are constant.

## Main results

* `BareCurves.injective_curveDeriv_of_isHolomorphic`: a holomorphic map is immersed where its
  derivative is not zero.
* `BareCurves.eventually_injective_curveDeriv_of_isHolomorphic`: inside, the critical points of a
  holomorphic bare map are isolated.
-/

open Filter FloerAnalysis Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Endomorphisms along a smooth map are smooth in charts. -/
private theorem contDiffOn_chartCoeff_comp {e : OpenPartialHomeomorph X E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {K : ℝ × ℝ → EndoField E X} {F : ℝ × ℝ → E}
    {s : Set (ℝ × ℝ)} (hF : ContDiffOn ℝ ∞ F s) (hFe : MapsTo F s e.target)
    (hK : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun z => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
        (e.symm (F z)) (K z (e.symm (F z)))) s) :
    ContDiffOn ℝ ∞ (fun z => chartCoeff e K (z, F z)) s := by
  refine contDiffOn_clm_apply.2 fun u => ?_
  have h0 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨e.symm y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u⟩ : TangentBundle 𝓘(ℝ, E) X))
      e.target := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) e.open_target.uniqueMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y => (⟨y, u⟩ : TangentBundle 𝓘(ℝ, E) E)) e.target :=
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
    refine (h1.comp h2 fun y hy => hy).congr fun y hy => ?_
    rw [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen e.open_target hy]
  have h3 := hK.clm_bundle_apply (h0.comp hF.contMDiffOn hFe)
  have h4 := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) e.open_source.uniqueMDiffOn
  have h5 := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := ∞)).comp_contMDiffOn
    (h4.comp h3 fun q hq => e.map_target (hFe hq))
  refine h5.contDiffOn.congr fun q hq => ?_
  exact congrArg (fun L : E →L[ℝ] E =>
    L (K q (e.symm (F q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (F q) u)))
    (mfderivWithin_of_isOpen e.open_source (e.map_target (hFe hq))).symm

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {v : S → X} {J' : S → EndoField E X}
  (hJ : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
  (hJ' : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    fun p : S => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
      (v p) (J' p (v p)))
  (hv : ∀ p, IsHolomorphicAt v J' p)

include hJ hJ' hv

/-- The critical points near a point. -/
private theorem eventually_curveDeriv_eq_zero_or {p : S} (hp : p ∈ (𝓡∂ 2).interior S) :
    (∀ᶠ q in 𝓝 p, curveDeriv (E := E) v q = 0) ∨ ∀ᶠ q in 𝓝[≠] p, curveDeriv (E := E) v q ≠ 0 := by
  have hc := chart_mem_atlas (EuclideanHalfSpace 2) p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (v p)
  have hps := mem_chart_source (EuclideanHalfSpace 2) p
  have hvc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v := fun p => (hv p).1
  have hpe := mem_chart_source E (v p)
  set c := chartAt (EuclideanHalfSpace 2) p
  set e := chartAt E (v p)
  let ι : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  -- the coordinate of a point
  let ζ (q : S) : ℂ := -Complex.I * EuclideanHalfSpace.toComplex (c q)
  have hζ {q : S} (hq : q ∈ c.source) : ι (ζ q) ∈ edgeDomain c ∧ edgePoint c (ι (ζ q)) = q := by
    obtain ⟨z, hz, rfl⟩ := exists_edgePoint_eq hq
    have h1 : ι (ζ (edgePoint c z)) = z := by
      simp only [ζ, toComplex_edgePoint hz]
      ext <;> simp [ι]
    rw [h1]
    exact ⟨hz, rfl⟩
  -- the map and the structure in charts
  let g (y : ℂ) : S := edgePoint c (ι y)
  let f (y : ℂ) : E := e (v (g y))
  let K (y : ℂ) : E →L[ℝ] E := chartCoeff e (fun z => J' (edgePoint c z)) (ι y, f y)
  obtain ⟨h1, h2⟩ := hζ hps
  have h3 : 0 < (ι (ζ p)).1 := (edgePoint_mem_interior_iff hc h1).1 (h2.symm ▸ hp)
  obtain ⟨Ω, hΩ, hΩo, hpΩ⟩ := eventually_nhds_iff.1 (show ∀ᶠ y in 𝓝 (ζ p), ι y ∈ edgeDomain c ∧
      0 < (ι y).1 ∧ v (g y) ∈ e.source by
    have h4 : ∀ᶠ z in 𝓝 (ι (ζ p)), v (edgePoint c z) ∈ e.source :=
      (hvc.continuous.continuousAt.comp (continuousAt_edgePoint h1)).preimage_mem_nhds
        (e.open_source.mem_nhds (by rwa [comp_apply, h2]))
    have h5 : ∀ᶠ z in 𝓝 (ι (ζ p)), z ∈ edgeDomain c := edgeDomain_mem_nhds h1 h3
    exact (ι.continuous.tendsto _).eventually
      (h5.and ((continuous_fst.continuousAt.eventually_const_lt h3).and h4)))
  have hF (y) (hy : y ∈ Ω) := (isHolomorphicAt_edgePoint_iff hc he hvc.continuous hJ (hΩ y hy).1
    (hΩ y hy).2.1 (hΩ y hy).2.2).1 (hv _)
  have hfd (y) (hy : y ∈ Ω) (a : ℂ) : fderiv ℝ f y a =
      fderiv ℝ (fun z => e (v (edgePoint c z))) (ι y) (ι a) := by
    have h4 := ((hF y hy).1.differentiableAt (by simp)).hasFDerivAt.comp y ι.hasFDerivAt
    exact congrArg (fun L : ℂ →L[ℝ] E => L a) h4.fderiv
  have hf : ContDiffOn ℝ ∞ f Ω := fun y hy =>
    ((hF y hy).1.comp y ι.contDiff.contDiffAt).contDiffWithinAt
  have hzero (y) (hy : y ∈ Ω) : fderiv ℝ f y = 0 ↔ curveDeriv (E := E) v (g y) = 0 := by
    obtain ⟨a, b, hab, hD⟩ := exists_mfderiv_edgePoint hc (hΩ y hy).1 (hΩ y hy).2.1
    have h4 (w : ℝ × ℝ) : fderiv ℝ (fun z => e (v (edgePoint c z))) (ι y) w =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (v (g y)) (curveDeriv (E := E) v (g y)
          (edgeVector (a * w.1 - b * w.2, b * w.1 + a * w.2))) := by
      have h5 := ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt
        (hΩ y hy).2.2).hasMFDerivAt.comp (ι y) (((hvc (g y)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp (ι y) (((contMDiffOn_edgePoint
            (IsManifold.subset_maximalAtlas hc)).contMDiffAt (edgeDomain_mem_nhds (hΩ y hy).1
              (hΩ y hy).2.1)).mdifferentiableAt (by simp)).hasMFDerivAt)
      rw [← hD, ← mfderiv_eq_fderiv]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] E => L w) h5.mfderiv
    refine ⟨fun h => ContinuousLinearMap.ext fun x => ?_, fun h =>
      ContinuousLinearMap.ext fun a => ?_⟩
    · obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, edgeVector (a * w.1 - b * w.2, b * w.1 + a * w.2) = x := by
        refine ⟨((a * x 0 - b * x 1) / (a ^ 2 + b ^ 2), -(a * x 1 + b * x 0) / (a ^ 2 + b ^ 2)), ?_⟩
        rw [edgeVector_apply]
        ext i
        fin_cases i <;> simp <;> field_simp <;> ring
      have h5 := h4 w
      rw [hw, ← ι.apply_symm_apply w, ← hfd y hy, h] at h5
      exact (mdifferentiable_of_mem_maximalAtlas he).mfderiv_injective (hΩ y hy).2.2
        (h5.symm.trans (map_zero _).symm)
    · rw [hfd y hy, h4, h]
      exact map_zero _
  have key := HolomorphicCurve.eventually_fderiv_eq_zero_or_ne (K := K) hΩo ?_ ?_ hf
    (fun y hy => ?_) hpΩ
  · have h4 : ContinuousAt ζ p := continuousAt_const.mul
      (Canon.Models.CayleyDisc.continuous_toComplex.continuousAt.comp (c.continuousAt hps))
    have h5 : ∀ᶠ q in 𝓝 p, g (ζ q) = q ∧ ζ q ∈ Ω := by
      filter_upwards [c.open_source.mem_nhds hps, h4.preimage_mem_nhds (hΩo.mem_nhds hpΩ)]
        with q hq hq' using ⟨(hζ hq).2, hq'⟩
    refine key.imp (fun h => ?_) fun h => ?_
    · filter_upwards [h4.eventually h, h5] with q hq hq'
      rw [← hq'.1]
      exact (hzero _ hq'.2).1 hq
    · rw [eventually_nhdsWithin_iff] at h ⊢
      filter_upwards [h4.eventually h, h5] with q hq hq' hqp h0
      refine hq (fun h6 => hqp ?_) ((hzero _ hq'.2).2 (by rwa [hq'.1]))
      rw [mem_singleton_iff, ← hq'.1, h6]
      exact h2
  · refine (contDiffOn_chartCoeff_comp he (F := fun z => e (v (edgePoint c z)))
      (K := fun z => J' (edgePoint c z)) (s := ι.symm ⁻¹' Ω) (fun z hz => ?_) (fun z hz => ?_)
        ?_).comp ι.contDiff.contDiffOn fun y hy => by simpa using hy
    · have h4 := (hF _ hz).1
      rw [ι.apply_symm_apply] at h4
      exact h4.contDiffWithinAt
    · have h4 := (hΩ _ hz).2.2
      simp only [g, ι.apply_symm_apply] at h4
      exact e.map_source h4
    · refine (hJ'.comp_contMDiffOn ((contMDiffOn_edgePoint
        (IsManifold.subset_maximalAtlas hc)).mono fun z hz => ?_)).congr fun z hz => ?_
      · have h4 := (hΩ _ hz).1
        rwa [ι.apply_symm_apply] at h4
      · have h4 := (hΩ _ hz).2.2
        simp only [g, ι.apply_symm_apply] at h4
        rw [e.left_inv h4]
        rfl
  · intro y hy a
    exact chartCoeff_sq he (e.map_source (hΩ y hy).2.2)
      (fun w => congrArg (fun T => T w) (hJ _ _)) a
  · have h4 := (hF y hy).2
    rw [hfd y hy, hfd y hy]
    exact h4

end Surface

variable {L : Set X} {u : BareMap L} {J' : u.carrier → EndoField E X}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A holomorphic map is immersed where its derivative is not zero. -/
theorem injective_curveDeriv_of_isHolomorphic (hu : u.IsHolomorphic J') {p : u.carrier}
    (hJ : (J' p (u.toFun p)).comp (J' p (u.toFun p)) = -ContinuousLinearMap.id ℝ _)
    (hp : curveDeriv (E := E) u.toFun p ≠ 0) : Injective (curveDeriv (E := E) u.toFun p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => hp ?_
  ext w
  obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn hv0 w
  rw [map_add, map_smul, map_smul, hu.curveDeriv_turn hJ, hv, map_zero, smul_zero, smul_zero,
    add_zero, zero_apply]

/-- **The critical points of a holomorphic bare map are isolated** in the interior.  The almost
complex structure may depend on the point of the surface, and only its values along the map
matter. -/
theorem eventually_injective_curveDeriv_of_isHolomorphic
    (hJ : ∀ p (a : TangentSpace 𝓘(ℝ, E) (u.toFun p)), J' p _ (J' p _ a) = -a)
    (hJ' : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun p : u.carrier => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
        (u.toFun p) (J' p (u.toFun p)))
    (hu : u.IsHolomorphic J') {p : u.carrier} (hp : p ∈ (𝓡∂ 2).interior u.carrier) :
    ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q) := by
  classical
  have hJJ (q) : (J' q (u.toFun q)).comp (J' q (u.toFun q)) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u.toFun q)) := by
    ext a
    exact hJ q a
  -- a complex structure of all tangent spaces
  let J₁ (q : u.carrier) : EndoField E X := fun x =>
    if x = u.toFun q then J' q x else (show E →L[ℝ] E from J' p (u.toFun p))
  have hJ₁ (q) : J₁ q (u.toFun q) = J' q (u.toFun q) := if_pos rfl
  have hJ₂ (q x) : (J₁ q x).comp (J₁ q x) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    by_cases hx : x = u.toFun q
    · rw [hx, hJ₁]
      exact hJJ q
    · rw [show J₁ q x = (show E →L[ℝ] E from J' p (u.toFun p)) from if_neg hx]
      exact hJJ p
  have key {q} (hq : q ∈ (𝓡∂ 2).interior u.carrier) :=
    eventually_curveDeriv_eq_zero_or (v := u.toFun) hJ₂ (by simpa only [hJ₁] using hJ')
      (fun q => ⟨hu.1 q, by rw [hJ₁]; exact hu.2 q⟩) hq
  refine (key hp).elim (fun h => ?_) fun h => h.mono fun q hq =>
    injective_curveDeriv_of_isHolomorphic hu (hJJ q) hq
  -- otherwise the map is constant on a component
  have hconst {q : u.carrier} (h : ∀ᶠ r in 𝓝 q, curveDeriv (E := E) u.toFun r = 0) :
      ∀ᶠ r in 𝓝 q, u.toFun r = u.toFun q := by
    set φ := extChartAt 𝓘(ℝ, E) (u.toFun q)
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (h.and
      (u.continuous_toFun.continuousAt.eventually
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u.toFun q))))
    have hs (r) (hr : r ∈ O) :
        HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) (φ ∘ u.toFun) r (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
      ((hasMFDerivAt_extChartAt (I := 𝓘(ℝ, E)) (by
        rw [← extChartAt_source 𝓘(ℝ, E)]
        exact (hO r hr).2)).comp r (((hu.1 r).mdifferentiableAt
          (by simp)).hasMFDerivAt.congr_mfderiv (hO r hr).1)).congr_mfderiv
            (ContinuousLinearMap.comp_zero _)
    filter_upwards [eventually_eq_of_mfderiv_eq_zero hOo (fun r hr => (hs r hr).mdifferentiableAt)
      (fun r hr => (hs r hr).mfderiv) hqO, hOo.mem_nhds hqO] with r hr hrO
    exact φ.injOn (hO r hrO).2 (mem_extChartAt_source _) hr
  have h1 : connectedComponent p ∩ (𝓡∂ 2).interior u.carrier ⊆
      {q | ∀ᶠ r in 𝓝 q, u.toFun r = u.toFun p} := by
    refine (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior
      p).subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
        ⟨p, ⟨mem_connectedComponent, hp⟩, hconst h⟩ fun q ⟨hq, _, hqi⟩ => ?_
    have hq' := mem_closure_iff_frequently.1 hq
    obtain h2 | h2 := key hqi
    · obtain ⟨r, hr, hr'⟩ := (hq'.and_eventually (hconst h2)).exists
      have h3 : u.toFun q = u.toFun p := hr'.symm.trans hr.self_of_nhds
      exact h3 ▸ hconst h2
    · obtain ⟨r, hr, hr'⟩ := (hq'.and_eventually
        (eventually_nhdsWithin_iff.1 h2).eventually_nhds).exists
      have h3 : ∀ᶠ r' in 𝓝 r, r' = q := by
        filter_upwards [hr.eventually_nhds, hr'] with r' h4 h5
        by_contra h6
        exact h5 h6 ((EventuallyEq.mfderiv_eq h4).trans mfderiv_const)
      have := u.neBot_punctured r
      obtain ⟨r', h5, h6⟩ := ((eventually_nhdsWithin_of_eventually_nhds h3).and
        (self_mem_nhdsWithin (a := r) (s := {r}ᶜ))).exists
      exact absurd (h5.trans h3.self_of_nhds.symm) h6
  obtain ⟨q, hq, hqp⟩ := u.isBare p
  have := ChartedSpace.t1Space E X
  refine absurd ?_ hqp
  have h2 := ((𝓡∂ 2).dense_interior (M := u.carrier)).open_subset_closure_inter
    (BorderedRiemannSurface.isOpen_connectedComponent p) hq
  exact closure_minimal (fun r hr => (h1 hr).self_of_nhds)
    (isClosed_singleton.preimage u.continuous_toFun) h2

end BareCurves
