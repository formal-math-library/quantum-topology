/-
Points where a holomorphic map is immersed.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.CompactPrimitives
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Canon.Lemmas.RiemannSurface.ComponentInterior

/-!
# Points where a holomorphic map is immersed

The almost complex structures may depend on the point of the surface, as long as they are smooth
along the map.

## Main results

* `BareCurves.apply_eq_of_eventually_eq`: a holomorphic map that is constant near a point is
  constant on the component of this point.
* `BareCurves.exists_mem_interior_injective`: on each open set a holomorphic bare map is immersed at
  some inner point.
* `BareCurves.exists_mem_injective_curveDeriv`: it does not send all of these to the threefold.
-/

open Filter Manifold Set SkeinCount Topology
open BorderedRiemannSurface (insideTarget isOpen_insideTarget toComplex_mem_insideTarget)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {u : S → X} {p : S}

section Curves

variable {J : S → EndoField E X}
  (hJ : ∀ q (v : TangentSpace 𝓘(ℝ, E) (u q)), J q (u q) (J q (u q) v) = -v)
  (hJ' : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q => Bundle.TotalSpace.mk'
    (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (u q)
      (J q (u q)))
  (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
  (hh : ∀ q v, curveDeriv (E := E) u q (turn v) = structureAt (J q) (u q) (curveDeriv u q v))

include hJ hJ' hu hh

/-- The points near which a holomorphic map has a given value spread in the interior. -/
private theorem eventually_eq_of_frequently (hp : p ∈ (𝓡∂ 2).interior S) {x : X}
    (h : ∃ᶠ q in 𝓝 p, ∀ᶠ r in 𝓝 q, u r = x) : ∀ᶠ r in 𝓝 p, u r = x := by
  obtain rfl : u p = x := tendsto_nhds_unique_of_frequently_eq (hu.continuous.tendsto p)
    tendsto_const_nhds (h.mono fun q hq => hq.self_of_nhds)
  have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
  have hz₀ : chartCoord p p ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p) :=
    toComplex_mem_insideTarget (chart_mem_atlas _ p) (mem_chart_source _ p) hp
  set φ := extChartAt 𝓘(ℝ, E) (u p)
  have hc := (contMDiffAt_chartCoord hps).continuousAt
  have hg := (contMDiffAt_chartPoint hz₀).continuousAt
  rw [ContinuousAt, chartPoint_chartCoord hps] at hg
  let F (z : ℂ) : E := φ (u (chartPoint p z)) - φ (u p)
  let A (z : ℂ) : E →L[ℝ] E :=
    structureInChart (J (chartPoint p z)) (u p) (φ (u (chartPoint p z)))
  have hev : ∀ᶠ z in 𝓝 (chartCoord p p), z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p) ∧
      u (chartPoint p z) ∈ φ.source :=
    ((isOpen_insideTarget _).eventually_mem hz₀).and (hg.eventually
      (hu.continuous.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))))
  have hφ {z : ℂ} (hz : z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p))
      (hx : u (chartPoint p z) ∈ φ.source) :
      ContDiffAt ℝ ∞ (fun z => φ (u (chartPoint p z))) z :=
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp z
      ((hu _).comp z (contMDiffAt_chartPoint hz))).contDiffAt
  have hA {r : S} (hr : u r ∈ φ.source) (a : E) : structureInChart (J r) (u p) (φ (u r))
      (tangentCoordChange 𝓘(ℝ, E) (u r) (u p) (u r) a) =
        tangentCoordChange 𝓘(ℝ, E) (u r) (u p) (u r) (structureAt (J r) (u r) a) := by
    rw [structureInChart_tangentCoordChange (mem_extChartAt_source _) hr, structureInChart_self]
  have hJJ (r : S) (v : E) : structureAt (J r) (u r) (structureAt (J r) (u r) v) = -v := hJ r v
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hA2 : ContDiffAt ℝ ∞ A (chartCoord p p) := by
    refine (ContMDiffAt.comp_of_eq ((contMDiffAt_hom_bundle _).1 (hJ' p)).2
      (contMDiffAt_chartPoint hz₀) (chartPoint_chartCoord hps)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    simp only [A, structureInChart, φ, (extChartAt 𝓘(ℝ, E) (u p)).left_inv hz.2]
    exact (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) u u (fun r => J r (u r))
      (by simpa [φ] using hz.2) (by simpa [φ] using hz.2)).symm
  have key : ∀ᶠ z in 𝓝 (chartCoord p p), F z = 0 := by
    refine FloerAnalysis.eventually_zero_of_dbar_le (J := A) (C := 0)
      ((hA2.of_le h2).eventually (by simp)) (hev.mono fun z hz v => ?_)
      (hev.mono fun z hz => ?_) (hev.mono fun z hz => ?_) ?_
    · obtain ⟨a, rfl⟩ : ∃ a, v = tangentCoordChange 𝓘(ℝ, E) (u (chartPoint p z)) (u p)
          (u (chartPoint p z)) a := ⟨tangentCoordChange 𝓘(ℝ, E) (u p) (u (chartPoint p z))
            (u (chartPoint p z)) v, ((tangentCoordChange_comp ⟨⟨hz.2, mem_extChartAt_source _⟩,
              hz.2⟩).trans (tangentCoordChange_self hz.2)).symm⟩
      simp only [A, hA hz.2, hJJ, map_neg]
    · exact ((hφ hz.1 hz.2).sub contDiffAt_const).of_le h2
    · set r := chartPoint p z with hr
      have hrs : r ∈ (extChartAt (𝓡∂ 2) p).source :=
        (extChartAt (𝓡∂ 2) p).map_target (interior_subset (chartPoint_mem hz.1))
      have hF : DifferentiableAt ℝ F z :=
        ((hφ hz.1 hz.2).sub contDiffAt_const).differentiableAt (by simp)
      have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) (F ∘ chartCoord p) r
          ((fderiv ℝ F z).comp (chartDeriv p r)) := by
        refine HasMFDerivAt.comp r (f := chartCoord p) ?_ (hasMFDerivAt_chartCoord hrs)
        rw [hr, chartCoord_chartPoint hz.1]
        exact hF.hasFDerivAt.hasMFDerivAt
      let T : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (u r) (u p) (u r)
      have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u r) T := by
        have h4 : u r ∈ (chartAt E (u p)).source := by
          rw [← extChartAt_source 𝓘(ℝ, E)]
          exact hz.2
        exact (hasMFDerivAt_extChartAt h4).congr_mfderiv (mfderiv_chartAt_eq_tangentCoordChange h4)
      have h5 := ((h3.comp r ((hu r).mdifferentiableAt (by simp)).hasMFDerivAt).sub
        (hasMFDerivAt_const (φ (u p)) r)).congr_of_eventuallyEq (f₁ := F ∘ chartCoord p) (by
          filter_upwards [(isOpen_extChartAt_source p).mem_nhds hrs] with q hq
          simp only [F, Function.comp_apply, chartPoint_chartCoord hq]
          rfl)
      have h6 (v : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ F z (chartDeriv p r v) =
          T (curveDeriv u r v) :=
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
          (hasMFDerivAt_unique h1 h5)).trans (sub_zero _)
      have h7 := h6 (unitVector p r)
      have h8 := h6 (turn (unitVector p r))
      rw [chartDeriv_turn hrs, chartDeriv_unitVector hrs, mul_one] at h8
      rw [chartDeriv_unitVector hrs] at h7
      rw [h7, h8, hh]
      show ‖_ + structureInChart (J r) (u p) (φ (u r)) _‖ ≤ _
      rw [hA hz.2, hJJ, map_neg, add_neg_cancel, norm_zero, zero_mul]
    · refine mem_closure_iff_frequently.2 (hc.tendsto.frequently ?_)
      refine (h.and_eventually (((isOpen_extChartAt_source (I := 𝓡∂ 2) p).eventually_mem hps).and
        (hc.tendsto.eventually ((isOpen_insideTarget _).eventually_mem hz₀)))).mono ?_
      rintro q ⟨hq, hqs, hqz⟩
      have h1 := (contMDiffAt_chartPoint hqz).continuousAt
      rw [ContinuousAt, chartPoint_chartCoord hqs] at h1
      exact mem_interior_iff_mem_nhds.2 ((h1.eventually hq).mono fun z hz => by
        show φ (u (chartPoint p z)) - φ (u p) = 0
        rw [hz, sub_self])
  filter_upwards [hc.tendsto.eventually key, (isOpen_extChartAt_source (I := 𝓡∂ 2) p).eventually_mem
    hps, hu.continuous.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))]
    with r hr hrs hrx
  simp only [F, chartPoint_chartCoord hrs] at hr
  exact φ.injOn hrx (mem_extChartAt_source _) (sub_eq_zero.1 hr)

/-- **A holomorphic map that is constant near a point** is constant on its component. -/
theorem apply_eq_of_eventually_eq (h : ∀ᶠ q in 𝓝 p, u q = u p) {q : S}
    (hq : q ∈ connectedComponent p) : u q = u p := by
  have hZ : IsOpen {q | ∀ᶠ r in 𝓝 q, u r = u p} := isOpen_setOfPred_eventually_nhds
  have hC := BorderedRiemannSurface.isOpen_connectedComponent p
  have h1 : connectedComponent p ∩ (𝓡∂ 2).interior S ⊆ {q | ∀ᶠ r in 𝓝 q, u r = u p} := by
    refine (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior
      p).subset_of_closure_inter_subset hZ ?_ fun r ⟨hr, _, hri⟩ =>
        eventually_eq_of_frequently hJ hJ' hu hh hri (mem_closure_iff_frequently.1 hr)
    obtain ⟨s, ⟨hs, hsZ⟩, hsi⟩ := mem_closure_iff.1 ((𝓡∂ 2).dense_interior (M := S) p) _
      (hC.inter hZ) ⟨mem_connectedComponent, h⟩
    exact ⟨s, ⟨hs, hsi⟩, hsZ⟩
  have h2 := ((𝓡∂ 2).dense_interior (M := S)).open_subset_closure_inter hC hq
  exact closure_minimal (fun r hr => (h1 hr).self_of_nhds)
    (isClosed_eq hu.continuous continuous_const) h2

end Curves

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

omit [T2Space X] [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- Where a surface lies in an embedded threefold, its tangent vectors are tangent to the
threefold. -/
theorem exists_forall_threefoldDeriv_eq (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (h : ∀ᶠ q in 𝓝 p, u q ∈ range i) :
    ∃ m, i m = u p ∧ ∀ v, ∃ w, threefoldDeriv (E := E) i m w = curveDeriv u p v := by
  obtain ⟨m, hm⟩ := h.self_of_nhds
  obtain ⟨U, ρ, N, hU, hN, hmN, hNU, hρ, hρi⟩ :=
    exists_leftInverse_nhds (hi.isImmersion.isImmersionAt m)
  obtain ⟨O, hO, rfl⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 hN
  have h1 : u =ᶠ[𝓝 p] i ∘ ρ ∘ u := by
    filter_upwards [h, hu.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds
      (show u p ∈ O from hm ▸ hmN))] with q hq hqO
    obtain ⟨m', hm'⟩ := hq
    show u q = i (ρ (u q))
    rw [← hm', hρi m' (show i m' ∈ O from hm' ▸ hqO)]
  have h2 : ρ (u p) = m := by rw [← hm, hρi m hmN]
  have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E) i (ρ (u p)) (threefoldDeriv (E := E) i m) := by
    rw [h2]
    exact ((hi.contMDiff m).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) ρ (u p) :=
    (hρ.contMDiffAt (hU.mem_nhds (hm ▸ hNU hmN))).mdifferentiableAt (by simp)
  have h5 := (h3.comp p (h4.hasMFDerivAt.comp p
    ((hu p).mdifferentiableAt (by simp)).hasMFDerivAt)).congr_of_eventuallyEq h1
  exact ⟨m, hm, fun v => ⟨_, (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
    h5.mfderiv).symm⟩⟩

variable {L : Set X} {u : BareMap L} {J : u.carrier → EndoField E X}

/-- **Immersed points are dense.** On each open set a holomorphic bare map is immersed at some inner
point. -/
theorem exists_mem_interior_injective
    (hJ : ∀ q (v : TangentSpace 𝓘(ℝ, E) (u.toFun q)), J q _ (J q _ v) = -v)
    (hJ' : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
        (u.toFun q) (J q (u.toFun q))) (hu : u.IsHolomorphic J) {O : Set u.carrier} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ q ∈ O, q ∈ (𝓡∂ 2).interior u.carrier ∧
      Function.Injective (curveDeriv (E := E) u.toFun q) := by
  have hJJ (q : u.carrier) : (J q (u.toFun q)).comp (J q (u.toFun q)) =
    -ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext (hJ q)
  by_contra! h
  have hI : IsOpen (O ∩ (𝓡∂ 2).interior u.carrier) :=
    hO.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  have hd : ∀ q ∈ O ∩ (𝓡∂ 2).interior u.carrier, curveDeriv (E := E) u.toFun q = 0 := by
    intro q hq
    by_contra h1
    refine h q hq.1 hq.2 ((injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => h1 ?_)
    ext w
    obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn hv0 w
    rw [map_add, map_smul, map_smul, hu.curveDeriv_turn (hJJ q), hv, map_zero, smul_zero, smul_zero,
      add_zero, zero_apply]
  obtain ⟨p, hp, hpi⟩ := (𝓡∂ 2).dense_interior.inter_open_nonempty O hO hne
  set φ := extChartAt 𝓘(ℝ, E) (u.toFun p)
  have hφ : IsOpen (u.toFun ⁻¹' φ.source) :=
    (isOpen_extChartAt_source _).preimage u.continuous_toFun
  have hs (q) (hq : q ∈ O ∩ (𝓡∂ 2).interior u.carrier ∩ u.toFun ⁻¹' φ.source) :
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) (φ ∘ u.toFun) q (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) := by
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
      ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv (hd q hq.1)
    exact ((hasMFDerivAt_extChartAt (I := 𝓘(ℝ, E)) (by
      rw [← extChartAt_source 𝓘(ℝ, E)]
      exact hq.2)).comp q h1).congr_mfderiv (ContinuousLinearMap.comp_zero _)
  have h1 := eventually_eq_of_mfderiv_eq_zero (hI.inter hφ)
    (fun q hq => (hs q hq).mdifferentiableAt) (fun q hq => (hs q hq).mfderiv)
    ⟨⟨hp, hpi⟩, mem_extChartAt_source _⟩
  obtain ⟨q, hq, hne⟩ := u.isBare p
  refine hne (apply_eq_of_eventually_eq hJ hJ' hu.1 (fun q => hu.curveDeriv_turn (hJJ q)) ?_ hq)
  filter_upwards [h1, hφ.mem_nhds (mem_extChartAt_source _)] with r hr hr'
  exact φ.injOn hr' (mem_extChartAt_source _) hr

section Sheets

variable (hJ : ∀ q, IsAlmostComplexStructure (J q)) (hu : u.IsHolomorphic J)
  (hJ' : ∀ q, ∀ᶠ r in 𝓝 (q, u.toFun q), J r.1 r.2 = J q r.2)

include hJ hu hJ'

/-- Immersed points are dense also for almost complex structures that depend on the sheet. -/
theorem exists_mem_interior_injective_of_sheets {O : Set u.carrier} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ q ∈ O, q ∈ (𝓡∂ 2).interior u.carrier ∧
      Function.Injective (curveDeriv (E := E) u.toFun q) :=
  exists_mem_interior_injective (fun q => DFunLike.congr_fun ((hJ q).comp_self _)) (fun q =>
    (((hJ q).contMDiff (u.toFun q)).comp q (hu.1 q)).congr_of_eventuallyEq <| by
      filter_upwards [((continuous_id.prodMk u.continuous_toFun).tendsto q).eventually (hJ' q)]
        with r hr
      exact congrArg (Bundle.TotalSpace.mk' _ _) hr) hu hO hne

/-- On each open set a holomorphic bare map is immersed at some inner point that it does not send to
the Lagrangian threefold. -/
theorem exists_mem_injective_curveDeriv [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hr : ∀ q m v v', threefoldDeriv (E := E) i m v =
      structureAt (J q) (i m) (threefoldDeriv i m v') → v = 0) {O : Set u.carrier}
    (hO : IsOpen O) (hne : O.Nonempty) : ∃ q ∈ O, q ∈ (𝓡∂ 2).interior u.carrier ∧
      Function.Injective (curveDeriv (E := E) u.toFun q) ∧ u.toFun q ∉ range i := by
  by_contra! h
  obtain ⟨q, hq, hqi, h2⟩ := exists_mem_interior_injective_of_sheets hJ hu hJ' hO hne
  have h3 : ∀ᶠ r in 𝓝 q, u.toFun r ∈ range i := by
    filter_upwards [hO.mem_nhds hq,
      ((𝓡∂ 2).isOpen_interior (M := u.carrier) (n := ∞) (by simp)).mem_nhds hqi,
      eventually_injective_curveDeriv (P := ℝ) (K := 𝓡∂ 2) (y := fun _ => u.toFun)
        (e := fun _ => 0) (p := id) (q₁ := q) (hu.1.contMDiffAt.comp _ contMDiffAt_snd) h2
        contMDiffAt_const contMDiffAt_id] with r hr hri hr'
    exact h r hr hri hr'
  obtain ⟨m, hm, hv⟩ := exists_forall_threefoldDeriv_eq
    ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
      hi.1.isEmbedding⟩ hu.1 h3
  obtain ⟨w, hw⟩ := hv (EuclideanSpace.single 1 1)
  obtain ⟨w', hw'⟩ := hv (turn (EuclideanSpace.single 1 1))
  have h4 := hr q m w' w (by
    rw [hw, hw', hu.curveDeriv_turn ((hJ q).comp_self _), hm])
  rw [h4, map_zero] at hw'
  have h5 := h2 (hw'.symm.trans (map_zero _).symm)
  simpa [turn] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h5

end Sheets

end BareCurves
