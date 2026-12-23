/-
The linearised equation of the difference of two maps near a curve.
-/
import Canon.Lemmas.BareCurves.Linear.NormalPlanes
import Canon.Lemmas.BareCurves.Unique.FieldsInCharts

/-!
# Differences of near maps with complex tangent planes

Two maps near a holomorphic curve whose tangent planes are complex for the same near structure have
a difference along the curve that solves the normal part of the linearised equation up to terms that
are small compared with the difference and its first derivatives.

## Main definitions

* `BareCurves.TendsToCurve`: maps with complex tangent planes that tend to a curve.

## Main results

* `BareCurves.isSmallForm_linearisedEquation`: the equation for their differences.
-/

open Asymptotics Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Charts

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {l : Filter T}
  (p₀ : S)

/-- The chart at a point. -/
private theorem tendsto_chart : Tendsto (fun q : T × S => (q.1, extChartAt (𝓡∂ 2) p₀ q.2))
    (l ×ˢ 𝓝 p₀) (l ×ˢ 𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) p₀ p₀) :=
  tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt p₀).tendsto.comp
    tendsto_snd, .of_forall fun _ => mem_range_self _⟩)

/-- The chart at a point. -/
private theorem tendsto_chart_symm :
    Tendsto (extChartAt (𝓡∂ 2) p₀).symm (𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) p₀ p₀) (𝓝 p₀) := by
  have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p₀).tendsto
  rw [extChartAt_to_inv] at h
  exact h.mono_left nhdsWithin_le_nhds

end Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type*} {P : Type}
  {i : M → X} {u : S → X} {J' : P → EndoField E X} {T : Type*} {l : Filter T} {e : T → P}
  {v w : T → S → X}

/-- The smooth maps `v t` tend to the curve `u` with their first derivatives, their boundaries are
on the threefold, and their tangent planes are complex for the structures `J' (e t)`. -/
structure TendsToCurve (J' : P → EndoField E X) (i : M → X) (u : S → X) (l : Filter T) (e : T → P)
    (v : T → S → X) : Prop where
  tendsto : Tendsto v l (nearTangent E u)
  contMDiff : ∀ᶠ t in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v t)
  mem_range : ∀ᶠ t in l, ∀ p x, structureAt (J' (e t)) (v t p) (curveDeriv (v t) p x) ∈
    range (curveDeriv (E := E) (v t) p)
  mapsTo : ∀ᶠ t in l, MapsTo (v t) ((𝓡∂ 2).boundary S) (range i)

section NearMaps

variable (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (p₀ : S)
include hu

/-- Near maps in charts. -/
theorem eventually_mem_source (hv : Tendsto v l (nearTangent E u)) :
    ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) p₀ p₀,
      v q.1 ((extChartAt (𝓡∂ 2) p₀).symm q.2) ∈ (extChartAt 𝓘(ℝ, E) (u p₀)).source :=
  (tendsto_fst.prodMk ((tendsto_chart_symm p₀).comp tendsto_snd)).eventually
    ((((tendsto_nearTangent_iff hu).1 hv).tendsto (mem_univ p₀)).eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p₀)))

/-- Complex planes in charts. -/
private theorem eventually_exists_structureInChart_eq (hv : TendsToCurve J' i u l e v) :
    ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) p₀ p₀, ∀ x,
      let c (y : EuclideanSpace ℝ (Fin 2)) : E :=
        extChartAt 𝓘(ℝ, E) (u p₀) (v q.1 ((extChartAt (𝓡∂ 2) p₀).symm y))
      let D := fderivWithin ℝ c (range (𝓡∂ 2)) q.2
      ∃ x', structureInChart (J' (e q.1)) (u p₀) (c q.2) (D x) = D x' := by
  filter_upwards [eventually_mem_source hu p₀ hv.tendsto, hv.contMDiff.prod_inl _,
    hv.mem_range.prod_inl _, tendsto_snd.eventually (show ∀ᶠ y in 𝓝[range (𝓡∂ 2)] _, _ from
      extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p₀)] with q h1 h2 h3 h4 x
  exact exists_structureInChart_eq h4 (h2.mdifferentiableAt (by simp)) h1 h3 x

/-- Reparametrised maps near a curve. -/
theorem TendsToCurve.comp (hw : TendsToCurve J' i u l e w) {θ : T → S → S}
    (hθ : TendsC1 (𝓡∂ 2) (𝓡∂ 2) l θ id univ) (hθs : ∀ᶠ t in l, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (θ t) ∧
      ∀ p, Function.Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ t) p) ∧
        (p ∈ (𝓡∂ 2).boundary S → θ t p ∈ (𝓡∂ 2).boundary S)) :
    TendsToCurve J' i u l e fun t => w t ∘ θ t where
  tendsto := by
    refine (tendsto_nearTangent_iff hu).2 fun ξ _ => ?_
    have h1 := hθ ξ (mem_univ _)
    rw [tangentMap_id] at h1
    refine (((tendsto_nearTangent_iff hu).1 hw.tendsto ξ (mem_univ _)).comp
      (tendsto_fst.prodMk h1)).congr' ?_
    filter_upwards [hθs.prod_inl _, hw.contMDiff.prod_inl _] with q h2 h3
    exact (tangentMap_comp_at q.2 (h3.mdifferentiableAt (by simp))
      (h2.1.mdifferentiableAt (by simp))).symm
  contMDiff := by
    filter_upwards [hw.contMDiff, hθs] with t h1 h2 using h1.comp h2.1
  mem_range := by
    filter_upwards [hw.contMDiff, hθs, hw.mem_range] with t h1 h2 h3 p x
    have h4 : curveDeriv (E := E) (w t ∘ θ t) p = (curveDeriv (E := E) (w t) (θ t p)).comp
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ t) p) :=
      mfderiv_comp p (h1.mdifferentiableAt (by simp)) (h2.1.mdifferentiableAt (by simp))
    obtain ⟨y, hy⟩ := h3 (θ t p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ t) p x)
    obtain ⟨z, rfl⟩ := (h2.2 p).1 y
    rw [h4]
    exact ⟨z, hy⟩
  mapsTo := by
    filter_upwards [hw.mapsTo, hθs] with t h1 h2 p hp using h1 ((h2.2 p).2 hp)

end NearMaps

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F} {a : S → F →L[ℝ] E}

/-- Differences of near maps in charts. -/
private theorem eventually_fieldInCharts_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hv : Tendsto v l (nearTangent E u)) (hw : Tendsto w l (nearTangent E u)) (p₀ : S) :
    ∀ᶠ q in l ×ˢ 𝓝 p₀, fieldInCharts u p₀ (difference g a (v q.1) (w q.1))
      =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) p₀ q.2] fun y =>
        let ψ := extChartAt 𝓘(ℝ, E) (u p₀)
        let p := (extChartAt (𝓡∂ 2) p₀).symm y
        ((show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p)).comp (a p))
          (g (ψ.symm (ψ (w q.1 p))) - g (ψ.symm (ψ (v q.1 p)))) := by
  filter_upwards [(tendsto_chart p₀).eventually (eventually_eventually_prod (H := range (𝓡∂ 2))
    (P := fun t y => v t ((extChartAt (𝓡∂ 2) p₀).symm y) ∈ _) (eventually_mem_source hu p₀ hv)),
    (tendsto_chart p₀).eventually (eventually_eventually_prod (H := range (𝓡∂ 2))
      (P := fun t y => w t ((extChartAt (𝓡∂ 2) p₀).symm y) ∈ _)
        (eventually_mem_source hu p₀ hw))] with q h1 h2
  filter_upwards [h1, h2] with y h1 h2
  exact fieldInCharts_difference h1 h2

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coordinates of maps near a curve. -/
theorem IsCoordinates.tendstoDeriv (hg : IsCoordinates i u g a univ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hv : TendsToCurve J' i u l e v) (p : S) :
    TendstoDeriv l (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p)
      (fun t y => g (v t ((extChartAt (𝓡∂ 2) p).symm y))) (g (u p))
      ((show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (u p)).comp (curveDeriv u p)) := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  have h1 := (tendstoDeriv_inCharts hu hv.tendsto hv.contMDiff p).comp_contDiffAt
    (𝓡∂ 2).uniqueDiffOn (g := fun z => g ((extChartAt 𝓘(ℝ, E) (u p)).symm z)) ?_
  · have h2 : (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u p) (u p) (u p)) = .id ℝ E :=
      ContinuousLinearMap.ext fun x => tangentCoordChange_self hx
    have h3 := (fderiv_comp_extChartAt_symm hg.contMDiff hx).trans (congrArg
      (ContinuousLinearMap.comp (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (u p))) h2)
    rw [h3, extChartAt_to_inv] at h1
    refine h1.congr ((eventually_mem_source hu p hv.tendsto).mono fun q hq => ?_)
    exact congrArg g ((extChartAt 𝓘(ℝ, E) (u p)).left_inv hq).symm
  · filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (u p)] with z hz
    exact hg.contDiffAt hz

/-- Differences of maps near a curve are tangent to the threefold at the boundary. -/
theorem IsCoordinates.eventually_exists_eq (hg : IsCoordinates i u g a univ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hv : TendsToCurve J' i u l e v)
    (hw : TendsToCurve J' i u l e w) (p : S) :
    ∀ᶠ q in l ×ˢ 𝓝 (p, p), q.2.1 ∈ (𝓡∂ 2).boundary S → q.2.2 ∈ (𝓡∂ 2).boundary S →
      ∀ m, i m = u q.2.1 →
        ∃ x, a q.2.1 (g (w q.1 q.2.2) - g (v q.1 q.2.1)) = threefoldDeriv i m x := by
  have hv0 := ((tendsto_nearTangent_iff hu).1 hv.tendsto).tendsto (mem_univ p)
  have hw0 := ((tendsto_nearTangent_iff hu).1 hw.tendsto).tendsto (mem_univ p)
  have h1 : Tendsto (fun q : T × S × S => (q.2.1, w q.1 q.2.2, v q.1 q.2.1)) (l ×ˢ 𝓝 (p, p))
      (𝓝 (p, u p, u p)) :=
    ((continuous_fst.tendsto (p, p)).comp tendsto_snd).prodMk_nhds
      ((hw0.comp (tendsto_fst.prodMk ((continuous_snd.tendsto (p, p)).comp
        tendsto_snd))).prodMk_nhds (hv0.comp (tendsto_fst.prodMk
          ((continuous_fst.tendsto (p, p)).comp tendsto_snd))))
  filter_upwards [h1.eventually (hg.eventually_mem p (mem_univ p)), hv.mapsTo.prod_inl _,
    hw.mapsTo.prod_inl _] with q h2 h3 h4 h5 h6
  exact h2 h5 (h4 h6) (h3 h5)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e₀ : P} {N : S → E →L[ℝ] E}

/-- The estimate in charts. -/
private theorem isLittleO_inCharts (hu : IsBorderedCurve (J' e₀) i u)
    (hg : IsCoordinates i u g a univ) (hJ : IsSmoothFamily J' e₀) (he : Tendsto e l (𝓝 e₀))
    (hN : IsNormalProjection (J' e₀) u N) (hv : TendsToCurve J' i u l e v)
    (hw : TendsToCurve J' i u l e w) (p₀ : S) :
    let φ := extChartAt (𝓡∂ 2) p₀
    let ψ := extChartAt 𝓘(ℝ, E) (u p₀)
    let H := range (𝓡∂ 2)
    let t (p : S) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p)
    let t' (p : S) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (u p₀) (u p) (u p)
    let c (y : EuclideanSpace ℝ (Fin 2)) : E := ψ (u (φ.symm y))
    let ν (s : T) (y : EuclideanSpace ℝ (Fin 2)) : E := ((t (φ.symm y)).comp (a (φ.symm y)))
      (g (ψ.symm (ψ (w s (φ.symm y)))) - g (ψ.symm (ψ (v s (φ.symm y)))))
    let K := structureInChart (J' e₀) (u p₀)
    (fun q : T × EuclideanSpace ℝ (Fin 2) => ((t (φ.symm q.2)).comp ((N (φ.symm q.2)).comp
      (t' (φ.symm q.2)))).comp (fderivWithin ℝ (ν q.1) H q.2 +
        (K (c q.2)).comp ((fderivWithin ℝ (ν q.1) H q.2).comp turn) +
          (fderiv ℝ K (c q.2) (ν q.1 q.2)).comp ((fderivWithin ℝ c H q.2).comp turn)))
            =o[l ×ˢ 𝓝[H] φ p₀] fun q => ‖ν q.1 q.2‖ + ‖fderivWithin ℝ (ν q.1) H q.2‖ := by
  intro φ ψ H t t' c ν K
  have hy₀ : φ p₀ ∈ H := mem_range_self _
  have hys : ∀ᶠ y in 𝓝[H] φ p₀, y ∈ φ.target ∧ u (φ.symm y) ∈ ψ.source :=
    Eventually.and (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p₀)
      ((tendsto_chart_symm p₀).eventually (hu.contMDiff.continuous.continuousAt.eventually
        (extChartAt_source_mem_nhds (u p₀))))
  have hus : ∀ᶠ y in 𝓝[H] φ p₀, ContDiffWithinAt ℝ ∞ c H y :=
    hys.mono fun y hy => contDiffWithinAt_inCharts hy.1 hu.contMDiff.contMDiffAt hy.2
  have h1 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p₀)
  have hU : fderivWithin ℝ c H (φ p₀) = curveDeriv (E := E) u p₀ := by
    refine (fderivWithin_inCharts (mem_extChartAt_target (I := 𝓡∂ 2) p₀)
      (extChartAt_to_inv (I := 𝓡∂ 2) p₀) (hu.contMDiff.mdifferentiableAt (by simp)) h1).trans ?_
    ext x
    exact (tangentCoordChange_self h1).trans (congrArg (curveDeriv (E := E) u p₀)
      (tangentCoordChange_self (mem_extChartAt_source p₀)))
  obtain ⟨O, hO, hJO, hJs⟩ := hJ
  have hN' := contMDiffAt_inChart hu.contMDiff hN.isSmoothAlong p₀
  have hK (x : EuclideanSpace ℝ (Fin 2)) :
      K (ψ (u p₀)) (curveDeriv (E := E) u p₀ x) = curveDeriv (E := E) u p₀ (turn x) := by
    exact (congrArg (fun L : E →L[ℝ] E => L (curveDeriv (E := E) u p₀ x))
      (structureInChart_self (J := J' e₀) (u p₀))).trans (hu.isHolomorphic p₀ x).symm
  have hN₀ (x : EuclideanSpace ℝ (Fin 2)) :
      t p₀ (N p₀ (t' p₀ (curveDeriv (E := E) u p₀ x))) = 0 := by
    rw [tangentCoordChange_self h1, tangentCoordChange_self h1, hN.eq_zero_iff]
    exact mem_range_self x
  exact isLittleO_of_charts (K := fun q => structureInChart (J' q.1) (u p₀) q.2)
    (G := fun z => g (ψ.symm z)) (𝓡∂ 2).uniqueDiffOn hy₀
    (tendstoDeriv_inCharts hu.contMDiff hv.tendsto hv.contMDiff p₀)
    (tendstoDeriv_inCharts hu.contMDiff hw.tendsto hw.contMDiff p₀)
    (hg.contDiffAt (mem_extChartAt_target (u p₀)))
    (hys.mono fun y hy => hg.contDiffWithinAt hy.1 hy.2) hus
    (congrArg (fun p => ψ (u p)) (extChartAt_to_inv (I := 𝓡∂ 2) p₀)) hU
    (hys.mono fun y hy => hg.apply_fderiv hy.2)
    (contDiffAt_structureInChart_family (hJs.contMDiffAt (x := (e₀, u p₀))
      (prod_mem_nhds hO univ_mem))) he (hu.injective p₀) turn_turn (fun x => hK x)
    (eventually_exists_structureInChart_eq hu.contMDiff p₀ hv)
    (eventually_exists_structureInChart_eq hu.contMDiff p₀ hw)
    (hN'.continuousAt.tendsto.comp (tendsto_chart_symm p₀)) hN₀

/-- **The main estimate.** The difference of two maps near a curve with complex tangent planes
solves the normal part of the linearised equation up to small terms. -/
theorem isSmallForm_linearisedEquation (hu : IsBorderedCurve (J' e₀) i u)
    (hg : IsCoordinates i u g a univ) (hJ : IsSmoothFamily J' e₀) (he : Tendsto e l (𝓝 e₀))
    (hN : IsNormalProjection (J' e₀) u N) (hv : TendsToCurve J' i u l e v)
    (hw : TendsToCurve J' i u l e w) :
    IsSmallForm u l (fun t => difference g a (v t) (w t)) fun t p =>
      (N p).comp (linearisedEquation (J' e₀) u (difference g a (v t) (w t)) p) := by
  intro p₀
  have h1 := (isLittleO_inCharts hu hg hJ he hN hv hw p₀).comp_tendsto (tendsto_chart p₀)
  have h2 := eventually_fieldInCharts_eq (g := g) (a := a) hu.contMDiff hv.tendsto hw.tendsto p₀
  refine h1.congr' ?_ ?_
  · filter_upwards [h2, hv.contMDiff.prod_inl _, hw.contMDiff.prod_inl _,
      tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p₀),
      tendsto_snd.eventually (hu.contMDiff.continuous.continuousAt.eventually
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p₀)))] with q hq h3 h4 h5 h6
    have h7 := linearisedEquation_inCharts hu.isAlmostComplexStructure (hg.isSmoothAlong h3 h4)
      (hu.isHolomorphic q.2) h5 h6
    have h8 : (extChartAt (𝓡∂ 2) p₀).symm (extChartAt (𝓡∂ 2) p₀ q.2) = q.2 :=
      (extChartAt (𝓡∂ 2) p₀).left_inv h5
    have h9 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u q.2)
    dsimp only at h7
    rw [hq.fderivWithin_eq (hq.eq_of_nhdsWithin (mem_range_self _)),
      hq.eq_of_nhdsWithin (mem_range_self _)] at h7
    refine (congrArg (ContinuousLinearMap.comp _) h7.symm).trans ?_
    simp only [h8]
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨h9, h6⟩, h9⟩, tangentCoordChange_self h9]
  · filter_upwards [h2] with q hq
    simp only [Function.comp_apply, jetSize]
    rw [hq.fderivWithin_eq (hq.eq_of_nhdsWithin (mem_range_self _)),
      hq.eq_of_nhdsWithin (mem_range_self _)]

end BareCurves
