/-
The linearised equation of a holomorphic curve in charts.
-/
import Canon.Lemmas.BareCurves.Linear.Turn
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.LinearisedEquation

/-!
# The linearised equation of a holomorphic curve

The linearised equation is defined at each point in the chart of the target there.  At the points of
a holomorphic curve it can be computed in any chart, also when the curve is holomorphic for another
complex structure of the surface.

## Main definition

* `BareCurves.variation`: the derivative of `du a + J (du b)` when the curve moves.

## Main results

* `BareCurves.tangentCoordChange_linearisedEquation`: the linearised equation in a chart.
* `BareCurves.linearisedEquation_turn`: it is complex antilinear.
* `BareCurves.contMDiff_linearisedEquation`: it carries smooth fields to smooth forms.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

section Differential

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold K ∞ N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : N → F}
  {v : TangentBundle K N}

/-- The differential of a function that is smooth near a point. -/
theorem contMDiffAt_mfderiv (hf : ContMDiffAt K 𝓘(ℝ, F) ∞ f v.1) :
    ContMDiffAt K.tangent 𝓘(ℝ, F) ∞
      (fun w : TangentBundle K N => (mfderiv K 𝓘(ℝ, F) f w.1 w.2 : F)) v := by
  obtain ⟨h1, h2⟩ := Bundle.contMDiffAt_totalSpace.1 (contMDiffAt_id (I := K.tangent)
    (n := ∞) (x := v))
  have h3 := (hf.mfderiv_const (m := ∞) (by simp)).comp v h1
  refine (h3.clm_apply h2).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := K)
    v.1).mem_nhds (mem_extChartAt_source v.1))] with w hw
  have h4 : tangentCoordChange K v.1 w.1 w.1 (tangentCoordChange K w.1 v.1 w.1 w.2) = w.2 :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source w.1, hw⟩, mem_extChartAt_source w.1⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source w.1))
  have h5 := inTangentCoordinates_eq (I := K) (I' := 𝓘(ℝ, F)) id f (fun q => mfderiv K 𝓘(ℝ, F) f q)
    (x₀ := v.1) (x := w.1) (extChartAt_source (I := K) v.1 ▸ hw) (mem_univ _)
  rw [TangentBundle.coordChange_model_space] at h5
  exact ((congrArg (fun L : G →L[ℝ] F => L (tangentCoordChange K w.1 v.1 w.1 w.2)) h5).trans
    (congrArg (mfderiv K 𝓘(ℝ, F) f w.1) h4)).symm

omit [IsManifold K ∞ N] in
/-- The differential of the values of a field of linear maps. -/
theorem hasMFDerivAt_clm_apply {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {A : N → F →L[ℝ] F'} {p : N} {A' : G →L[ℝ] F →L[ℝ] F'} {f' : G →L[ℝ] F}
    (hA : HasMFDerivAt K 𝓘(ℝ, F →L[ℝ] F') A p A') (hf : HasMFDerivAt K 𝓘(ℝ, F) f p f') :
    HasMFDerivAt K 𝓘(ℝ, F') (fun q => A q (f q)) p ((A p).comp f' + A'.flip (f p)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F')).hasFDerivAt
    (A p, f p)).hasMFDerivAt.comp p (f := fun q => (A q, f q)) ⟨hA.1.prodMk hf.1, hA.2.prodMk hf.2⟩

end Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

section Chart

variable {x x₀ y : X}

/-- The structure in the chart at a point. -/
theorem structureInChart_self (x : X) :
    structureInChart J x (extChartAt 𝓘(ℝ, E) x x) = structureAt J x := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [structureInChart, (extChartAt 𝓘(ℝ, E) x).left_inv hx,
    ContinuousLinearMap.comp_apply, tangentCoordChange_self hx]

/-- The structures in two charts. -/
theorem structureInChart_tangentCoordChange (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hy₀ : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (a : E) :
    structureInChart J x₀ (extChartAt 𝓘(ℝ, E) x₀ y) (tangentCoordChange 𝓘(ℝ, E) x x₀ y a) =
      tangentCoordChange 𝓘(ℝ, E) x x₀ y (structureInChart J x (extChartAt 𝓘(ℝ, E) x y) a) := by
  have h := mem_extChartAt_source (I := 𝓘(ℝ, E)) y
  simp only [structureInChart, (extChartAt 𝓘(ℝ, E) x₀).left_inv hy₀,
    (extChartAt 𝓘(ℝ, E) x).left_inv hy, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨hy, hy₀⟩, h⟩, tangentCoordChange_comp ⟨⟨h, hy⟩, hy₀⟩]

/-- The change of charts. -/
private theorem contDiffAt_chartChange (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hy₀ : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ContDiffAt ℝ ∞ (fun z => extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x).symm z))
      (extChartAt 𝓘(ℝ, E) x y) ∧
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) x y), z ∈ (extChartAt 𝓘(ℝ, E) x).target ∧
      (extChartAt 𝓘(ℝ, E) x).symm z ∈ (extChartAt 𝓘(ℝ, E) x₀).source ∧
        fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x).symm z)) z =
          tangentCoordChange 𝓘(ℝ, E) x x₀ ((extChartAt 𝓘(ℝ, E) x).symm z) := by
  have h0 : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x y) ∈
      (extChartAt 𝓘(ℝ, E) x₀).source :=
    (congrArg (· ∈ _) ((extChartAt 𝓘(ℝ, E) x).left_inv hy)).mpr hy₀
  have h1 := contDiffWithinAt_ext_coord_change (n := ∞) (I := 𝓘(ℝ, E)) x₀ x
    (y := extChartAt 𝓘(ℝ, E) x y) (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨(extChartAt 𝓘(ℝ, E) x).map_source hy, h0⟩)
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h1
  refine ⟨h1, ?_⟩
  filter_upwards [extChartAt_target_mem_nhds' ((extChartAt 𝓘(ℝ, E) x).map_source hy),
    (continuousAt_extChartAt_symm' hy).preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds h0)] with z hz hz'
  have h2 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := x) (y := x₀)
    ⟨(extChartAt 𝓘(ℝ, E) x).map_target hz, hz'⟩
  rw [(extChartAt 𝓘(ℝ, E) x).right_inv hz, modelWithCornersSelf_coe, range_id,
    hasFDerivWithinAt_univ] at h2
  exact ⟨hz, hz', h2.fderiv⟩

/-- An almost complex structure is smooth in all charts. -/
theorem contDiffAt_structureInChart (hJ : IsAlmostComplexStructure J)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source) :
    ContDiffAt ℝ ∞ (structureInChart J x) (extChartAt 𝓘(ℝ, E) x y) := by
  have h := mem_extChartAt_source (I := 𝓘(ℝ, E)) y
  obtain ⟨h1, h2⟩ := contDiffAt_chartChange h hy
  obtain ⟨h3, h4⟩ := contDiffAt_chartChange hy h
  let f (z : E) : E := extChartAt 𝓘(ℝ, E) y ((extChartAt 𝓘(ℝ, E) x).symm z)
  have h5 : f (extChartAt 𝓘(ℝ, E) x y) = extChartAt 𝓘(ℝ, E) y y :=
    congrArg _ ((extChartAt 𝓘(ℝ, E) x).left_inv hy)
  have h6 {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
      (hg : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, E) y y)) :
      ContDiffAt ℝ ∞ (g ∘ f) (extChartAt 𝓘(ℝ, E) x y) := (h5 ▸ hg).comp _ h3
  refine ((h6 (h1.fderiv_right (m := ∞) (by simp))).clm_comp
    ((h6 (FurtherProofs.OoguriVafa.contDiffAt_structureInChart hJ y)).clm_comp
      (h3.fderiv_right (m := ∞) (by simp)))).congr_of_eventuallyEq ?_
  filter_upwards [h4, (h3.continuousAt (x := extChartAt 𝓘(ℝ, E) x y)).eventually
    (show ∀ᶠ z in 𝓝 (f (extChartAt 𝓘(ℝ, E) x y)), _ from h5 ▸ h2)] with z hz hz'
  have h8 := (extChartAt 𝓘(ℝ, E) x).map_target hz.1
  have h9 : (extChartAt 𝓘(ℝ, E) y).symm (f z) = (extChartAt 𝓘(ℝ, E) x).symm z :=
    (extChartAt 𝓘(ℝ, E) y).left_inv hz.2.1
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [hz'.2.2, hz.2.2, h9]
  have h10 := structureInChart_tangentCoordChange (J := J) hz.2.1 h8
    (tangentCoordChange 𝓘(ℝ, E) x y ((extChartAt 𝓘(ℝ, E) x).symm z) a)
  rwa [tangentCoordChange_comp ⟨⟨h8, hz.2.1⟩, h8⟩, tangentCoordChange_self h8,
    (extChartAt 𝓘(ℝ, E) x).right_inv hz.1] at h10

end Chart

/-- A field along a map is smooth at a point when the map is smooth there and the field is smooth in
the chart. -/
theorem contMDiffAt_field_iff {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → X} {w : N → E} {p : N} {n : WithTop ℕ∞} :
    ContMDiffAt K 𝓘(ℝ, E).tangent n (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p ↔
      ContMDiffAt K 𝓘(ℝ, E) n g p ∧ ContMDiffAt K 𝓘(ℝ, E) n
        (fun q => tangentCoordChange 𝓘(ℝ, E) (g q) (g p) (g q) (w q)) p :=
  Bundle.contMDiffAt_totalSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
  {w : S → E} {p : S} {x₀ : X}

variable (J u w p) in
/-- The derivative of `du a + J (du b)` when the curve `u` moves along the field `w`, at `p` and in
the chart at `u p`. -/
def variation (a b : EuclideanSpace ℝ (Fin 2)) : E :=
  alongDeriv u w p a + structureAt J (u p) (alongDeriv u w p b) +
    fderiv ℝ (structureInChart J (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p)) (w p) (curveDeriv u p b)

/-- The derivative of `du a + J (du b)` in a chart of `X`, where the value is zero. -/
theorem tangentCoordChange_variation (hJ : IsAlmostComplexStructure J)
    (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent 1
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p)
    (hx₀ : u p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : curveDeriv u p b = structureAt J (u p) (curveDeriv u p a)) :
    let c (q : S) : E := extChartAt 𝓘(ℝ, E) x₀ (u q)
    let s (q : S) : E := tangentCoordChange 𝓘(ℝ, E) (u q) x₀ (u q) (w q)
    let D (f : S → E) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p
    tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p) (variation J u w p a b) =
      D s a + structureInChart J x₀ (c p) (D s b) +
        fderiv ℝ (structureInChart J x₀) (c p) (s p) (D c b) := by
  intro c s D
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  set y := extChartAt 𝓘(ℝ, E) (u p) (u p) with hy
  let F (z : E) : E := extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) (u p)).symm z)
  set H : E →L[ℝ] E →L[ℝ] E := fderiv ℝ (fderiv ℝ F) y
  set N := structureInChart J (u p) with hN
  set N₀ := structureInChart J x₀ with hN₀
  obtain ⟨hF, hFe⟩ := contDiffAt_chartChange hx hx₀
  have hFd : HasFDerivAt F (fderiv ℝ F y) y := (hF.differentiableAt (by simp)).hasFDerivAt
  have hFy : F y = c p := congrArg (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) (u p)).left_inv hx)
  have hQ : fderiv ℝ F y = tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p) := by
    rw [hFe.self_of_nhds.2.2, (extChartAt 𝓘(ℝ, E) (u p)).left_inv hx]
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hsymm (a b) : H a b = H b a :=
    (hF.isSymmSndFDerivAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h2)).eq a b
  have hdF : HasFDerivAt (fderiv ℝ F) H y :=
    ((hF.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)).hasFDerivAt
  have hNd : HasFDerivAt N (fderiv ℝ N y) y :=
    ((contDiffAt_structureInChart hJ hx).differentiableAt (by simp)).hasFDerivAt
  have hN₀d : HasFDerivAt N₀ (fderiv ℝ N₀ (F y)) (F y) := by
    rw [hFy]
    exact ((contDiffAt_structureInChart hJ hx₀).differentiableAt (by simp)).hasFDerivAt
  -- the change of charts is complex linear; this is differentiated
  have key (a b : E) : fderiv ℝ F y (fderiv ℝ N y a b) + H a (N y b) =
      N₀ (F y) (H a b) + fderiv ℝ N₀ (F y) (fderiv ℝ F y a) (fderiv ℝ F y b) := by
    have h3 := hdF.clm_apply (hNd.clm_apply (hasFDerivAt_const b y))
    have h4 := (hN₀d.comp y hFd).clm_apply (hdF.clm_apply (hasFDerivAt_const b y))
    have h5 : (fun z => fderiv ℝ F z (N z b)) =ᶠ[𝓝 y] fun z => N₀ (F z) (fderiv ℝ F z b) := by
      filter_upwards [hFe] with z hz
      have h6 := structureInChart_tangentCoordChange (J := J)
        ((extChartAt 𝓘(ℝ, E) (u p)).map_target hz.1) hz.2.1 b
      rw [(extChartAt 𝓘(ℝ, E) (u p)).right_inv hz.1] at h6
      rw [hz.2.2]
      exact h6.symm
    simpa using congrArg (fun L : E →L[ℝ] E => L a) (h3.unique (h4.congr_of_eventuallyEq h5))
  -- the curve and the field in the chart
  obtain ⟨hus, hws⟩ := contMDiffAt_field_iff.1 hw
  replace hus := hus.mdifferentiableAt (by simp)
  have hc : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) (u p) (u q)) p
      (curveDeriv (E := E) u p) := by
    have h3 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E))
      (mem_chart_source _ (u p))).hasMFDerivAt.comp p hus.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h3
    exact h3
  have hs := FurtherProofs.OoguriVafa.hasMFDerivAt_fderiv_apply hc
    (hws.mdifferentiableAt (by simp)).hasMFDerivAt hdF
  have hup : ∀ᶠ q in 𝓝 p, u q ∈ (extChartAt 𝓘(ℝ, E) (u p)).source :=
    hus.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (u p)).mem_nhds hx)
  have hDs : D s = (fderiv ℝ F y).comp (alongDeriv u w p) +
      (H.comp (curveDeriv (E := E) u p)).flip
        (tangentCoordChange 𝓘(ℝ, E) (u p) (u p) (u p) (w p)) := by
    refine (hs.congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [hup, hc.1.eventually hFe] with q hq hq'
    rw [(extChartAt 𝓘(ℝ, E) (u p)).left_inv hq] at hq'
    rw [hq'.2.2, tangentCoordChange_comp ⟨⟨mem_extChartAt_source (u q), hq⟩, hq'.2.1⟩]
  have hDc : D c = (fderiv ℝ F y).comp (curveDeriv (E := E) u p) := by
    refine ((hFd.hasMFDerivAt.comp p hc).congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [hup] with q hq
    exact congrArg (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) (u p)).left_inv hq).symm
  have hN0 : N y = structureAt J (u p) := structureInChart_self _
  have hk := key (w p) (curveDeriv u p b)
  have hJJ : N y (curveDeriv u p b) = -curveDeriv u p a := by
    rw [hN0, hab]
    exact congrArg (fun L : E →L[ℝ] E => L (curveDeriv u p a)) (hJ.comp_self (u p))
  rw [hJJ, map_neg] at hk
  have hNQ (a : E) : N₀ (F y) (fderiv ℝ F y a) = fderiv ℝ F y (N y a) := by
    rw [hQ, hFy]
    exact structureInChart_tangentCoordChange hx hx₀ a
  have hsp : s p = fderiv ℝ F y (w p) := by rw [hQ]
  rw [← hQ, ← hFy, hsp, hDs, hDc, variation, ← hN0]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    tangentCoordChange_self hx, hNQ, hsymm _ (w p)]
  linear_combination (norm := abel) hk

/-- The linearised equation is the derivative of `du a + J (du b)` for `b = i a`. -/
theorem linearisedEquation_apply (a : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u w p a = variation J u w p a (turn a) := rfl

/-- **The linearised equation in a chart** of `X`. -/
theorem tangentCoordChange_linearisedEquation (hJ : IsAlmostComplexStructure J)
    (hw : IsSmoothAlong u w)
    (hu : ∀ v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hx₀ : u p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : EuclideanSpace ℝ (Fin 2)) :
    let c (q : S) : E := extChartAt 𝓘(ℝ, E) x₀ (u q)
    let s (q : S) : E := tangentCoordChange 𝓘(ℝ, E) (u q) x₀ (u q) (w q)
    let D (f : S → E) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p
    tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p) (linearisedEquation J u w p v) =
      D s v + structureInChart J x₀ (c p) (D s (turn v)) +
        fderiv ℝ (structureInChart J x₀) (c p) (s p) (D c (turn v)) :=
  tangentCoordChange_variation hJ ((hw p).of_le (by simp)) hx₀ (hu v)

/-- The structure in a chart is complex. -/
private theorem structureInChart_structureInChart (hJ : IsAlmostComplexStructure J) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (a : E) :
    structureInChart J x₀ y (structureInChart J x₀ y a) = -a := by
  have h := (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  have h' := mem_extChartAt_source (I := 𝓘(ℝ, E)) ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  simp only [structureInChart, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨h', h⟩, h'⟩, tangentCoordChange_self h']
  refine (congrArg _ (congrArg (fun L : E →L[ℝ] E => L _) (hJ.comp_self _))).trans ?_
  refine (map_neg _ _).trans (congrArg Neg.neg ?_)
  exact (tangentCoordChange_comp ⟨⟨h, h'⟩, h⟩).trans (tangentCoordChange_self h)

/-- Where the curve is holomorphic, the derivative of `du a + J (du b)` is complex antilinear. -/
theorem variation_neg (hJ : IsAlmostComplexStructure J) {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : curveDeriv u p b = structureAt J (u p) (curveDeriv u p a)) :
    variation J u w p b (-a) = -structureAt J (u p) (variation J u w p a b) := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  set y := extChartAt 𝓘(ℝ, E) (u p) (u p) with hy
  set N := structureInChart J (u p) with hN
  have hN0 : N y = structureAt J (u p) := structureInChart_self _
  have hNd : HasFDerivAt N (fderiv ℝ N y) y :=
    ((contDiffAt_structureInChart hJ hx).differentiableAt (by simp)).hasFDerivAt
  have key (a b : E) : N y (fderiv ℝ N y a b) + fderiv ℝ N y a (N y b) = 0 := by
    have h1 := hNd.clm_apply (hNd.clm_apply (hasFDerivAt_const b y))
    have h2 := h1.unique ((hasFDerivAt_const (-b) y).congr_of_eventuallyEq (by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (u p)] with z hz
      exact structureInChart_structureInChart hJ hz b))
    simpa using congrArg (fun L : E →L[ℝ] E => L a) h2
  have hJJ (a : E) : N y (N y a) = -a :=
    structureInChart_structureInChart hJ ((extChartAt 𝓘(ℝ, E) (u p)).map_source hx) a
  have h3 := key (w p) (N y (curveDeriv u p a))
  rw [hJJ, map_neg] at h3
  simp only [variation, map_neg, map_add, hab, ← hN0, hJJ]
  linear_combination (norm := module) h3

/-- **The linearised equation is complex antilinear**. -/
theorem linearisedEquation_turn (hJ : IsAlmostComplexStructure J)
    (hu : ∀ v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u w p (turn v) = -structureAt J (u p) (linearisedEquation J u w p v) := by
  rw [linearisedEquation_apply, turn_turn]
  exact variation_neg hJ (hu v)

variable [BorderedRiemannSurface S]

/-- The linearised equation along a smooth field is smooth at the points near which the map is
holomorphic. -/
theorem contMDiffAt_linearisedEquation (hJ : IsAlmostComplexStructure J) (hw : IsSmoothAlong u w)
    {v : TangentBundle (𝓡∂ 2) S} (hu : ∀ᶠ p in 𝓝 v.1, ∀ b,
      curveDeriv u p (turn b) = structureAt J (u p) (curveDeriv u p b)) :
    ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, linearisedEquation J u w v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) v := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u v.1)
  obtain ⟨h1, h2⟩ := contMDiff_field_iff.1 hw v.1
  have h3 : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2) ∞ (fun v : TangentBundle (𝓡∂ 2) S => v.1) v :=
    Bundle.contMDiff_proj _ v
  have hc : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (fun q => extChartAt 𝓘(ℝ, E) (u v.1) (u q)) v.1 :=
    (contMDiffAt_extChartAt (n := ∞)).comp v.1 h1
  have hN := contDiffAt_structureInChart hJ hx
  refine contMDiffAt_field_iff.2 ⟨h1.comp v h3, ?_⟩
  have h4 := contMDiffAt_mfderiv h2
  have h5 := (contMDiffAt_mfderiv (v := ⟨v.1, turn v.2⟩) h2).comp v contMDiff_turn.contMDiffAt
  have h6 := (contMDiffAt_mfderiv (v := ⟨v.1, turn v.2⟩) hc).comp v contMDiff_turn.contMDiffAt
  have h7 := (hN.contMDiffAt.comp v.1 hc).comp v h3
  have h8 := ((hN.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp v.1 hc).comp v h3
  refine ((h4.add (h7.clm_apply h5)).add ((h8.clm_apply (h2.comp v h3)).clm_apply
    h6)).congr_of_eventuallyEq ?_
  filter_upwards [(h1.comp v h3).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u v.1)), h3.continuousAt.eventually hu]
    with z hz hz'
  exact tangentCoordChange_linearisedEquation hJ hw hz' hz z.2

/-- The linearised equation along a smooth field is smooth. -/
theorem contMDiff_linearisedEquation (hJ : IsAlmostComplexStructure J) (hw : IsSmoothAlong u w)
    (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v)) :
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, linearisedEquation J u w v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  fun _ => contMDiffAt_linearisedEquation hJ hw (.of_forall hu)

end BareCurves

end
