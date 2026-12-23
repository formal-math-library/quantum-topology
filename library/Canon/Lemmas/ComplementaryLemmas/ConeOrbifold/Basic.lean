/-
Orbifolds of cone angle π from a metric and from charts along the singular surface.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Gauge
import Canon.Lemmas.ComplementaryLemmas.Manifold.ConeAnglePi
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The orbifold of a metric of cone angle `π`

A metric of cone angle `π` along a closed surface `S` of a four-manifold makes it an orbifold as
soon as there are orbifold charts along `S` in which the metric is smooth: the charts off `S` are
those of the manifold.

## Main definitions and results

* `ComplementaryLemmas.ConeCharts X S`: orbifold charts around the points of `S`.
* `ComplementaryLemmas.ConeCharts.map`: such charts carried along an open embedding.
* `ComplementaryLemmas.ConeCharts.exists_orbifold`: with a metric they give an orbifold.
-/

open Set Filter Topology Function Module Bundle Manifold InstantonFloer
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- Orbifold charts of cone angle `π` around the points of `S`, with their metrics. -/
structure ConeCharts (X : Type) [TopologicalSpace X] (S : Set X) where
  /-- The chart with centre `x`. -/
  chart : S → ℂ × ℂ → X
  continuous_chart : ∀ x, Continuous (chart x)
  isOpenMap_chart : ∀ x, IsOpenMap (chart x)
  chart_zero : ∀ x, chart x 0 = x
  chart_eq_iff : ∀ x q q', chart x q = chart x q' ↔ q.1 = q'.1 ∧ q.2 ^ 2 = q'.2 ^ 2
  chart_mem_iff : ∀ x q, chart x q ∈ S ↔ q.2 = 0
  /-- The metric on the chart with centre `x`. -/
  metric : S → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ
  contDiff_metric : ∀ x, ContDiff ℝ ∞ (metric x)
  metric_symm : ∀ x q v w, metric x q v w = metric x q w v
  metric_pos : ∀ x q v, v ≠ 0 → 0 < metric x q v v
  metric_invariant : ∀ x q v w,
    metric x (q.1, -q.2) (v.1, -v.2) (w.1, -w.2) = metric x q v w
  exists_transition : ∀ x y q q', chart x q = chart y q' → ∃ U ∈ nhds q,
    ∃ φ : ℂ × ℂ → ℂ × ℂ, ∃ φ' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, φ q = q' ∧ ContDiffOn ℝ ∞ φ U ∧
      ∀ r ∈ U, chart y (φ r) = chart x r ∧ HasFDerivAt φ (φ' r) r ∧
        ∀ v w, metric y (φ r) (φ' r v) (φ' r w) = metric x r v w

/-- Orbifold charts carried along an open embedding `e` whose image contains the surface.  The map
`f` undoes `e` on the surface. -/
def ConeCharts.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {T : Set Y}
    (K : ConeCharts Y T) {e : Y → X} (he : IsOpenEmbedding e) (f : X → Y) (S : Set X)
    (hS : ∀ y, e y ∈ S ↔ y ∈ T) (hf : ∀ x ∈ S, e (f x) = x) : ConeCharts X S where
  chart x q := e (K.chart ⟨f x, (hS _).1 ((hf x x.2).symm ▸ x.2)⟩ q)
  continuous_chart _ := he.continuous.comp (K.continuous_chart _)
  isOpenMap_chart _ := he.isOpenMap.comp (K.isOpenMap_chart _)
  chart_zero x := by rw [K.chart_zero]; exact hf x x.2
  chart_eq_iff x q q' := he.injective.eq_iff.trans (K.chart_eq_iff _ q q')
  chart_mem_iff x q := (hS _).trans (K.chart_mem_iff _ q)
  metric x := K.metric ⟨f x, (hS _).1 ((hf x x.2).symm ▸ x.2)⟩
  contDiff_metric _ := K.contDiff_metric _
  metric_symm _ := K.metric_symm _
  metric_pos _ := K.metric_pos _
  metric_invariant _ := K.metric_invariant _
  exists_transition x y q q' h := by
    obtain ⟨U, hU, φ, φ', h0, hφ, hr⟩ := K.exists_transition _ _ q q' (he.injective h)
    exact ⟨U, hU, φ, φ', h0, hφ, fun r hrU => ⟨congrArg e (hr r hrU).1, (hr r hrU).2⟩⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {S : Set W}

/-- The differential of a map from `ℂ × ℂ`, as a map of the model spaces. -/
private abbrev diff (I : ModelWithCorners ℝ E H) (a : ℂ × ℂ → W) (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] E :=
  mfderiv 𝓘(ℝ, ℂ × ℂ) I a q

/-- **Changes of coordinates.**  A smooth map `a` factors locally through a local diffeomorphism
`b`, and the factor carries the pull-back of a field of forms along `b` to that along `a`. -/
theorem exists_coordChange {a b : ℂ × ℂ → W} {q q' : ℂ × ℂ} (h : a q = b q')
    (ha : ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ a) (hb : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ b q')
    {O : Set (ℂ × ℂ)} (hO : O ∈ 𝓝 q') :
    ∃ U ∈ 𝓝 q, ∃ φ : ℂ × ℂ → ℂ × ℂ, ∃ φ' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      φ q = q' ∧ ContDiffOn ℝ ∞ φ U ∧ ∀ r ∈ U, φ r ∈ O ∧ b (φ r) = a r ∧ HasFDerivAt φ (φ' r) r ∧
        ∀ (g : ∀ x : W, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : ℂ × ℂ),
          pullbackForms 𝓘(ℝ, ℂ × ℂ) I g b (φ r) (φ' r v) (φ' r w) =
            pullbackForms 𝓘(ℝ, ℂ × ℂ) I g a r v w := by
  obtain ⟨Φ, hq', hΦ⟩ := hb
  obtain ⟨O', hO'O, hO', hqO'⟩ := mem_nhds_iff.1 hO
  have hmem : a q ∈ Φ.target := by rw [h, hΦ hq']; exact Φ.map_source hq'
  set φ : ℂ × ℂ → ℂ × ℂ := Φ.symm ∘ a
  have hφq : φ q = q' := by
    show Φ.symm (a q) = q'
    rw [h, hΦ hq']
    exact Φ.toPartialEquiv.left_inv hq'
  have hV : IsOpen (a ⁻¹' Φ.target) := Φ.open_target.preimage ha.continuous
  have hφ : ContDiffOn ℝ ∞ φ (a ⁻¹' Φ.target) :=
    (Φ.contMDiffOn_invFun.comp ha.contMDiffOn fun r hr => hr).contDiffOn
  have hU : IsOpen (a ⁻¹' Φ.target ∩ φ ⁻¹' O') := hφ.continuousOn.isOpen_inter_preimage hV hO'
  refine ⟨_, hU.mem_nhds ⟨hmem, show φ q ∈ O' from hφq ▸ hqO'⟩, φ, fderiv ℝ φ, hφq,
    hφ.mono inter_subset_left, fun r hr => ?_⟩
  have hsrc : φ r ∈ Φ.source := Φ.toPartialEquiv.map_target hr.1
  have heq : b (φ r) = a r := by
    rw [hΦ hsrc]
    exact Φ.toPartialEquiv.right_inv hr.1
  have hd : DifferentiableAt ℝ φ r := (hφ.contDiffAt (hV.mem_nhds hr.1)).differentiableAt (by simp)
  refine ⟨hO'O hr.2, heq, hd.hasFDerivAt, fun g v w => ?_⟩
  have hbd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) I b (φ r) :=
    ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hsrc)).congr_of_eventuallyEq
      (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hsrc))).mdifferentiableAt (by simp)
  have hnear : (b ∘ φ) =ᶠ[𝓝 r] a := by
    filter_upwards [hV.mem_nhds hr.1] with s hs
    show b (φ s) = a s
    exact (hΦ (Φ.toPartialEquiv.map_target hs)).trans (Φ.toPartialEquiv.right_inv hs)
  have key : ∀ u : ℂ × ℂ, diff I b (φ r) (fderiv ℝ φ r u) = diff I a r u := fun u => by
    have h1 := mfderiv_comp_apply r hbd hd.mdifferentiableAt u
    rw [hnear.mfderiv_eq, mfderiv_eq_fderiv] at h1
    exact h1.symm
  have hg : ∀ (y y' : W) (_ : y = y') (s t : E), (g y s t : ℝ) = g y' s t := by
    rintro y _ rfl s t
    rfl
  show (g (b (φ r)) (diff I b (φ r) (fderiv ℝ φ r v)) (diff I b (φ r) (fderiv ℝ φ r w)) : ℝ) =
    g (a r) (diff I a r v) (diff I a r w)
  rw [key, key]
  exact hg _ _ heq _ _

/-- Every point of an open subset of a four-manifold is the centre of a smooth open embedding of
`ℂ × ℂ` into the subset. -/
theorem exists_chart_mem [IsManifold I ∞ W] [I.Boundaryless] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 4) {O : Set W} (hO : IsOpen O) {x : W} (hx : x ∈ O) :
    ∃ b : ℂ × ℂ → W, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ b ∧ Injective b ∧ b 0 = x ∧
      ∀ q, b q ∈ O := by
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] E :=
    .ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  let K : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    .ofFinrankEq (by rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex])
  have hV : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  have hc : L (L.symm (extChartAt I x x)) ∈
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O := by
    rw [L.apply_symm_apply]
    exact ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.preimage L.continuous) _ hc
  let φ := OpenPartialHomeomorph.univBall (L.symm (extChartAt I x x)) r
  have hφt : ∀ u, φ u ∈ Metric.ball (L.symm (extChartAt I x x)) r := fun u => by
    have := φ.map_source (x := u) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  have hm := fun q => hball (hφt (K q))
  refine ⟨fun q => (extChartAt I x).symm (L (φ (K q))), fun q => ?_, fun p q h => ?_, ?_,
    fun q => (hm q).2⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ K q :=
      K.toDiffeomorph.isLocalDiffeomorph q
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ∞ φ (K q) :=
      (Manifold.partialDiffeomorphUnivBall _ hr).isLocalDiffeomorphAt _ _ ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ L (φ (K q)) :=
      L.toDiffeomorph.isLocalDiffeomorph _
    have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (L (φ (K q))) :=
      ⟨{ toPartialEquiv := (extChartAt I x).symm
         open_source := isOpen_extChartAt_target x
         open_target := isOpen_extChartAt_source x
         contMDiffOn_toFun := contMDiffOn_extChartAt_symm x
         contMDiffOn_invFun := by
          rw [PartialEquiv.symm_target, extChartAt_source]
          exact contMDiffOn_extChartAt },
        (hm q).1, fun _ _ => rfl⟩
    exact ((h1.comp _ _ h2).comp _ _ h3).comp _ _ h4
  · exact K.injective (φ.injOn (by simp [φ]) (by simp [φ])
      (L.injective ((extChartAt I x).symm.injOn (hm p).1 (hm q).1 h)))
  · show (extChartAt I x).symm (L (φ (K 0))) = x
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, L.apply_symm_apply, extChartAt_to_inv]

set_option backward.isDefEq.respectTransparency false in
/-- A smooth map into the part where a field of forms is smooth pulls it back to a smooth family of
forms. -/
theorem contDiff_pullbackForms [IsManifold I ∞ W] {O : Set W}
    {g : ∀ x : W, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : W => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : W => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g x)) O)
    {b : ℂ × ℂ → W} (hb : ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ b) (hbO : ∀ q, b q ∈ O) :
    ContDiff ℝ ∞ (pullbackForms 𝓘(ℝ, ℂ × ℂ) I g b) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have h := contMDiffWithinAt_pullbackForms (s := univ) (hg _ (hbO q)) hb.contMDiffAt
    fun r _ => hbO r
  rw [contMDiffWithinAt_section] at h
  have : (fun x => (trivializationAt (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)
      (fun x : ℂ × ℂ => TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] ℝ) q
        ⟨x, (pullbackForms 𝓘(ℝ, ℂ × ℂ) I g b x :)⟩).2) = pullbackForms 𝓘(ℝ, ℂ × ℂ) I g b := by
    funext x
    ext v w <;> simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [this, contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_univ] at h
  exact h

/-- **The orbifold of a metric.**  Orbifold charts along a closed surface `S` of a four-manifold
and a metric off `S` that they pull back to the forms of the charts are part of an orbifold of cone
angle `π` along `S`, all of whose charts pull back the metric. -/
theorem ConeCharts.exists_orbifold [IsManifold I ∞ W] [I.Boundaryless] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 4) (hS : IsClosed S)
    {g : ∀ x : W, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : IsConeAnglePiMetric 2 I S g) (K : ConeCharts W S)
    (hK : ∀ x, ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ (K.chart x))
    (hKg : ∀ x q, q.2 ≠ 0 → K.metric x q = pullbackForms 𝓘(ℝ, ℂ × ℂ) I g (K.chart x) q) :
    ∃ O : ConeAngleOrbifold W S, (∀ x, ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ (O.chart x)) ∧
      (∀ x q, q.2 ≠ 0 → O.metric x q = pullbackForms 𝓘(ℝ, ℂ × ℂ) I g (O.chart x) q) ∧
      ∀ x : S, O.chart x = K.chart x ∧ O.metric x = K.metric x := by
  classical
  have hb := fun x : (Sᶜ : Set W) => exists_chart_mem (I := I) hE hS.isOpen_compl x.2
  choose b hbl hbi hb0 hbS using hb
  have hint : ∀ x : W, x ∈ I.interior W := fun x => by rw [I.interior_eq_univ]; trivial
  set A : W → ℂ × ℂ → W := fun x => if h : x ∈ S then K.chart ⟨x, h⟩ else b ⟨x, h⟩
  set G : W → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ := fun x =>
    if h : x ∈ S then K.metric ⟨x, h⟩ else pullbackForms 𝓘(ℝ, ℂ × ℂ) I g (b ⟨x, h⟩)
  have hA1 : ∀ x (h : x ∈ S), A x = K.chart ⟨x, h⟩ := fun x h => dif_pos h
  have hA0 : ∀ x (h : x ∉ S), A x = b ⟨x, h⟩ := fun x h => dif_neg h
  have hG1 : ∀ x (h : x ∈ S), G x = K.metric ⟨x, h⟩ := fun x h => dif_pos h
  have hG0 : ∀ x (h : x ∉ S), G x = pullbackForms 𝓘(ℝ, ℂ × ℂ) I g (b ⟨x, h⟩) := fun x h => dif_neg h
  have hAs : ∀ x, ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ (A x) := fun x => by
    by_cases h : x ∈ S
    · rw [hA1 x h]; exact hK _
    · rw [hA0 x h]; exact (hbl _).contMDiff
  have hGA : ∀ x q, A x q ∉ S → G x q = pullbackForms 𝓘(ℝ, ℂ × ℂ) I g (A x) q := fun x q hq => by
    by_cases h : x ∈ S
    · rw [hA1 x h] at hq ⊢
      rw [hG1 x h]
      exact hKg _ q fun h0 => hq ((K.chart_mem_iff _ q).2 h0)
    · rw [hA0 x h, hG0 x h]
  have hpos : ∀ x q v, v ≠ 0 → 0 < G x q v v := fun x q v hv => by
    by_cases h : x ∈ S
    · rw [hG1 x h]; exact K.metric_pos _ q v hv
    · rw [hG0 x h]
      refine hg.pos _ ⟨hint _, hbS ⟨x, h⟩ q⟩ _ fun h0 => hv ?_
      exact ((hbl ⟨x, h⟩ q).mfderivToContinuousLinearEquiv (by simp)).injective
        (h0.trans (map_zero _).symm)
  -- away from the surface every chart is a local diffeomorphism
  have hAl : ∀ x q, A x q ∉ S → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ (A x) q := fun x q hq => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => (hAs x).contMDiffAt) ?_
    have hinj : Injective (diff I (A x) q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra h0
      have h := hpos x q v h0
      rw [hGA x q hq] at h
      refine h.ne' ?_
      show (g (A x q) (diff I (A x) q v) (diff I (A x) q v) : ℝ) = 0
      rw [hv]
      exact map_zero _
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (diff I (A x) q).toLinearMap) (by
        rw [hE, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩
  have hmem : ∀ x ∈ S, ∀ q, A x q ∈ S ↔ q.2 = 0 := fun x h q => by
    rw [hA1 x h]; exact K.chart_mem_iff _ q
  refine ⟨{
    chart := A
    continuous_chart := fun x => (hAs x).continuous
    isOpenMap_chart := fun x => by
      by_cases h : x ∈ S
      · rw [hA1 x h]; exact K.isOpenMap_chart _
      · rw [hA0 x h]; exact (hbl _).isOpenMap
    chart_zero := fun x => by
      by_cases h : x ∈ S
      · rw [hA1 x h]; exact K.chart_zero _
      · rw [hA0 x h]; exact hb0 _
    injective_chart := fun x h => by rw [hA0 x h]; exact hbi _
    chart_notMem := fun x h => by rw [hA0 x h]; exact hbS _
    chart_eq_iff := fun x h => by rw [hA1 x h]; exact K.chart_eq_iff _
    chart_mem_iff := hmem
    metric := G
    contDiff_metric := fun x => by
      by_cases h : x ∈ S
      · rw [hG1 x h]; exact K.contDiff_metric _
      · rw [hG0 x h]
        exact contDiff_pullbackForms hg.contMDiffOn (hbl _).contMDiff fun q => ⟨hint _, hbS _ q⟩
    metric_symm := fun x q v w => by
      by_cases h : x ∈ S
      · rw [hG1 x h]; exact K.metric_symm _ q v w
      · rw [hG0 x h]; exact hg.symm _ ⟨hint _, hbS _ q⟩ _ _
    metric_pos := hpos
    metric_invariant := fun x h => by rw [hG1 x h]; exact K.metric_invariant _
    exists_transition := fun x y q q' e => ?_ }, hAs, fun x q hq => ?_, fun x =>
      ⟨hA1 x x.2, hG1 x x.2⟩⟩
  · by_cases hxy : x ∈ S ∧ y ∈ S
    · obtain ⟨h, h'⟩ := hxy
      rw [hA1 x h, hA1 y h'] at e ⊢
      rw [hG1 x h, hG1 y h']
      exact K.exists_transition _ _ q q' e
    · -- one of the charts misses the surface, so both points lie off it
      have hq : A y q' ∉ S := fun hm => by
        rcases not_and_or.1 hxy with h | h
        · rw [← e, hA0 x h] at hm; exact hbS _ _ hm
        · rw [hA0 y h] at hm; exact hbS _ _ hm
      obtain ⟨U, hU, φ, φ', h0, hφ, hr⟩ := exists_coordChange e (hAs x) (hAl y q' hq)
        ((hS.isOpen_compl.preimage (hAs y).continuous).mem_nhds hq)
      refine ⟨U, hU, φ, φ', h0, hφ, fun r hrU => ⟨(hr r hrU).2.1, (hr r hrU).2.2.1, fun v w => ?_⟩⟩
      rw [hGA y _ (hr r hrU).1, hGA x r ((hr r hrU).2.1 ▸ (hr r hrU).1)]
      exact (hr r hrU).2.2.2 g v w
  · refine hGA x q fun hm => hq ?_
    by_cases h : x ∈ S
    · exact (hmem x h q).1 hm
    · rw [hA0 x h] at hm; exact absurd hm (hbS _ q)

end ComplementaryLemmas
