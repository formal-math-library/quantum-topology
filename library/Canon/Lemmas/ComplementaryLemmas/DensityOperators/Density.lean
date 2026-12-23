/-
Densities of a real analytic manifold, read in a chart.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Derivation
import Canon.Lemmas.Manifold.Divergence.Determinant

/-!
# Densities in a chart

On an open set in the domain of a chart, a density is its coefficient in the chart, a real analytic
function.
-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]

/-- The density at `y` of the chart at `p` with respect to the chart at `q`. -/
def jacobian (p q y : M) : ℝ := |(tangentCoordChange I p q y).det|

omit [FiniteDimensional ℝ E] in
/-- The change from a chart to itself has determinant one. -/
theorem det_self {p y : M} (hp : y ∈ (chartAt H p).source) :
    (tangentCoordChange I p p y).det = 1 := by
  have h : tangentCoordChange I p p y = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (by rwa [extChartAt_source])
  rw [h]
  exact LinearMap.det_id

omit [FiniteDimensional ℝ E] in
/-- The density of a chart with respect to itself is one. -/
theorem jacobian_self {p y : M} (hp : y ∈ (chartAt H p).source) : jacobian I p p y = 1 := by
  rw [jacobian, det_self I hp, abs_one]

omit [FiniteDimensional ℝ E] in
/-- The determinants of changes of charts multiply. -/
theorem det_mul_det {p q r y : M} (hp : y ∈ (chartAt H p).source) (hq : y ∈ (chartAt H q).source)
    (hr : y ∈ (chartAt H r).source) :
    (tangentCoordChange I q r y).det * (tangentCoordChange I p q y).det =
      (tangentCoordChange I p r y).det := by
  have h : (tangentCoordChange I p r y : E →ₗ[ℝ] E) =
      (tangentCoordChange I q r y : E →ₗ[ℝ] E) ∘ₗ (tangentCoordChange I p q y : E →ₗ[ℝ] E) :=
    LinearMap.ext fun v => (tangentCoordChange_comp ⟨⟨by rwa [extChartAt_source],
      by rwa [extChartAt_source]⟩, by rwa [extChartAt_source]⟩).symm
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det, h,
    LinearMap.det_comp]

omit [FiniteDimensional ℝ E] in
/-- The densities of charts multiply. -/
theorem jacobian_mul {p q r y : M} (hp : y ∈ (chartAt H p).source)
    (hq : y ∈ (chartAt H q).source) (hr : y ∈ (chartAt H r).source) :
    jacobian I q r y * jacobian I p q y = jacobian I p r y := by
  rw [jacobian, jacobian, jacobian, ← abs_mul, det_mul_det I hp hq hr]

omit [FiniteDimensional ℝ E] in
/-- The density of a chart with respect to another one does not vanish. -/
theorem jacobian_ne_zero {p q y : M} (hp : y ∈ (chartAt H p).source)
    (hq : y ∈ (chartAt H q).source) : jacobian I p q y ≠ 0 := fun h => by
  have := jacobian_mul I hp hq hp
  rw [h, mul_zero, jacobian_self I hp] at this
  exact zero_ne_one this

variable [I.Boundaryless]

/-- The determinant of a change of charts is an analytic function in the chart. -/
theorem exists_analyticAt_det {p q y : M} (hp : y ∈ (chartAt H p).source)
    (hq : y ∈ (chartAt H q).source) : ∃ g : E → ℝ, AnalyticAt ℝ g (extChartAt I p y) ∧
      ∀ x, (tangentCoordChange I p q x).det = g (extChartAt I p x) := by
  have hyp : y ∈ (extChartAt I p).source := by rwa [extChartAt_source]
  have hyq : y ∈ (extChartAt I q).source := by rwa [extChartAt_source]
  have hτ := (contDiffWithinAt_ext_coord_change (I := I) (n := ω) q p (y := extChartAt I p y) (by
    rw [PartialEquiv.trans_source'', PartialEquiv.symm_symm, PartialEquiv.symm_target]
    exact mem_image_of_mem _ ⟨hyp, hyq⟩))
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at hτ
  let b := finBasis ℝ E
  refine ⟨fun z => b.det fun j => fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z (b j), ?_, ?_⟩
  · refine (Manifold.contDiffAt_basis_det (fun j => ?_) b).analyticAt
    exact (((ContinuousLinearMap.apply ℝ E (b j)).analyticAt _).comp
      hτ.analyticAt.fderiv).contDiffAt
  · intro x
    rw [tangentCoordChange_def, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
      ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    change _ = b.det _
    rw [b.det_apply]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    rfl

/-- The density of one chart with respect to another one is an analytic function in the chart. -/
theorem exists_analyticAt_jacobian {p q y : M} (hp : y ∈ (chartAt H p).source)
    (hq : y ∈ (chartAt H q).source) : ∃ g : E → ℝ, AnalyticAt ℝ g (extChartAt I p y) ∧
      ∀ᶠ x in 𝓝 y, jacobian I p q x = g (extChartAt I p x) := by
  obtain ⟨g, hg, h⟩ := exists_analyticAt_det I hp hq
  have h0 : g (extChartAt I p y) ≠ 0 := fun h0 => jacobian_ne_zero I hp hq (by
    rw [jacobian, h, h0, abs_zero])
  have hc : ContinuousAt (fun x => g (extChartAt I p x)) y :=
    hg.continuousAt.comp (continuousAt_extChartAt' (by rwa [extChartAt_source]))
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · exact ⟨fun z => -g z, hg.neg, by
      filter_upwards [hc.eventually (gt_mem_nhds h0)] with x hx
      rw [jacobian, h, abs_of_neg hx]⟩
  · exact ⟨g, hg, by
      filter_upwards [hc.eventually (lt_mem_nhds h0)] with x hx
      rw [jacobian, h, abs_of_pos hx]⟩

/-- A function that is near every point an analytic function in the chart is real analytic. -/
theorem mem_of_eventually {p : M} {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    {f : V → ℂ} (hf : ∀ y : V, ∃ g : E → ℂ, AnalyticAt ℝ g (extChartAt I p y.1) ∧
      ∀ᶠ x in 𝓝 y.1, ∀ hx : x ∈ V, f ⟨x, hx⟩ = g (extChartAt I p x)) :
    f ∈ realAnalyticSubalgebra I M V := by
  have h : f = fun y : V => chartRep I p f (extChartAt I p y.1) :=
    funext fun y => (chartRep_extChartAt I f y (hV y.2)).symm
  rw [h]
  refine mem_of_analyticAt I hV fun y hy => ?_
  obtain ⟨g, hg, he⟩ := hf ⟨y, hy⟩
  refine hg.congr ?_
  have hys : y ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hV hy
  have hc := (continuousAt_extChartAt_symm'' ((extChartAt I p).map_source hys)).tendsto
  rw [(extChartAt I p).left_inv hys] at hc
  filter_upwards [eventually_symm_mem I hy (hV hy), hc.eventually he,
    (isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hys)] with z hz hgz hzt
  rw [chartRep, dif_pos hz, hgz hz, (extChartAt I p).right_inv hzt]

/-- The coefficient of a density in the chart at `p` is a real analytic function. -/
theorem mul_jacobian_mem (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (s : densitySections I M V) :
    (fun y : V => s.1 y * (jacobian I p y.1 y.1 : ℂ)) ∈ realAnalyticSubalgebra I M V := by
  refine mem_of_eventually I hV fun y => ?_
  have hys := mem_chart_source H y.1
  have hyp : y.1 ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hV y.2
  obtain ⟨g, hg, h⟩ := s.2 y
  obtain ⟨j, hj, h'⟩ := exists_analyticAt_jacobian I (hV y.2) hys
  have hτ := (contDiffWithinAt_ext_coord_change (I := I) (n := ω) y.1 p
    (y := extChartAt I p y.1) (by
      rw [PartialEquiv.trans_source'', PartialEquiv.symm_symm, PartialEquiv.symm_target]
      exact mem_image_of_mem _ ⟨hyp, mem_extChartAt_source y.1⟩))
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at hτ
  have hz : (extChartAt I y.1 ∘ (extChartAt I p).symm) (extChartAt I p y.1) =
      extChartAt I y.1 y.1 := by
    rw [Function.comp_apply, (extChartAt I p).left_inv hyp]
  refine ⟨fun z => g ((extChartAt I y.1 ∘ (extChartAt I p).symm) z) * (j z : ℂ),
    ((hz ▸ hg).comp hτ.analyticAt).mul ((Complex.ofRealCLM.analyticAt _).comp hj), ?_⟩
  filter_upwards [h, h', (chartAt H y.1).open_source.mem_nhds hys, V.isOpen.mem_nhds y.2]
    with x hx hx' hxy hxV hxV'
  have hxp : x ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hV hxV
  have h1 := jacobian_mul I (hV hxV) hxy (mem_chart_source H x)
  change s.1 ⟨x, hxV'⟩ * ((jacobian I p x x : ℝ) : ℂ) = _
  rw [← h1, ← hx', Function.comp_apply, (extChartAt I p).left_inv hxp, ← hx hxV']
  push_cast
  rw [jacobian, mul_assoc]

/-- The density with a given coefficient in the chart at `p`. -/
theorem mul_jacobian_mem_density (p : M) {V : Opens M}
    (hV : (V : Set M) ⊆ (chartAt H p).source) (a : realAnalyticSubalgebra I M V) :
    (fun y : V => a.1 y * (jacobian I y.1 p y.1 : ℂ)) ∈ densitySections I M V := by
  intro y
  have hys := mem_chart_source H y.1
  obtain ⟨j, hj, h'⟩ := exists_analyticAt_jacobian I hys (hV y.2)
  refine ⟨fun z => chartRep I y.1 a.1 z * (j z : ℂ),
    (analyticAt_chartRep I a y.2 hys).mul ((Complex.ofRealCLM.analyticAt _).comp hj), ?_⟩
  filter_upwards [h', (chartAt H y.1).open_source.mem_nhds hys] with x hx' hxy hxV
  have h1 := jacobian_mul I hxy (mem_chart_source H x) (hV hxV)
  change a.1 ⟨x, hxV⟩ * ((jacobian I x p x : ℝ) : ℂ) * ((jacobian I y.1 x x : ℝ) : ℂ) = _
  rw [chartRep_extChartAt I a.1 ⟨x, hxV⟩ hxy, ← hx', ← h1, mul_assoc]
  push_cast
  rfl

/-- **A density is its coefficient in a chart**: the densities on an open set in the domain of the
chart at `p` are the real analytic functions. -/
def chartCoeff (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source) :
    densitySections I M V ≃ₗ[realAnalyticSubalgebra I M V] realAnalyticSubalgebra I M V where
  toFun s := ⟨_, mul_jacobian_mem I p hV s⟩
  invFun a := ⟨_, mul_jacobian_mem_density I p hV a⟩
  map_add' s t := Subtype.ext (funext fun y => add_mul (s.1 y) (t.1 y) _)
  map_smul' a s := Subtype.ext (funext fun y => mul_assoc (a.1 y) (s.1 y) _)
  left_inv s := Subtype.ext (funext fun y => by
    change s.1 y * ((jacobian I p y.1 y.1 : ℝ) : ℂ) * ((jacobian I y.1 p y.1 : ℝ) : ℂ) = s.1 y
    rw [mul_assoc, ← Complex.ofReal_mul, jacobian_mul I (mem_chart_source H y.1) (hV y.2)
      (mem_chart_source H y.1), jacobian_self I (mem_chart_source H y.1), Complex.ofReal_one,
      mul_one])
  right_inv a := Subtype.ext (funext fun y => by
    change a.1 y * ((jacobian I y.1 p y.1 : ℝ) : ℂ) * ((jacobian I p y.1 y.1 : ℝ) : ℂ) = a.1 y
    rw [mul_assoc, ← Complex.ofReal_mul, jacobian_mul I (hV y.2) (mem_chart_source H y.1)
      (hV y.2), jacobian_self I (hV y.2), Complex.ofReal_one, mul_one])

/-- The values of the coefficient of a density. -/
@[simp]
theorem chartCoeff_apply (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (s : densitySections I M V) (y : V) :
    (chartCoeff I p hV s).1 y = s.1 y * (jacobian I p y.1 y.1 : ℂ) :=
  rfl

end ComplementaryLemmas.DensityOperators
