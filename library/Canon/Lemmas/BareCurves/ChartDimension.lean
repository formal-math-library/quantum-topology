/-
The number of coordinates of a chart of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.Linear.EndoFields
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.NormalPlanes
import Canon.Lemmas.BareCurves.Linear.Rigid
import Canon.Lemmas.BareCurves.Linear.Velocity
import Canon.Lemmas.BareCurves.Neck.Times
import Canon.Lemmas.BareCurves.Persistence.SurfaceForms

/-!
# The dimension of a chart

A chart of holomorphic curves has as many coordinates as their equation has parameters.  The number
is read off at one immersed curve: there the index of the normal operator is zero.

## Main results

* `BareCurves.IsSmoothFamily.contMDiffAt_fderiv`: the derivatives of the structures by the
  parameters.
* `BareCurves.IsChart.field_mem`: tangent vectors of a chart solve the linearised equation.
* `BareCurves.IsChart.existsUnique_field`: all solutions are tangent vectors of the chart.
* `BareCurves.IsChart.finrank_eq`: **the dimension of a chart**.
-/

open Filter Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The kernel of an onto map that continues an operator of index zero by parameters has the
dimension of the parameters. -/
private theorem finrank_ker_coprod {P U T : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    (g : P →ₗ[ℝ] T) (N : U →ₗ[ℝ] T) [FiniteDimensional ℝ N.ker] (h : N.index = 0)
    (hs : ∀ f, ∃ c w, g c + N w = f) : finrank ℝ (g.coprod N).ker = finrank ℝ P := by
  let φ : (g.coprod N).ker →ₗ[ℝ] P := .fst ℝ P U ∘ₗ (g.coprod N).ker.subtype
  let q := N.range.mkQ ∘ₗ g
  have h1 : Function.Surjective q := fun f => by
    obtain ⟨f, rfl⟩ := N.range.mkQ_surjective f
    obtain ⟨c, w, rfl⟩ := hs f
    exact ⟨c, (Submodule.Quotient.eq _).2 ⟨-w, by simp⟩⟩
  have h2 : φ.range = q.ker := by
    ext c
    refine ⟨?_, fun hc => ?_⟩
    · rintro ⟨⟨⟨c, w⟩, hw⟩, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨-w, by
        rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
        exact hw⟩
    · obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
      exact ⟨⟨(c, -w), by simp [hw]⟩, rfl⟩
  let e : N.ker ≃ₗ[ℝ] φ.ker := .ofBijective
    (((LinearMap.inr ℝ P U ∘ₗ N.ker.subtype).codRestrict (g.coprod N).ker fun w => by
      simp).codRestrict φ.ker fun w => rfl)
    ⟨fun w w' hw => Subtype.ext (congrArg (fun x => x.1.1.2) hw), fun w =>
      ⟨⟨w.1.1.2, by
        have h3 := w.1.2
        rw [LinearMap.mem_ker, LinearMap.coprod_apply, show w.1.1.1 = 0 from w.2, map_zero,
          zero_add] at h3
        exact h3⟩, Subtype.ext (Subtype.ext (Prod.ext w.2.symm rfl))⟩⟩
  have : FiniteDimensional ℝ φ.ker := Module.Finite.equiv e
  have : FiniteDimensional ℝ ((g.coprod N).ker ⧸ φ.ker) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  have : FiniteDimensional ℝ (g.coprod N).ker := .of_submodule_quotient φ.ker
  have h3 := φ.finrank_range_add_finrank_ker
  have h4 := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 h1, finrank_top] at h4
  rw [LinearMap.index_eq_finrank_sub] at h
  rw [h2, ← e.finrank_eq] at h3
  omega

section Parameters

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The structures of a smooth family at a point, in a chart. -/
theorem IsSmoothFamily.contDiffAt_structureInChart {J' : P → EndoField E X} {e₀ : P}
    (hJ : IsSmoothFamily J' e₀) (x : X) : ContDiffAt ℝ ∞
      (fun q : P × E => structureInChart (J' q.1) x q.2) (e₀, extChartAt 𝓘(ℝ, E) x x) := by
  obtain ⟨O, hO, -, h⟩ := hJ
  exact contDiffAt_structureInChart_family (h.contMDiffAt (prod_mem_nhds hO univ_mem))

/-- The structures of a smooth family at a point are differentiable. -/
theorem IsSmoothFamily.differentiableAt_structureAt {J' : P → EndoField E X} {e₀ : P}
    (hJ : IsSmoothFamily J' e₀) (x : X) :
    DifferentiableAt ℝ (fun e => structureAt (J' e) x) e₀ := by
  have h1 := ((hJ.contDiffAt_structureInChart x).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp e₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) e₀ (extChartAt 𝓘(ℝ, E) x x))
  exact h2.differentiableAt.congr_of_eventuallyEq
    (.of_forall fun e => (structureInChart_self (J := J' e) x).symm)

/-- The derivatives of almost complex structures are antilinear. -/
theorem IsSmoothFamily.fderiv_structureAt_apply {J' : P → EndoField E X} {e₀ : P}
    (hJ : IsSmoothFamily J' e₀) (x : X) (c : P) (w : E) :
    fderiv ℝ (fun e => structureAt (J' e) x) e₀ c (structureAt (J' e₀) x w) =
      -structureAt (J' e₀) x (fderiv ℝ (fun e => structureAt (J' e) x) e₀ c w) := by
  have h1 := (hJ.differentiableAt_structureAt x).hasFDerivAt
  obtain ⟨O, hO, h, -⟩ := hJ
  have h2 : (fun e => (structureAt (J' e) x).comp (structureAt (J' e) x)) =ᶠ[𝓝 e₀]
      fun _ => -ContinuousLinearMap.id ℝ E := by
    filter_upwards [hO] with e he
    exact (h e he).comp_self x
  have h3 := (h1.clm_comp h1).unique ((hasFDerivAt_const _ e₀).congr_of_eventuallyEq h2)
  have h4 := congrArg (fun L : P →L[ℝ] E →L[ℝ] E => L c w) h3
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa using h4

/-- The derivatives of the structures of a smooth family by the parameters are smooth. -/
theorem IsSmoothFamily.contMDiffAt_fderiv {J' : P → EndoField E X} {F H N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {K : ModelWithCorners ℝ F H}
    [TopologicalSpace N] [ChartedSpace H N] {g : N → P} {φ : N → X} {w : N → E} {n : N}
    (hJ : IsSmoothFamily J' (g n)) (c : P) (hg : ContMDiffAt K 𝓘(ℝ, P) ∞ g n)
    (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨φ q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) n) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨φ q, fderiv ℝ (fun e => structureAt (J' e) (φ q)) (g q) c (w q)⟩ :
        TangentBundle 𝓘(ℝ, E) X)) n := by
  obtain ⟨hφ, hw⟩ := contMDiffAt_field_iff.1 hw
  refine contMDiffAt_field_iff.2 ⟨hφ, ?_⟩
  let M (q : P × E) : E →L[ℝ] E := structureInChart (J' q.1) (φ n) q.2
  have hM : ContDiffAt ℝ ∞ M (g n, extChartAt 𝓘(ℝ, E) (φ n) (φ n)) :=
    hJ.contDiffAt_structureInChart (φ n)
  have hf : ContMDiffAt K 𝓘(ℝ, P × E) ∞ (fun q => (g q, extChartAt 𝓘(ℝ, E) (φ n) (φ q))) n :=
    hg.prodMk_space (contMDiffAt_extChartAt.comp n hφ)
  have h1 : ContMDiffAt K 𝓘(ℝ, E) ∞ (fun q =>
      fderiv ℝ M (g q, extChartAt 𝓘(ℝ, E) (φ n) (φ q)) (c, 0)
        (tangentCoordChange 𝓘(ℝ, E) (φ q) (φ n) (φ q) (w q))) n :=
    (((hM.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp n hf).clm_apply
      contMDiffAt_const).clm_apply hw
  refine h1.congr_of_eventuallyEq ?_
  have hJ' : ∀ᶠ e in 𝓝 (g n), IsSmoothFamily J' e := by
    obtain ⟨O, hO, h2, h3⟩ := hJ
    filter_upwards [eventually_mem_nhds_iff.2 hO] with e he using ⟨O, he, h2, h3⟩
  filter_upwards [hg.continuousAt.eventually hJ',
    hφ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (φ n)),
    hf.continuousAt.eventually (((hM.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun q hq => hq.differentiableAt (by simp))] with q h2 h3 h4
  let T : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (φ q) (φ n) (φ q)
  have h5 : HasFDerivAt (fun e => (T.comp (structureAt (J' e) (φ q)))) _ (g q) :=
    (hasFDerivAt_const T (g q)).clm_comp (h2.differentiableAt_structureAt (φ q)).hasFDerivAt
  have h6 := (h4.hasFDerivAt.comp (g q) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (g q)
    (extChartAt 𝓘(ℝ, E) (φ n) (φ q)))).clm_comp (hasFDerivAt_const T (g q))
  have h7 (e : P) : T.comp (structureAt (J' e) (φ q)) =
      (M (e, extChartAt 𝓘(ℝ, E) (φ n) (φ q))).comp T :=
    ContinuousLinearMap.ext fun v => by
      refine Eq.trans ?_ (structureInChart_tangentCoordChange (J := J' e)
        (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ q)) h3 v).symm
      exact congrArg (fun L : E →L[ℝ] E => T (L v)) (structureInChart_self (φ q)).symm
  have h8 := congrArg (fun L : P →L[ℝ] E →L[ℝ] E => L c (w q))
    (h5.unique (h6.congr_of_eventuallyEq (.of_forall h7)))
  rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, add_zero, zero_add] at h8
  exact h8

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J' : P → S → EndoField E X} {e₀ : P} {u : S → X}

/-- The derivatives of the structures of the sheets by the parameters are smooth along the curve. -/
theorem IsSheetFamily.isSmoothAlong (hJ : IsSheetFamily J' e₀ u) (c : P) {w : S → E}
    (hw : IsSmoothAlong u w) : IsSmoothAlong u fun p =>
      fderiv ℝ (fun e => structureAt (J' e p) (u p)) e₀ c (w p) := fun p => by
  refine ((hJ.1 p).contMDiffAt_fderiv (g := fun _ => e₀) c contMDiffAt_const (hw p)
    ).congr_of_eventuallyEq ?_
  obtain ⟨O, hO, Q, hQ, hOQ⟩ := mem_prod_iff.1 (nhds_prod_eq (x := e₀) (y := (p, u p)) ▸ hJ.2 p)
  filter_upwards [(continuousAt_id.prodMk (contMDiffAt_field_iff.1 (hw p)).1.continuousAt
    ).preimage_mem_nhds hQ] with q hq
  refine congrArg (Bundle.TotalSpace.mk _) (congrArg (fun L : P →L[ℝ] E →L[ℝ] E => L c (w q))
    (EventuallyEq.fderiv_eq ?_))
  filter_upwards [hO] with e he using hOQ (a := (e, q, u q)) ⟨he, hq⟩

end Parameters

section Normal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J : EndoField E X} {i : M → X} {u : S → X}
  {J' : P → S → EndoField E X} {e₀ : P}

/-- The terms of the linearised equation for the parameters are antilinear forms. -/
theorem IsSheetFamily.exists_form (hJ' : IsSheetFamily J' e₀ u) (hu : IsBorderedCurve J i u)
    (hJ : ∀ p, ∀ᶠ x in 𝓝 (u p), J' e₀ p x = J x) :
    ∃ g : P →ₗ[ℝ] formSpace hu fun _ => .id ℝ E, ∀ c ξ p b,
      sheetEquation J' e₀ u c ξ p b = linearisedEquation J u ξ p b + (g c).1 p b := by
  let A (c : P) (p : S) : E →L[ℝ] E := fderiv ℝ (fun e => structureAt (J' e p) (u p)) e₀ c
  have hJp (p) : structureAt (J' e₀ p) (u p) = structureAt J (u p) := (hJ p).self_of_nhds
  have hA (c : P) (p : S) (w : E) :
      A c p (structureAt J (u p) w) = -structureAt J (u p) (A c p w) :=
    hJp p ▸ (hJ'.1 p).fderiv_structureAt_apply (u p) c w
  let g : P →ₗ[ℝ] formSpace hu fun _ => .id ℝ E :=
    { toFun c := ⟨fun p => (A c p).comp ((curveDeriv u p).comp turn),
        contMDiff_field_apply hu.contMDiff (fun w => hJ'.isSmoothAlong c) (Bundle.contMDiff_proj _)
          ((hu.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_turn),
        fun p b => ⟨rfl, by
          simp only [ContinuousLinearMap.comp_apply]
          rw [hu.isHolomorphic, hA]⟩⟩
      map_add' c c' := Subtype.ext (funext fun p => by
        simp only [A, map_add, ContinuousLinearMap.add_comp]
        rfl)
      map_smul' r c := Subtype.ext (funext fun p => by
        simp only [A, map_smul, ContinuousLinearMap.smul_comp]
        rfl) }
  refine ⟨g, fun c ξ p b => congrArg₂ (· + ·) ?_ ?_⟩
  · simp only [linearisedEquation, hJp, fderiv_structureInChart_congr (hJ p)]
  · have h := ((hJ'.1 p).differentiableAt_structureAt (u p)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (curveDeriv (E := E) u p (turn b)) e₀)
    rw [h.fderiv]
    simp [g, A]

variable [CompactSpace S] {I : S → E →L[ℝ] E} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}

/-- On smooth sections the operators of the normal bundle have a finite-dimensional kernel and the
index zero. -/
private theorem index_operatorMap_eq_zero (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hΩ : IsRealVolume J i u Ω) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p)) :
    FiniteDimensional ℝ (operatorMap hu (isSubbundle_normal hu hI).1 hA).ker ∧
      (operatorMap hu (isSubbundle_normal hu hI).1 hA).index = 0 := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, -⟩ := exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu _ := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu _ := SetLike.coe_injective hT
  obtain ⟨h1, h2⟩ := hR ⟨A, hA⟩
  obtain ⟨e⟩ := R.exists_kerEquiv h1 (D₀ := operatorMap hu hπ hA) fun _ => rfl
  have := h2.finite_ker
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [← R.index_eq h1 h2 (D₀ := operatorMap hu hπ hA) fun _ => rfl]
  exact index_eq_zero hu hI hΩ hA hsec.symm rfl R h1 h2

/-- **As many solutions as parameters.**  If the linearised equation with the parameters is onto,
then its solutions up to tangent fields have as many dimensions as there are parameters. -/
private theorem finrank_eq_of_onto [FiniteDimensional ℝ P] {V : Type*} [AddCommGroup V]
    [Module ℝ V] (hu : IsBorderedCurve J i u) (hΩ : IsRealVolume J i u Ω)
    (g : P →ₗ[ℝ] formSpace hu fun _ => .id ℝ E)
    (F : V →ₗ[ℝ] P × sectionSpace hu fun _ => .id ℝ E)
    (hg : ∀ f ∈ bundleForms J u fun _ => .id ℝ E, ∃ c, ∃ ξ ∈ bundleSections i u fun _ => .id ℝ E,
      ∀ p b, linearisedEquation J u ξ p b + (g c).1 p b = f p b)
    (hF : ∀ a p b, linearisedEquation J u (F a).2.1 p b + (g (F a).1).1 p b ∈
      range (curveDeriv (E := E) u p))
    (hi : ∀ a, (F a).1 = 0 → (∀ p, (F a).2.1 p ∈ range (curveDeriv (E := E) u p)) → a = 0)
    (hs : ∀ c, ∀ ξ ∈ bundleSections i u fun _ => .id ℝ E,
      (∀ p b, linearisedEquation J u ξ p b + (g c).1 p b ∈ range (curveDeriv (E := E) u p)) →
        ∃ a, (F a).1 = c ∧ ∀ p, ξ p - (F a).2.1 p ∈ range (curveDeriv (E := E) u p)) :
    finrank ℝ V = finrank ℝ P := by
  obtain ⟨K, hK⟩ := exists_isNormalProjection hu
  obtain ⟨hI, -⟩ := hK.isNormalRotation hu hK.isSmoothAlong hK.apply_apply hK.apply_apply
    hK.map_structure
  have hker := neg_comp_apply_eq_zero_iff hI
  have hπ := (isSubbundle_normal hu hI).1
  set π : S → E →L[ℝ] E := fun p => -((structureAt J (u p)).comp (K p)).comp
    ((structureAt J (u p)).comp (K p))
  have hA : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ bundlePotentials J u π :=
    fun w hw => (formSpace hu π).zero_mem
  obtain ⟨_, hN⟩ := index_operatorMap_eq_zero hu hI hΩ hA
  let pS : sectionSpace hu (fun _ => .id ℝ E) →ₗ[ℝ] sectionSpace hu π :=
    { toFun ξ := ⟨fun p => π p (ξ.1 p), hπ.isSmoothAlong _ ξ.2.1, fun p => hπ.apply_apply p _,
        fun p hp => by
          obtain ⟨m, hm, v, hv⟩ := ξ.2.2.2 p hp
          exact ⟨m, hm, v, congrArg (π p) hv⟩⟩
      map_add' ξ ξ' := Subtype.ext (funext fun p => map_add (π p) _ _)
      map_smul' r ξ := Subtype.ext (funext fun p => map_smul (π p) _ _) }
  let pT : formSpace hu (fun _ => .id ℝ E) →ₗ[ℝ] formSpace hu π :=
    { toFun f := ⟨fun p => (π p).comp (f.1 p),
        contMDiff_field_apply hu.contMDiff hπ.isSmoothAlong (Bundle.contMDiff_proj _) f.2.1,
        fun p b => ⟨hπ.apply_apply p _, by
          rw [ContinuousLinearMap.comp_apply, (f.2.2 p b).2, map_neg, hπ.map_structure]
          rfl⟩⟩
      map_add' f f' := Subtype.ext (funext fun p => ContinuousLinearMap.comp_add _ _ _)
      map_smul' r f := Subtype.ext (funext fun p => ContinuousLinearMap.comp_smul _ _ _) }
  let N := operatorMap hu hπ hA
  have hNS (ξ : sectionSpace hu fun _ => .id ℝ E) (c : P) (p b) :
      ((pT ∘ₗ g) c + N (pS ξ)).1 p b =
        π p (linearisedEquation J u ξ.1 p b + (g c).1 p b) := by
    have h1 : IsSmoothAlong u ((pS ξ).1 + (-1 : ℝ) • ξ.1) :=
      contMDiff_field_add (pS ξ).2.1 (contMDiff_field_smul _ ξ.2.1)
    have h2 := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic
      hu.injective h1 (fun q => (hker q _).1 ?_) p b
    · have h3 : (pS ξ).1 = ξ.1 + ((pS ξ).1 + (-1 : ℝ) • ξ.1) := by module
      change π p ((g c).1 p b) + (π p (linearisedEquation J u (pS ξ).1 p b) + 0) = _
      rw [add_zero, h3, linearisedEquation_add ξ.2.1 h1, add_apply, map_add, map_add,
        (hker p _).2 h2, add_zero, add_comm]
    · change π q (π q (ξ.1 q) + (-1 : ℝ) • ξ.1 q) = 0
      rw [map_add, hπ.apply_apply, map_smul]
      module
  have h1 (f : formSpace hu π) : ∃ c w, (pT ∘ₗ g) c + N w = f := by
    obtain ⟨c, ξ, hξ, h⟩ := hg f.1 ⟨f.2.1, fun p b => ⟨rfl, (f.2.2 p b).2⟩⟩
    refine ⟨c, pS ⟨ξ, hξ⟩, Subtype.ext (funext fun p => ContinuousLinearMap.ext fun b => ?_)⟩
    rw [hNS, h, (f.2.2 p b).1]
  rw [← finrank_ker_coprod (pT ∘ₗ g) N hN h1]
  let Φ : V →ₗ[ℝ] ((pT ∘ₗ g).coprod N).ker :=
    ((LinearMap.id.prodMap pS) ∘ₗ F).codRestrict _ fun a =>
      Subtype.ext (funext fun p => ContinuousLinearMap.ext fun b =>
        (hNS (F a).2 (F a).1 p b).trans ((hker p _).2 (hF a p b)))
  refine (LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, ?_⟩).finrank_eq
  · have h2 := congrArg Subtype.val ha
    exact hi a (congrArg Prod.fst h2) fun p =>
      (hker p _).1 (congrArg (fun x : P × sectionSpace hu π => x.2.1 p) h2)
  · rintro ⟨⟨c, w⟩, hw⟩
    obtain ⟨w', hw', hwp, hb⟩ := exists_tangent_lift hu hπ w.2
    have h2 : w' ∈ bundleSections i u fun _ => .id ℝ E := ⟨hw', fun _ => rfl, hb⟩
    have h3 : pS ⟨w', h2⟩ = w := Subtype.ext (funext hwp)
    obtain ⟨a, rfl, ha⟩ := hs c w' h2 fun p b => (hker p _).1 (by
      rw [← hNS ⟨w', h2⟩, h3]
      exact congrArg (fun f : formSpace hu π => f.1 p b) hw)
    refine ⟨a, Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun p => ?_)))⟩
    have h4 := (hker p _).2 (ha p)
    rw [map_sub, hwp] at h4
    exact (sub_eq_zero.1 h4).symm

end Normal

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X}
  {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} {z : V}

/-- **The tangent vectors of a chart** are fields along the curve, tangent to the threefold at the
boundary, that solve the linearised equation up to tangent vectors of the curve. -/
theorem IsChart.field_mem (h : IsChart i u J' r y v θ) (hz : z ∈ ball 0 r) {J : EndoField E X}
    (hJ : ∀ q, ∀ᶠ x in 𝓝 ((v z).toFun q), J' (y z) ((θ z).symm q) x = J x)
    (hv : IsBorderedCurve J i (v z).toFun) (a : V) :
    let ξ (q : (v z).carrier) : E :=
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => (v z').toFun (θ z' ((θ z).symm q))) z a
    ξ ∈ bundleSections i (v z).toFun (fun _ => .id ℝ E) ∧ ∀ q b,
      sheetEquation (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun (fderiv ℝ y z a) ξ q b ∈
        range (curveDeriv (E := E) (v z).toFun q) := by
  intro ξ
  obtain ⟨G, hG⟩ : ∃ G : V → u.carrier → X, ∀ z p, G z p = (v z).toFun (θ z p) :=
    ⟨_, fun _ _ => rfl⟩
  let w (s : ℝ) (q : (v z).carrier) : X := G (z + s • a) ((θ z).symm q)
  have hz0 : z + (0 : ℝ) • a = z := by simp
  have hw0 : w 0 = (v z).toFun := funext fun q =>
    (congrArg (fun x => G x ((θ z).symm q)) hz0).trans
      ((hG _ _).trans (congrArg _ ((θ z).apply_symm_apply q)))
  have hc : ContDiff ℝ ∞ fun s : ℝ => z + s • a := by fun_prop
  have hc0 : ∀ᶠ s : ℝ in 𝓝 0, z + s • a ∈ ball (0 : V) r :=
    hc.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hz))
  have hGz (p : u.carrier) : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun x : V × u.carrier => G x.1 x.2) (z, p) := by
    simp only [hG]
    exact h.contMDiffOn.contMDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hz) univ_mem)
  have hw (q : (v z).carrier) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun x : ℝ × (v z).carrier => w x.1 x.2) (0, q) := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞
        (fun x : ℝ × (v z).carrier => (z + x.1 • a, (θ z).symm x.2)) (0, q) :=
      (hc.contMDiff.contMDiffAt.comp (0, q) contMDiffAt_fst).prodMk
        ((θ z).symm.contMDiff.contMDiffAt.comp (0, q) contMDiffAt_snd)
    exact ContMDiffAt.comp_of_eq (hGz ((θ z).symm q)) h1 (by simp)
  have hc' : HasDerivAt (fun s : ℝ => z + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
  have hvel (q : (v z).carrier) : velocity E (fun s => w s q) 0 = ξ q := by
    let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => G z' ((θ z).symm q)) z
    have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => G z' ((θ z).symm q)) (z + (0 : ℝ) • a) D := by
      rw [hz0]
      exact ((ContMDiffAt.comp (f := fun z' => (z', (θ z).symm q)) z (hGz _)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (h1.comp (0 : ℝ) hc'.hasFDerivAt.hasMFDerivAt).mfderiv
    refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h2).trans ?_
    have h3 : D a = ξ q := congrArg (fun f : V → X =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f z : V →L[ℝ] E) a) (funext fun z' => hG z' ((θ z).symm q))
    rw [← h3]
    exact congrArg D (one_smul ℝ a)
  have hsec : ξ ∈ bundleSections i (v z).toFun (fun _ => .id ℝ E) := by
    refine ⟨fun q => ?_, fun _ => rfl, fun q hq => ?_⟩
    · have h1 := contMDiffAt_velocity (hw q)
      simp only [hvel] at h1
      exact h1.congr_of_eventuallyEq (.of_forall fun q => congrArg
        (fun x : X => (⟨x, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) (congrFun hw0 q).symm)
    · obtain ⟨m, hm⟩ := hv.mapsTo hq
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), w s q ∈ range i := .of_forall fun s => by
        simp only [w, hG]
        exact (v _).mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff _ _).2
          ((BorderedRiemannSurface.apply_mem_boundary_iff _ _).2 hq))
      obtain ⟨b, hb⟩ := exists_velocity_eq_threefoldDeriv hv.isSmoothEmbedding (ContMDiffAt.comp
        (f := fun s => (s, q)) 0 (hw q) (contMDiffAt_id.prodMk contMDiffAt_const)) h1
          (hm.trans (congrFun hw0 q).symm)
      exact ⟨m, hm, b, (hvel q).symm.trans hb⟩
  refine ⟨hsec, fun q b => ?_⟩
  have hJ1 := (h.isSheetFamily z hz).1 ((θ z).symm q)
  have hJ2 : IsSmoothFamily (fun s : ℝ => J' (y (z + s • a)) ((θ z).symm q)) 0 :=
    IsSmoothFamily.comp (g := fun s : ℝ => y (z + s • a)) (J' := fun e => J' e ((θ z).symm q))
      (hz0.symm ▸ hJ1) hc0 (h.contDiffOn.comp hc.contDiffOn fun s hs => hs)
  have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ b, structureAt (J' (y (z + s • a)) ((θ z).symm q)) (w s q)
      (curveDeriv (w s) q b) ∈ range (curveDeriv (E := E) (w s) q) := by
    filter_upwards [nhdsWithin_le_nhds hc0] with s hs b
    let e := (θ z).symm.trans (θ (z + s • a))
    have h1 : w s = (v (z + s • a)).toFun ∘ e := funext fun q => hG _ _
    have h2 : (θ (z + s • a)).symm (e q) = (θ z).symm q := by simp [e]
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) e q
    have h3 (b : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := E) (w s) q b =
        curveDeriv (v (z + s • a)).toFun (e q) (D b) := by
      rw [h1]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b)
        (mfderiv_comp q (((h.isHolomorphic _ hs).1 _).mdifferentiableAt (by simp))
          (e.mdifferentiable (by simp) q))
    obtain ⟨O, hO, h4, -⟩ := (h.isSheetFamily _ hs).1 ((θ (z + s • a)).symm (e q))
    have h5 := (h.isHolomorphic _ hs).curveDeriv_turn (p := e q)
      ((h4 _ (mem_of_mem_nhds hO)).comp_self _) (D b)
    obtain ⟨b', hb' : D b' = turn (D b)⟩ :=
      (e.mfderivToContinuousLinearEquiv (by simp) q).surjective (turn (D b))
    refine ⟨b', (h3 b').trans ?_⟩
    rw [h3, hb', h5, h2, h1]
    rfl
  have hh (b) : curveDeriv (E := E) (w 0) q (turn b) =
      structureAt (J' (y (z + (0 : ℝ) • a)) ((θ z).symm q)) (w 0 q) (curveDeriv (w 0) q b) := by
    rw [hw0, hz0, hv.isHolomorphic]
    exact congrArg (fun L : E →L[ℝ] E => L _) (hJ q).self_of_nhds.symm
  have h6 := linearisedEquation_velocity_mem_range (hw q)
    (J' := fun s => J' (y (z + s • a)) ((θ z).symm q)) (τ := id) hJ2 (hasDerivAt_id 0)
    (hw0 ▸ hv.injective q) hh hr b
  have h7 := (hJ1.differentiableAt_structureAt ((v z).toFun q)).hasFDerivAt
  have h8 := h7.comp_hasDerivAt_of_eq 0 (((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)
    ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc' hz0.symm)
      (congrArg y hz0.symm)
  have h9 := h7.clm_apply
    (hasFDerivAt_const (curveDeriv (E := E) (v z).toFun q (turn b)) (y z))
  simp only [id, hvel, hw0, hz0, one_smul] at h6
  refine Eq.mp (congrArg (· ∈ _) (congrArg (_ + ·) ?_)) h6
  rw [h9.fderiv]
  refine (congrArg (fun L : E →L[ℝ] E => L _) h8.deriv).trans ?_
  simp

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- A tangent vector of a curve at the boundary that is tangent to the threefold is tangent to the
boundary. -/
theorem apply_zero_of_threefoldDeriv_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {J : EndoField E X}
    {u : S → X} (hu : IsBorderedCurve J i u) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M}
    (hm : i m = u p) {v : EuclideanSpace ℝ (Fin 3)} {b : EuclideanSpace ℝ (Fin 2)}
    (h : curveDeriv (E := E) u p b = threefoldDeriv i m v) : b 0 = 0 := by
  obtain ⟨w, hw⟩ := hu.exists_threefoldDeriv_eq hp hm
  have h1 : b = b 1 • EuclideanSpace.single 1 1 + b 0 • turn (EuclideanSpace.single 1 1) := by
    ext k
    fin_cases k <;> simp [turn]
  have h2 := congrArg (curveDeriv (E := E) u p) h1
  rw [map_add, map_smul, map_smul, hu.isHolomorphic, ← hw, h] at h2
  have h3 := hu.isTotallyReal m (v - b 1 • w) (b 0 • w) (by
    rw [hm, map_sub, map_smul, map_smul, map_smul, h2, add_sub_cancel_left])
  rw [sub_eq_zero.1 h3, map_smul, hw, ← map_smul] at h
  rw [hu.injective p h]
  simp

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- The structures along the curves of a chart. -/
private theorem IsChart.isSheetFamily_comp (h : IsChart i u J' r y v θ) (hz : z ∈ ball 0 r) :
    IsSheetFamily (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun := by
  obtain ⟨h1, h2⟩ := h.isSheetFamily z hz
  refine ⟨fun p => h1 _, fun p => ?_⟩
  have h3 : Continuous fun q : P × (v z).carrier × X => (q.1, (θ z).symm q.2.1, q.2.2) :=
    continuous_fst.prodMk (((θ z).symm.continuous.comp continuous_snd.fst).prodMk
      continuous_snd.snd)
  exact (h3.tendsto (y z, p, (v z).toFun p)).eventually (by simpa using h2 ((θ z).symm p))

/-- **The solutions of the linearised equation** are the tangent vectors of a chart, up to tangent
vectors of the curve. -/
theorem IsChart.existsUnique_field (h : IsChart i u J' r y v θ) (hz : z ∈ ball 0 r)
    {J : EndoField E X}
    (hJ : ∀ q, ∀ᶠ x in 𝓝 ((v z).toFun q), J' (y z) ((θ z).symm q) x = J x)
    (hv : IsBorderedCurve J i (v z).toFun) (c : P) {ξ : (v z).carrier → E}
    (hξ : ξ ∈ bundleSections i (v z).toFun fun _ => .id ℝ E)
    (h1 : ∀ q b, sheetEquation (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun c ξ q b ∈
      range (curveDeriv (E := E) (v z).toFun q)) :
    ∃! a, fderiv ℝ y z a = c ∧ ∀ q,
      let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => (v z').toFun (θ z' ((θ z).symm q))) z
      ξ q - D a ∈ range (curveDeriv (E := E) (v z).toFun q) := by
  obtain ⟨g, hg⟩ := (h.isSheetFamily_comp hz).exists_form hv hJ
  have h2 : (0 : (v z).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈
      bundlePotentials J (v z).toFun fun _ => .id ℝ E := fun w hw => (formSpace hv _).zero_mem
  let f := operatorMap hv hv.isSubbundle_id h2 ⟨ξ, hξ⟩ + g c
  have h3 (p b) : f.1 p b =
      sheetEquation (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun c ξ p b :=
    (congrArg (· + (g c).1 p b) (add_zero _)).trans (hg c ξ p b).symm
  obtain ⟨μ, hμ, -, -, h4⟩ := exists_eq_structureAt_curveDeriv hv f.2 fun p b => h3 p b ▸ h1 p b
  refine (existsUnique_congr fun a => and_congr Iff.rfl ⟨?_, fun h5 => ?_⟩).1
    (h.existsUnique_tangent z hz c ξ hξ (fun p => turn.comp (μ p)) (contMDiff_turn.comp hμ)
      fun q b => (h3 q b).symm.trans ((h4 q b).symm.trans (hv.isHolomorphic q _).symm))
  · rintro ⟨η, -, -, h5⟩ q
    have h6 := h5 ((θ z).symm q)
    rw [Diffeomorph.apply_symm_apply] at h6
    exact ⟨η q, (sub_eq_iff_eq_add'.2 h6).symm⟩
  · choose η hη using h5
    let D (q : (v z).carrier) : V →L[ℝ] E :=
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => (v z').toFun (θ z' ((θ z).symm q))) z
    have h5 : (fun q => D q a) ∈ bundleSections i (v z).toFun fun _ => .id ℝ E :=
      (h.field_mem hz hJ hv a).1
    refine ⟨η, fun q => contMDiffAt_of_curveDeriv (y := fun _ : ℝ => (v z).toFun)
      (e := fun _ => 0) (p := id) (hv.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
        (hv.injective q) contMDiffAt_const contMDiffAt_id ?_, fun q hq => ?_, fun p => ?_⟩
    · refine (contMDiff_field_add hξ.1 (contMDiff_field_smul (-1) h5.1)
        ).contMDiffAt.congr_of_eventuallyEq (.of_forall fun q => congrArg
          (fun w : E => (⟨(v z).toFun q, w⟩ : TangentBundle 𝓘(ℝ, E) X)) ((hη q).trans ?_))
      exact (sub_eq_add_neg (ξ q) (D q a)).trans (congrArg (ξ q + ·) (neg_one_smul ℝ (D q a)).symm)
    · obtain ⟨m, hm, w, hw⟩ := hξ.2.2 q hq
      obtain ⟨m', hm', w', hw'⟩ := h5.2.2 q hq
      obtain rfl := hv.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
      refine apply_zero_of_threefoldDeriv_eq hv hq hm (v := w - w') ((hη q).trans ?_)
      rw [map_sub]
      exact congrArg₂ (· - ·) hw hw'
    · have h6 := hη (θ z p)
      rw [(θ z).symm_apply_apply] at h6
      exact (add_eq_of_eq_sub' h6).symm

/-- **A chart has as many coordinates as the equation has parameters.** -/
theorem IsChart.finrank_eq [FiniteDimensional ℝ P]
    (h : IsChart i u J' r y v θ) (hz : z ∈ ball 0 r) {J : EndoField E X}
    (hJ : ∀ q, ∀ᶠ x in 𝓝 ((v z).toFun q), J' (y z) ((θ z).symm q) x = J x)
    (hv : IsBorderedCurve J i (v z).toFun) {Ω : (v z).carrier → E [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolume J i (v z).toFun Ω) : finrank ℝ V = finrank ℝ P := by
  obtain ⟨g, hg⟩ := (h.isSheetFamily_comp hz).exists_form hv hJ
  let D (p : u.carrier) : V →L[ℝ] E :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => (v z').toFun (θ z' p)) z
  let F : V →ₗ[ℝ] P × sectionSpace hv fun _ => .id ℝ E :=
    { toFun a := (fderiv ℝ y z a, ⟨fun q => D ((θ z).symm q) a, (h.field_mem hz hJ hv a).1⟩)
      map_add' a b := Prod.ext (map_add _ a b) (Subtype.ext (funext fun q => map_add (D _) a b))
      map_smul' r a :=
        Prod.ext (map_smul _ r a) (Subtype.ext (funext fun q => map_smul (D _) r a)) }
  have hF (a p b) : linearisedEquation J (v z).toFun (F a).2.1 p b + (g (F a).1).1 p b ∈
      range (curveDeriv (E := E) (v z).toFun p) := hg _ _ p b ▸ (h.field_mem hz hJ hv a).2 p b
  have key (c : P) (ξ) (hξ : ξ ∈ bundleSections i (v z).toFun fun _ => .id ℝ E)
      (h1 : ∀ p b, linearisedEquation J (v z).toFun ξ p b + (g c).1 p b ∈
        range (curveDeriv (E := E) (v z).toFun p)) : ∃! a, (F a).1 = c ∧
          ∀ q, ξ q - (F a).2.1 q ∈ range (curveDeriv (E := E) (v z).toFun q) :=
    h.existsUnique_field hz hJ hv c hξ fun p b => hg c ξ p b ▸ h1 p b
  refine finrank_eq_of_onto hv hΩ g F (fun f hf => ?_) hF (fun a h1 h2 => ?_)
    fun c ξ hξ h1 => (key c ξ hξ h1).exists
  · obtain ⟨c, ξ, hξ, h1⟩ := h.isOntoFor z hz f hf.1 fun p b => (hf.2 p b).2.trans (by
      rw [show structureAt (J' (y z) ((θ z).symm p)) ((v z).toFun p) = structureAt J ((v z).toFun p)
        from (hJ p).self_of_nhds])
    exact ⟨c, ξ, hξ, fun p b => (hg c ξ p b).symm.trans (h1 p b)⟩
  · exact (key 0 (F a).2.1 (F a).2.2 (h1 ▸ hF a)).unique ⟨h1, fun q => ⟨0, by simp⟩⟩
      ⟨by simp, fun q => by simpa using h2 q⟩

end Chart

end BareCurves
