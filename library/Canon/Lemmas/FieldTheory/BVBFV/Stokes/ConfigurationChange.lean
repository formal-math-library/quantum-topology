/-
Changes of the product of charts in integrals over configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ConfigurationForm
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LocalIntegrability
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ChartTangent
import Canon.Lemmas.Manifold.Integral.ChartChange

/-!
# Configuration integrals in other products of charts

Two products of charts are related on their common domain by a change of coordinates whose
derivative multiplies the sign of the frame by the sign of its determinant.  So the integral over
configurations of a form which lives in the domain of one product of charts is one integral in
these coordinates, for every choice of the charts.

* `BVBFV.chartCoefficient`: the coefficient of a form in a product of charts, with its sign.
* `BVBFV.setIntegral_chartCoefficient_change`: the change of coordinates.
* `BVBFV.configurationIntegral_eq_chart`: the integral of a form living in one product of charts.
* `BVBFV.configurationIntegral_finsetSum`: additivity.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The coordinates in the products of the charts at `(c, e)`. -/
def configurationBox (c : Fin k → M) (e : Fin m → N) : Set (ConfigurationVector n k m) :=
  {u | (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
    ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target}

/-- The configuration lies in the product of the domains of the charts at `(c, e)`. -/
def IsInCharts (c : Fin k → M) (e : Fin m → N) (x : Fin k → M) (y : Fin m → N) : Prop :=
  (∀ v, x v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source) ∧
    ∀ b, y b ∈ (extChartAt (𝓡 n) (e b)).source

/-- The coordinates at `(c, e)` of the configurations in the domains of the charts at
`(c', e')`. -/
def configurationOverlap (c c' : Fin k → M) (e e' : Fin m → N) :
    Set (ConfigurationVector n k m) :=
  {u | u ∈ configurationBox c e ∧
    IsInCharts (n := n) c' e' (configurationBulkPoint c u) (configurationBoundaryPoint e u)}

/-- The change of coordinates from the charts at `(c, e)` to those at `(c', e')`. -/
def configurationTransition (c c' : Fin k → M) (e e' : Fin m → N)
    (u : ConfigurationVector n k m) : ConfigurationVector n k m :=
  (fun v => extChartAt (𝓡∂ (n + 1)) (c' v) (configurationBulkPoint c u v),
    fun b => extChartAt (𝓡 n) (e' b) (configurationBoundaryPoint e u b))

theorem configurationTransition_mem {c c' : Fin k → M} {e e' : Fin m → N}
    {u : ConfigurationVector n k m} (hu : u ∈ configurationOverlap c c' e e') :
    configurationTransition c c' e e' u ∈ configurationOverlap c' c e' e ∧
      configurationBulkPoint c' (configurationTransition c c' e e' u) =
        configurationBulkPoint c u ∧
      configurationBoundaryPoint e' (configurationTransition c c' e e' u) =
        configurationBoundaryPoint e u ∧
      configurationTransition c' c e' e (configurationTransition c c' e e' u) = u := by
  have h1 : configurationBulkPoint c' (configurationTransition c c' e e' u) =
      configurationBulkPoint c u :=
    funext fun v => (extChartAt (𝓡∂ (n + 1)) (c' v)).left_inv (hu.2.1 v)
  have h2 : configurationBoundaryPoint e' (configurationTransition c c' e e' u) =
      configurationBoundaryPoint e u :=
    funext fun b => (extChartAt (𝓡 n) (e' b)).left_inv (hu.2.2 b)
  refine ⟨⟨⟨fun v => (extChartAt (𝓡∂ (n + 1)) (c' v)).map_source (hu.2.1 v),
    fun b => (extChartAt (𝓡 n) (e' b)).map_source (hu.2.2 b)⟩, ?_⟩, h1, h2, ?_⟩
  · rw [h1, h2]
    exact ⟨fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1.1 v),
      fun b => (extChartAt (𝓡 n) (e b)).map_target (hu.1.2 b)⟩
  · rw [configurationTransition, h1, h2]
    exact Prod.ext (funext fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hu.1.1 v))
      (funext fun b => (extChartAt (𝓡 n) (e b)).right_inv (hu.1.2 b))

/-- The part of a measurable set that a continuous map sends to an open set is measurable. -/
theorem measurableSet_inter_preimage {U X : Type*} [TopologicalSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] [TopologicalSpace X] {t : Set U} (ht : MeasurableSet t) {f : U → X}
    (hf : ContinuousOn f t) {A : Set X} (hA : IsOpen A) : MeasurableSet (t ∩ f ⁻¹' A) := by
  obtain ⟨V, hV, hVeq⟩ := (continuousOn_iff'.1 hf) A hA
  rw [inter_comm, hVeq]
  exact hV.measurableSet.inter ht

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N]

/-- The derivative of the change of coordinates. -/
def transitionDeriv (c c' : Fin k → M) (e e' : Fin m → N) (u : ConfigurationVector n k m) :
    ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v =>
    ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      tangentCoordChange (𝓡∂ (n + 1)) (c v) (c' v) (configurationBulkPoint c u v))).comp
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
  (ContinuousLinearMap.pi fun b =>
    ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) (e b) (e' b) (configurationBoundaryPoint e u b))).comp
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))

variable {c c' : Fin k → M} {e e' : Fin m → N}

theorem hasFDerivWithinAt_configurationTransition {u : ConfigurationVector n k m}
    (hu : u ∈ configurationOverlap c c' e e') :
    HasFDerivWithinAt (configurationTransition c c' e e') (transitionDeriv c c' e e' u)
      (configurationBox c e) u := by
  refine HasFDerivWithinAt.prodMk (hasFDerivWithinAt_pi.2 fun v => ?_)
    (hasFDerivWithinAt_pi.2 fun b => ?_)
  · have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1)) (x := c v) (y := c' v)
      (z := configurationBulkPoint c u v)
      ⟨(extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1.1 v), hu.2.1 v⟩
    rw [show extChartAt (𝓡∂ (n + 1)) (c v) (configurationBulkPoint c u v) = u.1 v from
      (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hu.1.1 v)] at h
    exact h.comp u ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) v).comp
        (ContinuousLinearMap.fst ℝ _ _)).hasFDerivWithinAt
      fun x (hx : x ∈ configurationBox c e) => extChartAt_target_subset_range (c v) (hx.1 v)
  · have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := e b) (y := e' b)
      (z := configurationBoundaryPoint e u b)
      ⟨(extChartAt (𝓡 n) (e b)).map_target (hu.1.2 b), hu.2.2 b⟩
    rw [show extChartAt (𝓡 n) (e b) (configurationBoundaryPoint e u b) = u.2 b from
      (extChartAt (𝓡 n) (e b)).right_inv (hu.1.2 b)] at h
    exact h.comp u ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) b).comp
        (ContinuousLinearMap.snd ℝ _ _)).hasFDerivWithinAt
      fun x (hx : x ∈ configurationBox c e) => extChartAt_target_subset_range (e b) (hx.2 b)

/-- The frames of the two products of charts correspond by the derivative. -/
theorem chartTangent_transitionDeriv {u : ConfigurationVector n k m}
    (hu : u ∈ configurationOverlap c c' e e') :
    (chartTangent c' e' (configurationTransition c c' e e' u)).comp
      (transitionDeriv c c' e e' u) = chartTangent c e u := by
  obtain ⟨-, h1, h2, -⟩ := configurationTransition_mem hu
  refine ContinuousLinearMap.ext fun x => Prod.ext (funext fun v => ?_) (funext fun b => ?_)
  · simp only [ContinuousLinearMap.comp_apply, chartTangent, transitionDeriv, h1]
    exact tangentCoordChange_comp (I := 𝓡∂ (n + 1))
      ⟨⟨(extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1.1 v), hu.2.1 v⟩,
        mem_extChartAt_source _⟩
  · simp only [ContinuousLinearMap.comp_apply, chartTangent, transitionDeriv, h2]
    exact tangentCoordChange_comp (I := 𝓡 n)
      ⟨⟨(extChartAt (𝓡 n) (e b)).map_target (hu.1.2 b), hu.2.2 b⟩, mem_extChartAt_source _⟩

/-- The determinant of the change of coordinates is the product over the points. -/
theorem det_transitionDeriv (u : ConfigurationVector n k m) :
    (transitionDeriv c c' e e' u).det =
      (∏ v, LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
        from tangentCoordChange (𝓡∂ (n + 1)) (c v) (c' v)
          (configurationBulkPoint c u v)).toLinearMap) *
      ∏ b, LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
        from tangentCoordChange (𝓡 n) (e b) (e' b)
          (configurationBoundaryPoint e u b)).toLinearMap := by
  rw [← LinearMap.det_pi, ← LinearMap.det_pi, ← LinearMap.det_prodMap]
  rfl

/-- The frame sign of a chart changes by the sign of the determinant. -/
theorem frameSign_tangentCoordChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (o : Manifold.Orientation I X) (b : Basis (Fin (finrank ℝ E)) ℝ E) {a a' x : X}
    (ha : x ∈ (extChartAt I a).source) (ha' : x ∈ (extChartAt I a').source) :
    Manifold.frameSign (o.toFun x) (fun i => (tangentCoordChange I a x x (b i) : TangentSpace I x)) =
      SignType.sign (LinearMap.det (tangentCoordChange I a a' x : E →L[ℝ] E).toLinearMap) *
        Manifold.frameSign (o.toFun x)
          (fun i => (tangentCoordChange I a' x x (b i) : TangentSpace I x)) := by
  have hne : ∀ {a a' : X}, x ∈ (extChartAt I a).source → x ∈ (extChartAt I a').source →
      LinearMap.det (tangentCoordChange I a a' x : E →L[ℝ] E).toLinearMap ≠ 0 := fun h h' =>
    Manifold.det_tangentCoordChange_ne_zero' I h h'
  have hx := mem_extChartAt_source (I := I) x
  have hcomp : (tangentCoordChange I a x x : E →L[ℝ] E).toLinearMap =
      (tangentCoordChange I a' x x : E →L[ℝ] E).toLinearMap ∘ₗ
        (tangentCoordChange I a a' x : E →L[ℝ] E).toLinearMap :=
    LinearMap.ext fun v => (tangentCoordChange_comp (I := I) ⟨⟨ha, ha'⟩, hx⟩).symm
  have hT : ∀ {d : X}, x ∈ (extChartAt I d).source →
      Manifold.frameSign (o.toFun x)
          (fun i => (tangentCoordChange I d x x (b i) : TangentSpace I x)) =
        SignType.sign (LinearMap.det (tangentCoordChange I d x x : E →L[ℝ] E).toLinearMap) *
          Manifold.frameSign (o.toFun x) (fun i => (b i : TangentSpace I x)) := fun {d} hd => by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    exact Manifold.frameSign_comp_basis (V := TangentSpace I x) (o.toFun x) b
      (tangentCoordChange I d x x : E →L[ℝ] E).toLinearMap (hne hd hx)
  rw [hT ha, hT ha', hcomp, LinearMap.det_comp, sign_mul, SignType.coe_mul]
  ring

/-- The sign of the frame changes by the sign of the determinant. -/
theorem configurationSign_eq_transition (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) {u : ConfigurationVector n k m}
    (hu : u ∈ configurationOverlap c c' e e') :
    configurationSign oM oN c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) =
      SignType.sign (transitionDeriv c c' e e' u).det *
        configurationSign oM oN c' (configurationBulkPoint c u) e'
          (configurationBoundaryPoint e u) := by
  let bM := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  let bN := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hM := fun v => frameSign_tangentCoordChange (𝓡∂ (n + 1)) oM bM
    (a := c v) (a' := c' v) ((extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1.1 v)) (hu.2.1 v)
  have hN := fun b => frameSign_tangentCoordChange (𝓡 n) oN bN
    (a := e b) (a' := e' b) ((extChartAt (𝓡 n) (e b)).map_target (hu.1.2 b)) (hu.2.2 b)
  simp only [bM, bN, Basis.reindex_apply, finCongr_symm, finCongr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at hM hN
  rw [det_transitionDeriv, sign_mul, SignType.coe_mul]
  simp only [← signHom_apply, map_prod]
  unfold configurationSign
  simp only [configurationBulkPoint, configurationBoundaryPoint] at hM hN ⊢
  rw [Finset.prod_congr rfl fun v _ => hM v, Finset.prod_congr rfl fun b _ => hN b,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← SignType.castHom_apply (α := ℝ),
    ← SignType.castHom_apply (α := ℝ), map_prod, map_prod]
  simp only [SignType.castHom_apply, signHom_apply]
  ring

section Integral

variable (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- The coefficient, with its sign, of the form `F` in the charts at `(c, e)`. -/
def chartCoefficient
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (c : Fin k → M) (e : Fin m → N) (u : ConfigurationVector n k m) : ℂ :=
  (configurationSign oM oN c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) : ℝ) *
    F (configurationBulkPoint c u) (configurationBoundaryPoint e u)
      (configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u))

/-- The values of `F` on frames are those of alternating maps. -/
def IsTopForm (F : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) : Prop :=
  ∀ x y, ∃ Ω : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ, ∀ w, F x y w = Ω w

variable {oM oN} {F : (Fin k → M) → (Fin m → N) →
  (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] in
theorem IsTopForm.isConfigurationForm (hF : IsTopForm F) : Supplements.IsConfigurationForm F :=
  fun x y _ _ _ => hF x y

/-- The coefficients in two products of charts differ by the Jacobian. -/
theorem chartCoefficient_transition (hF : IsTopForm F) {u : ConfigurationVector n k m}
    (hu : u ∈ configurationOverlap c c' e e') :
    chartCoefficient oM oN F c e u = |(transitionDeriv c c' e e' u).det| •
      chartCoefficient oM oN F c' e' (configurationTransition c c' e e' u) := by
  obtain ⟨-, h1, h2, -⟩ := configurationTransition_mem hu
  obtain ⟨Ω, hΩ⟩ := hF (configurationBulkPoint c u) (configurationBoundaryPoint e u)
  have hframe : ∀ (c : Fin k → M) (e : Fin m → N) (u : ConfigurationVector n k m),
      configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) =
        ⇑(chartTangent c e u) ∘ ⇑(configurationBasis n k m) := fun c e u => funext fun i =>
    (configurationFrame_eq_chartTangent c e u i).trans
      (congrArg (chartTangent c e u) (configurationBasis_apply i).symm)
  have hΩ' : F (configurationBulkPoint c u) (configurationBoundaryPoint e u)
      (configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u)) =
    (transitionDeriv c c' e e' u).det • Ω (⇑(chartTangent c' e'
      (configurationTransition c c' e e' u)) ∘ ⇑(configurationBasis n k m)) := by
    rw [hΩ, hframe, ← chartTangent_transitionDeriv hu]
    exact Manifold.alternatingMap_apply_comp_basis (configurationBasis n k m)
      (Ω.compLinearMap (chartTangent c' e' (configurationTransition c c' e e' u)).toLinearMap)
      (transitionDeriv c c' e e' u).toLinearMap
  have hframe' : configurationFrame c' (configurationBulkPoint c u) e'
      (configurationBoundaryPoint e u) =
      ⇑(chartTangent c' e' (configurationTransition c c' e e' u)) ∘
        ⇑(configurationBasis n k m) := by
    rw [← hframe, h1, h2]
  simp only [chartCoefficient, h1, h2]
  rw [hΩ', configurationSign_eq_transition oM oN hu, hΩ, hframe', ← sign_mul_self,
    Complex.real_smul, Complex.real_smul]
  push_cast
  ring

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
/-- The coordinates in a product of charts form a measurable set. -/
theorem measurableSet_configurationBox : MeasurableSet (configurationBox (n := n) c e) := by
  have h : configurationBox (n := n) c e =
      (univ.pi fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).target) ×ˢ
        univ.pi fun b => (extChartAt (𝓡 n) (e b)).target := by
    ext u
    simp [configurationBox]
  rw [h]
  exact (MeasurableSet.univ_pi fun v => Manifold.measurableSet_extChartAt_target _ (c v)).prod
    (MeasurableSet.univ_pi fun b => Manifold.measurableSet_extChartAt_target _ (e b))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
theorem continuousOn_configurationBulkPoint (v : Fin k) :
    ContinuousOn (fun u : ConfigurationVector n k m => configurationBulkPoint c u v)
      (configurationBox c e) :=
  (continuousOn_extChartAt_symm (c v)).comp
    ((continuous_apply v).comp continuous_fst).continuousOn fun _ hu => hu.1 v

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
theorem continuousOn_configurationBoundaryPoint (b : Fin m) :
    ContinuousOn (fun u : ConfigurationVector n k m => configurationBoundaryPoint e u b)
      (configurationBox c e) :=
  (continuousOn_extChartAt_symm (e b)).comp
    ((continuous_apply b).comp continuous_snd).continuousOn fun _ hu => hu.2 b

omit [CompactSpace M] [CompactSpace N] [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates of distinct points of an overlap form a measurable set. -/
theorem measurableSet_target_inter_overlap :
    MeasurableSet (configurationTarget (n := n) c e ∩ configurationOverlap c c' e e') := by
  have hbox := measurableSet_configurationBox (n := n) (c := c) (e := e)
  have h : configurationTarget (n := n) c e ∩ configurationOverlap c c' e e' =
      ({u | u ∈ configurationBox c e ∧ Function.Injective (configurationBulkPoint c u)} ∩
        {u | u ∈ configurationBox c e ∧ Function.Injective (configurationBoundaryPoint e u)}) ∩
      ((⋂ v, {u | u ∈ configurationBox c e →
          configurationBulkPoint c u v ∈ (extChartAt (𝓡∂ (n + 1)) (c' v)).source}) ∩
        ⋂ b, {u | u ∈ configurationBox c e →
          configurationBoundaryPoint e u b ∈ (extChartAt (𝓡 n) (e' b)).source}) := by
    ext u
    simp only [mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.2.1, h.1.2.2.1⟩, h.2.1, h.1.2.2.2⟩, fun v _ => h.2.2.1 v,
      fun b _ => h.2.2.2 b⟩, fun h => ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2.2⟩, h.1.1.1,
      fun v => h.2.1 v h.1.1.1, fun b => h.2.2 b h.1.1.1⟩⟩
  rw [h]
  refine ((measurableSet_injective hbox _ continuousOn_configurationBulkPoint).inter
    (measurableSet_injective hbox _ continuousOn_configurationBoundaryPoint)).inter
      ((MeasurableSet.iInter fun v => ?_).inter (MeasurableSet.iInter fun b => ?_))
  · convert hbox.compl.union (measurableSet_inter_preimage hbox
      (continuousOn_configurationBulkPoint v)
      (isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) (c' v))) using 1
    ext u
    by_cases hu : u ∈ configurationBox c e <;> simp [hu]
  · convert hbox.compl.union (measurableSet_inter_preimage hbox
      (continuousOn_configurationBoundaryPoint b)
      (isOpen_extChartAt_source (I := 𝓡 n) (e' b))) using 1
    ext u
    by_cases hu : u ∈ configurationBox c e <;> simp [hu]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
theorem configurationTarget_eq :
    configurationTarget (n := n) c e = {u | u ∈ configurationBox c e ∧
      Function.Injective (configurationBulkPoint c u) ∧
      Function.Injective (configurationBoundaryPoint e u)} := by
  ext u
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [CompactSpace M] [CompactSpace N] in
/-- The coordinates of configurations of distinct points form a measurable set. -/
theorem measurableSet_target : MeasurableSet (configurationTarget (n := n) c e) := by
  have h := measurableSet_target_inter_overlap (n := n) (c := c) (e := e) (c' := c) (e' := e)
  rwa [inter_eq_left.2 fun u hu => ?_] at h
  exact ⟨⟨hu.1, hu.2.1⟩, fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v),
    fun b => (extChartAt (𝓡 n) (e b)).map_target (hu.2.1 b)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
theorem image_configurationTransition :
    configurationTransition c c' e e' ''
        (configurationTarget (n := n) c e ∩ configurationOverlap c c' e e') =
      configurationTarget c' e' ∩ configurationOverlap c' c e' e := by
  have key : ∀ {c c' : Fin k → M} {e e' : Fin m → N},
      configurationTransition c c' e e' ''
          (configurationTarget (n := n) c e ∩ configurationOverlap c c' e e') ⊆
        configurationTarget c' e' ∩ configurationOverlap c' c e' e := by
    rintro c c' e e' _ ⟨u, ⟨hu, huo⟩, rfl⟩
    obtain ⟨hm, h1, h2, -⟩ := configurationTransition_mem huo
    rw [configurationTarget_eq] at hu ⊢
    exact ⟨⟨hm.1, h1 ▸ hu.2.1, h2 ▸ hu.2.2⟩, hm⟩
  refine key.antisymm fun u hu => ?_
  exact ⟨_, key (mem_image_of_mem _ hu), (configurationTransition_mem hu.2).2.2.2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N] in
theorem injOn_configurationTransition :
    InjOn (configurationTransition c c' e e') (configurationOverlap (n := n) c c' e e') :=
  fun u hu u' hu' h => by
    rw [← (configurationTransition_mem hu).2.2.2, ← (configurationTransition_mem hu').2.2.2, h]

omit [CompactSpace M] [CompactSpace N] in
/-- **The change of coordinates** for a form that vanishes off the common domain of two products
of charts: integrability and integral agree. -/
theorem setIntegral_chartCoefficient_change (hF : IsTopForm F)
    (hsupp : ∀ x y, ¬(IsInCharts (n := n) c e x y ∧ IsInCharts (n := n) c' e' x y) →
      ∀ w, F x y w = 0) :
    (IntegrableOn (chartCoefficient oM oN F c e) (configurationTarget c e) ↔
      IntegrableOn (chartCoefficient oM oN F c' e') (configurationTarget c' e')) ∧
    ∫ u in configurationTarget c e, chartCoefficient oM oN F c e u =
      ∫ u in configurationTarget c' e', chartCoefficient oM oN F c' e' u := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  let S := configurationTarget (n := n) c e ∩ configurationOverlap c c' e e'
  have hzero : ∀ {c c' : Fin k → M} {e e' : Fin m → N},
      (∀ x y, ¬(IsInCharts (n := n) c e x y ∧ IsInCharts (n := n) c' e' x y) →
        ∀ w, F x y w = 0) →
      ∀ u ∈ configurationTarget c e \ (configurationTarget c e ∩ configurationOverlap c c' e e'),
        chartCoefficient oM oN F c e u = 0 := by
    rintro c c' e e' h u ⟨hu, hnu⟩
    rw [chartCoefficient, h _ _ (fun hh => hnu ⟨hu, ⟨hu.1, hu.2.1⟩, hh.2⟩), mul_zero]
  have hsupp' : ∀ x y, ¬(IsInCharts (n := n) c' e' x y ∧ IsInCharts (n := n) c e x y) →
      ∀ w, F x y w = 0 := fun x y h => hsupp x y fun hh => h ⟨hh.2, hh.1⟩
  have hd : ∀ u ∈ S, HasFDerivWithinAt (configurationTransition c c' e e')
      (transitionDeriv c c' e e' u) S u := fun u hu =>
    (hasFDerivWithinAt_configurationTransition hu.2).mono fun _ hx => hx.2.1
  have hinj := (injOn_configurationTransition (c := c) (c' := c') (e := e) (e' := e')).mono
    (inter_subset_right : S ⊆ _)
  have hmeas := measurableSet_target_inter_overlap (n := n) (c := c) (e := e) (c' := c') (e' := e')
  have heq : EqOn (fun u => |(transitionDeriv c c' e e' u).det| •
      chartCoefficient oM oN F c' e' (configurationTransition c c' e e' u))
      (chartCoefficient oM oN F c e) S := fun u hu => (chartCoefficient_transition hF hu.2).symm
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas hd hinj
    (chartCoefficient oM oN F c' e')
  have hint := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hd hinj
    (chartCoefficient oM oN F c' e')
  rw [image_configurationTransition] at hiff hint
  rw [integrableOn_congr_fun heq hmeas] at hiff
  rw [setIntegral_congr_fun hmeas heq] at hint
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · exact (hiff.2 (h.mono_set inter_subset_left)).of_forall_sdiff_eq_zero measurableSet_target
      (hzero hsupp')
  · exact (hiff.1 (h.mono_set inter_subset_left)).of_forall_sdiff_eq_zero measurableSet_target
      (hzero hsupp)
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target inter_subset_left
        (hzero hsupp),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target inter_subset_left
        (hzero hsupp')]
    exact hint.symm

/-- The weight of the partitions of unity at a configuration. -/
def partitionWeight (ce : (Fin k → M) × (Fin m → N)) (x : Fin k → M) (y : Fin m → N) : ℝ :=
  (∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (ce.1 v) (x v)) *
    ∏ b, (Manifold.chartPartition (𝓡 n) N).1 (ce.2 b) (y b)

theorem configurationIntegrand_eq_chartCoefficient (ce : (Fin k → M) × (Fin m → N)) :
    configurationIntegrand oM oN F ce.1 ce.2 =
      chartCoefficient oM oN (fun x y w => (partitionWeight (n := n) ce x y : ℂ) * F x y w)
        ce.1 ce.2 := by
  funext u
  change ((partitionWeight (n := n) ce (configurationBulkPoint ce.1 u)
      (configurationBoundaryPoint ce.2 u) *
    configurationSign oM oN ce.1 (configurationBulkPoint ce.1 u) ce.2
      (configurationBoundaryPoint ce.2 u) : ℝ) : ℂ) * _ = _ * ((_ : ℂ) * _)
  push_cast
  rw [← mul_assoc, mul_comm (configurationSign oM oN ce.1 _ ce.2 _ : ℂ)]
  rfl

variable (n k m M N) in
/-- Finitely many products of charts carry all the weight. -/
theorem exists_finset_partitionWeight :
    ∃ S : Finset ((Fin k → M) × (Fin m → N)),
      (∀ ce ∉ S, ∀ x y, partitionWeight (n := n) ce x y = 0) ∧
      ∀ x y, ∑ ce ∈ S, partitionWeight (n := n) ce x y = 1 := by
  classical
  set ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) M).1
  set τ := (Manifold.chartPartition (𝓡 n) N).1
  set SM := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset
  set SN := (τ.locallyFinite.finite_nonempty_of_compact).toFinset
  have hM : ∀ (z x : M), z ∉ SM → ρ z x = 0 := fun z x hz => by
    by_contra h
    exact hz ((Set.Finite.mem_toFinset _).2 ⟨x, h⟩)
  have hN : ∀ (z x : N), z ∉ SN → τ z x = 0 := fun z x hz => by
    by_contra h
    exact hz ((Set.Finite.mem_toFinset _).2 ⟨x, h⟩)
  have hM1 : ∀ x : M, ∑ z ∈ SM, ρ z x = 1 := fun x => by
    rw [← finsum_eq_sum_of_support_subset _ fun z hz => by_contra fun h => hz (hM z x h)]
    exact ρ.sum_eq_one (mem_univ x)
  have hN1 : ∀ x : N, ∑ z ∈ SN, τ z x = 1 := fun x => by
    rw [← finsum_eq_sum_of_support_subset _ fun z hz => by_contra fun h => hz (hN z x h)]
    exact τ.sum_eq_one (mem_univ x)
  refine ⟨Fintype.piFinset (fun _ : Fin k => SM) ×ˢ Fintype.piFinset (fun _ : Fin m => SN),
    fun ce hce x y => ?_, fun x y => ?_⟩
  · simp only [Finset.mem_product, Fintype.mem_piFinset, not_and_or, not_forall] at hce
    rcases hce with ⟨v, hv⟩ | ⟨b, hb⟩
    · rw [partitionWeight, Finset.prod_eq_zero (Finset.mem_univ v) (hM _ _ hv), zero_mul]
    · rw [partitionWeight, Finset.prod_eq_zero (f := fun b => τ (ce.2 b) (y b))
        (Finset.mem_univ b) (hN _ _ hb), mul_zero]
  · rw [Finset.sum_product]
    simp only [partitionWeight, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.prod_univ_sum (fun _ : Fin k => SM) fun v z => ρ z (x v),
      ← Finset.prod_univ_sum (fun _ : Fin m => SN) fun b z => τ z (y b)]
    simp [hM1, hN1]

/-- In a product of charts without weight there is nothing to integrate. -/
theorem configurationIntegrand_eq_zero {ce : (Fin k → M) × (Fin m → N)}
    (h : ∀ x y, partitionWeight (n := n) ce x y = 0) (u : ConfigurationVector n k m) :
    configurationIntegrand oM oN F ce.1 ce.2 u = 0 := by
  rw [configurationIntegrand_eq_chartCoefficient]
  simp [chartCoefficient, h]

/-- The integral of an integrable form is the sum over the products of charts with weight. -/
theorem configurationIntegral_eq_sum (hF : IsConfigurationIntegrable oM oN F)
    {S : Finset ((Fin k → M) × (Fin m → N))}
    (hS : ∀ ce ∉ S, ∀ x y, partitionWeight (n := n) ce x y = 0) :
    configurationIntegral oM oN F = ∑ ce ∈ S,
      ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 u := by
  rw [Supplements.configurationIntegral_eq_finsum hF]
  refine finsum_eq_sum_of_support_subset _ fun ce hce => ?_
  by_contra h
  exact hce (setIntegral_eq_zero_of_forall_eq_zero fun u _ =>
    configurationIntegrand_eq_zero (hS ce h) u)

/-- The weight vanishes off the domain of its charts. -/
theorem partitionWeight_eq_zero {ce : (Fin k → M) × (Fin m → N)} {x : Fin k → M} {y : Fin m → N}
    (h : ¬IsInCharts (n := n) ce.1 ce.2 x y) : partitionWeight (n := n) ce x y = 0 := by
  simp only [IsInCharts, not_and_or, not_forall] at h
  rcases h with ⟨v, hv⟩ | ⟨b, hb⟩
  · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _
    by_contra h
    refine hv ?_
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡∂ (n + 1)) M).2 _ (subset_tsupport _ h)
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    by_contra h
    refine hb ?_
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) N).2 _ (subset_tsupport _ h)

/-- **A form that lives in one product of charts**: it is integrable there and its integral over
configurations is the integral in these coordinates. -/
theorem configurationIntegral_eq_chart (hF : IsTopForm F)
    (hint : IsConfigurationIntegrable oM oN F) (c : Fin k → M) (e : Fin m → N)
    (hsupp : ∀ x y, ¬IsInCharts (n := n) c e x y → ∀ w, F x y w = 0) :
    IntegrableOn (chartCoefficient oM oN F c e) (configurationTarget c e) ∧
      configurationIntegral oM oN F =
        ∫ u in configurationTarget c e, chartCoefficient oM oN F c e u := by
  obtain ⟨S, hS, hS1⟩ := exists_finset_partitionWeight n k m M N
  let Fw : (Fin k → M) × (Fin m → N) → (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ :=
    fun ce x y w => (partitionWeight (n := n) ce x y : ℂ) * F x y w
  have hFw : ∀ ce, IsTopForm (Fw ce) := fun ce x y => by
    obtain ⟨Ω, hΩ⟩ := hF x y
    exact ⟨(partitionWeight (n := n) ce x y : ℂ) • Ω, fun w => by
      simp only [AlternatingMap.smul_apply, smul_eq_mul, Fw, hΩ]⟩
  have hchange : ∀ ce, (IntegrableOn (chartCoefficient oM oN (Fw ce) c e)
      (configurationTarget c e)) ∧
      ∫ u in configurationTarget c e, chartCoefficient oM oN (Fw ce) c e u =
        ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 u := by
    intro ce
    have h := setIntegral_chartCoefficient_change (oM := oM) (oN := oN) (c := c) (e := e)
      (c' := ce.1) (e' := ce.2) (hFw ce) fun x y hxy w => by
        rcases not_and_or.1 hxy with h | h
        · simp [Fw, hsupp x y h w]
        · simp [Fw, partitionWeight_eq_zero h]
    rw [← configurationIntegrand_eq_chartCoefficient] at h
    exact ⟨h.1.2 (hint.2 ce.1 ce.2), h.2⟩
  have hsum : chartCoefficient oM oN F c e = fun u =>
      ∑ ce ∈ S, chartCoefficient oM oN (Fw ce) c e u := funext fun u => by
    simp only [chartCoefficient, Fw, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, hS1, Complex.ofReal_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact integrable_finsetSum _ fun ce _ => (hchange ce).1
  · rw [hsum, integral_finsetSum _ fun ce _ => (hchange ce).1,
      configurationIntegral_eq_sum hint hS]
    exact Finset.sum_congr rfl fun ce _ => (hchange ce).2.symm

/-- The integral over configurations of a finite sum of integrable forms. -/
theorem configurationIntegral_finsetSum {J : Type*} (T : Finset J)
    (H : J → (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hH : ∀ j ∈ T, IsConfigurationIntegrable oM oN (H j)) :
    IsConfigurationIntegrable oM oN (fun x y w => ∑ j ∈ T, H j x y w) ∧
      configurationIntegral oM oN (fun x y w => ∑ j ∈ T, H j x y w) =
        ∑ j ∈ T, configurationIntegral oM oN (H j) := by
  obtain ⟨S, hS, -⟩ := exists_finset_partitionWeight n k m M N
  have hlin : ∀ c e, configurationIntegrand oM oN (fun x y w => ∑ j ∈ T, H j x y w) c e =
      fun u => ∑ j ∈ T, configurationIntegrand oM oN (H j) c e u := fun c e => funext fun u => by
    simp only [configurationIntegrand, Finset.mul_sum]
  have hsum : IsConfigurationIntegrable oM oN (fun x y w => ∑ j ∈ T, H j x y w) :=
    ⟨.sum fun j hj => (hH j hj).1, fun c e => by
      rw [hlin]
      exact integrable_finsetSum _ fun j hj => (hH j hj).2 c e⟩
  refine ⟨hsum, ?_⟩
  rw [configurationIntegral_eq_sum hsum hS,
    Finset.sum_congr rfl fun j hj => configurationIntegral_eq_sum (hH j hj) hS, Finset.sum_comm]
  simp only [hlin]
  exact Finset.sum_congr rfl fun ce _ => integral_finsetSum _ fun j hj => (hH j hj).2 _ _

end Integral

end BVBFV
