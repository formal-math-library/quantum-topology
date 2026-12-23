/-
The exterior derivative of fields of forms on configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Differentials of fields of forms on configurations

A field of forms on configurations gives at every configuration a form on the product of the
tangent spaces, each point read in its own chart.  Its exterior derivative is taken in the product
of the charts at the configuration itself; in every other product of charts it is the exterior
derivative of the reading there.

## Main definitions

* `BVBFV.configurationReading`: a field read in a product of charts.
* `BVBFV.configurationDifferential`: its exterior derivative.

## Main results

* `BVBFV.extDeriv_configurationReading`: independence of the charts.
* `BVBFV.configurationDifferential_smul`: the Leibniz rule for a scalar weight.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Manifold Manifold.WedgeAlgebra
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m q : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinates of a configuration in the charts at its own points. -/
def configurationCoordinates (x : Fin k → M) (y : Fin m → N) : ConfigurationVector n k m :=
  (fun v => extChartAt (𝓡∂ (n + 1)) (x v) (x v), fun b => extChartAt (𝓡 n) (y b) (y b))

/-- A field of forms on configurations read in a product of charts. -/
def configurationReading
    (η : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ)
    (c : Fin k → M) (e : Fin m → N) (u : ConfigurationVector n k m) :
    ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ :=
  (η (configurationBulkPoint c u) (configurationBoundaryPoint e u)).compContinuousLinearMap
    (chartTangent c e u)

/-- The exterior derivative of a field of forms on configurations, taken in the charts at the
points of the configuration. -/
def configurationDifferential
    (η : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ)
    (x : Fin k → M) (y : Fin m → N) : ConfigurationVector n k m [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  _root_.extDeriv (configurationReading η x y) (configurationCoordinates x y)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The points with the coordinates of a configuration are its points. -/
theorem points_configurationCoordinates (x : Fin k → M) (y : Fin m → N) :
    configurationBulkPoint x (configurationCoordinates (n := n) x y) = x ∧
      configurationBoundaryPoint y (configurationCoordinates (n := n) x y) = y :=
  ⟨funext fun v => extChartAt_to_inv (I := 𝓡∂ (n + 1)) (x v),
    funext fun b => extChartAt_to_inv (I := 𝓡 n) (y b)⟩

/-- At a configuration its own product of charts is read by the identity. -/
theorem chartTangent_configurationCoordinates (x : Fin k → M) (y : Fin m → N) :
    chartTangent x y (configurationCoordinates (n := n) x y) =
      ContinuousLinearMap.id ℝ (ConfigurationVector n k m) := by
  obtain ⟨hx, hy⟩ := points_configurationCoordinates (n := n) x y
  refine ContinuousLinearMap.ext fun w => Prod.ext (funext fun v => ?_) (funext fun b => ?_)
  · simp only [chartTangent, hx]
    exact tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source _)
  · simp only [chartTangent, hy]
    exact tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source _)

omit [IsManifold (𝓡 n) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [TopologicalSpace N] in
/-- A point whose coordinate is off the boundary is an interior point. -/
theorem isInteriorPoint_symm_of_pos {z : M} {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ (extChartAt (𝓡∂ (n + 1)) z).target) (h0 : 0 < w 0) :
    (𝓡∂ (n + 1)).IsInteriorPoint ((extChartAt (𝓡∂ (n + 1)) z).symm w) := by
  refine ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => h0.ne' ?_
  have h := (extChartAt_apply_zero_eq_zero_iff
    ((extChartAt (𝓡∂ (n + 1)) z).map_target hw)).2 hb
  rwa [(extChartAt (𝓡∂ (n + 1)) z).right_inv hw] at h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates of a configuration with interior bulk points are interior coordinates. -/
theorem isInteriorCoordinate_configurationCoordinates {x : Fin k → M} (y : Fin m → N)
    (hx : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    IsInteriorCoordinate x y (configurationCoordinates (n := n) x y) := by
  refine ⟨fun v => ⟨mem_extChartAt_target (x v), ?_⟩, fun b => mem_extChartAt_target (y b)⟩
  have h : extChartAt (𝓡∂ (n + 1)) (x v) (x v) ∈ interior (range (𝓡∂ (n + 1))) := hx v
  rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- Near the coordinates of a configuration the points depend continuously on the coordinates. -/
theorem continuousAt_points_configurationCoordinates (x : Fin k → M) (y : Fin m → N) :
    ContinuousAt (fun u : ConfigurationVector n k m =>
      (configurationBulkPoint x u, configurationBoundaryPoint y u))
      (configurationCoordinates x y) := by
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun v => ?_) (continuousAt_pi.2 fun b => ?_)
  · exact ContinuousAt.comp' (g := (extChartAt (𝓡∂ (n + 1)) (x v)).symm)
      (continuousAt_extChartAt_symm (x v))
      ((continuous_apply v).comp continuous_fst).continuousAt
  · exact ContinuousAt.comp' (g := (extChartAt (𝓡 n) (y b)).symm)
      (continuousAt_extChartAt_symm (y b))
      ((continuous_apply b).comp continuous_snd).continuousAt

/-- The differential vanishes at a configuration outside a closed set off which the field is
zero. -/
theorem configurationDifferential_eq_zero
    {η : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ}
    {K : Set ((Fin k → M) × (Fin m → N))} (hK : IsClosed K)
    (hη : ∀ x y, (x, y) ∉ K → η x y = 0) {x : Fin k → M} {y : Fin m → N} (h : (x, y) ∉ K) :
    configurationDifferential η x y = 0 := by
  obtain ⟨hx, hy⟩ := points_configurationCoordinates (n := n) x y
  have hev : configurationReading η x y =ᶠ[𝓝 (configurationCoordinates x y)] fun _ => 0 := by
    filter_upwards [(continuousAt_points_configurationCoordinates x y).eventually_mem
      (hK.isOpen_compl.mem_nhds (by rw [hx, hy]; exact h))] with u hu
    ext w
    simp [configurationReading, hη _ _ hu]
  rw [configurationDifferential, hev.extDeriv_eq, _root_.extDeriv, fderiv_fun_const,
    Pi.zero_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- Coordinates of an overlap near given interior ones stay in the overlap. -/
theorem eventually_mem_configurationOverlap {c c' : Fin k → M} {e e' : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u)
    (ho : u ∈ configurationOverlap c c' e e') :
    ∀ᶠ u' in 𝓝 u, IsInteriorCoordinate c e u' ∧ u' ∈ configurationOverlap c c' e e' := by
  have h1 : ∀ᶠ u' in 𝓝 u, ∀ v,
      configurationBulkPoint c u' v ∈ (extChartAt (𝓡∂ (n + 1)) (c' v)).source :=
    eventually_all.2 fun v =>
      (contMDiffAt_configurationBulkPoint hu v).continuousAt.eventually_mem
        ((isOpen_extChartAt_source (c' v)).mem_nhds (ho.2.1 v))
  have h2 : ∀ᶠ u' in 𝓝 u, ∀ b,
      configurationBoundaryPoint e u' b ∈ (extChartAt (𝓡 n) (e' b)).source :=
    eventually_all.2 fun b =>
      (contMDiffAt_configurationBoundaryPoint hu b).continuousAt.eventually_mem
        ((isOpen_extChartAt_source (e' b)).mem_nhds (ho.2.2 b))
  filter_upwards [eventually_isInteriorCoordinate hu, h1, h2] with u' a b d
  exact ⟨a, ⟨fun v => (a.1 v).1, a.2⟩, b, d⟩

/-- The change of coordinates is smooth at interior coordinates. -/
theorem contDiffAt_configurationTransition {c c' : Fin k → M} {e e' : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u)
    (ho : u ∈ configurationOverlap c c' e e') :
    ContDiffAt ℝ ∞ (configurationTransition c c' e e') u := by
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun v => ?_) (contDiffAt_pi.2 fun b => ?_)
  · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp
      (g := extChartAt (𝓡∂ (n + 1)) (c' v)) (f := fun u => configurationBulkPoint c u v) u
      (contMDiffAt_extChartAt' ?_) (contMDiffAt_configurationBulkPoint hu v))
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
    exact ho.2.1 v
  · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp
      (g := extChartAt (𝓡 n) (e' b)) (f := fun u => configurationBoundaryPoint e u b) u
      (contMDiffAt_extChartAt' ?_) (contMDiffAt_configurationBoundaryPoint hu b))
    rw [← extChartAt_source (I := 𝓡 n)]
    exact ho.2.2 b

/-- The derivative of the change of coordinates at interior coordinates. -/
theorem fderiv_configurationTransition {c c' : Fin k → M} {e e' : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u)
    (ho : u ∈ configurationOverlap c c' e e') :
    fderiv ℝ (configurationTransition c c' e e') u = transitionDeriv c c' e e' u :=
  ((hasFDerivWithinAt_configurationTransition ho).hasFDerivAt
    ((eventually_isInteriorCoordinate hu).mono fun _ h => ⟨fun v => (h.1 v).1, h.2⟩)).fderiv

variable {η : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ}

/-- **The differential does not depend on the charts.** -/
theorem extDeriv_configurationReading {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u)
    (hη : DifferentiableAt ℝ (configurationReading η (configurationBulkPoint c u)
      (configurationBoundaryPoint e u))
      (configurationCoordinates (configurationBulkPoint c u) (configurationBoundaryPoint e u))) :
    _root_.extDeriv (configurationReading η c e) u =
      (configurationDifferential η (configurationBulkPoint c u)
        (configurationBoundaryPoint e u)).compContinuousLinearMap (chartTangent c e u) := by
  set x := configurationBulkPoint c u with hxd
  set y := configurationBoundaryPoint e u with hyd
  have ho : u ∈ configurationOverlap c x e y :=
    ⟨⟨fun v => (hu.1 v).1, hu.2⟩, fun v => mem_extChartAt_source _,
      fun b => mem_extChartAt_source _⟩
  have hT : configurationTransition c x e y u = configurationCoordinates x y := rfl
  have hev : configurationReading η c e =ᶠ[𝓝 u] fun u' =>
      (configurationReading η x y (configurationTransition c x e y u')).compContinuousLinearMap
        (fderiv ℝ (configurationTransition c x e y) u') := by
    filter_upwards [eventually_mem_configurationOverlap hu ho] with u' h'
    obtain ⟨-, h1, h2, -⟩ := configurationTransition_mem h'.2
    rw [fderiv_configurationTransition h'.1 h'.2]
    ext w
    simp only [configurationReading, h1, h2,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [← chartTangent_transitionDeriv h'.2]
    rfl
  have hd : transitionDeriv c x e y u = chartTangent c e u := by
    have h := chartTangent_transitionDeriv ho
    rw [hT, chartTangent_configurationCoordinates, ContinuousLinearMap.id_comp] at h
    exact h
  rw [hev.extDeriv_eq, _root_.extDeriv_pullback (r := 2) (hT ▸ hη)
    ((contDiffAt_configurationTransition hu ho).of_le (WithTop.coe_le_coe.2 le_top)) (by simp),
    fderiv_configurationTransition hu ho, hd, hT]
  rfl

/-- The differential of a finite sum at a configuration. -/
theorem configurationDifferential_finsetSum {J : Type*} (S : Finset J)
    (θ : J → (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ)
    {x : Fin k → M} {y : Fin m → N}
    (hθ : ∀ j ∈ S, DifferentiableAt ℝ (configurationReading (θ j) x y)
      (configurationCoordinates x y)) :
    configurationDifferential (fun x y => ∑ j ∈ S, θ j x y) x y =
      ∑ j ∈ S, configurationDifferential (θ j) x y := by
  have h : configurationReading (fun x y => ∑ j ∈ S, θ j x y) x y =
      fun u => ∑ j ∈ S, configurationReading (θ j) x y u := by
    funext u
    ext w
    simp [configurationReading]
  simp only [configurationDifferential, h, _root_.extDeriv]
  rw [fderiv_fun_sum hθ, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sum]
  rfl

/-- The alternating sum over a covector and a form is their wedge product. -/
theorem alternatizeUncurryFin_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin (f.smulRight b) v =
      wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) f) b
        (v ∘ Fin.cast (Nat.add_comm 1 q)) := by
  rw [alternatizeUncurryFin_eq_altSum (c := ((q.factorial : ℝ))⁻¹)
      (G := fun w => ⇑((f.smulRight b) w)) (fun w u => eq_smul_altSum ((f.smulRight b) w) u) v,
    wedgeAt_apply, show (v ∘ Fin.cast (Nat.add_comm 1 q)) =
      v ∘ ⇑(finCongr (Nat.add_comm 1 q)) from rfl, altSum_comp_equiv]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  congr 2
  funext u
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 2
  funext i
  exact congrArg u (Fin.ext (by simp))

/-- **The Leibniz rule for a field with a scalar weight.** -/
theorem configurationDifferential_smul (φ : (Fin k → M) → (Fin m → N) → ℝ)
    {x : Fin k → M} {y : Fin m → N} (dφ : ConfigurationVector n k m →L[ℝ] ℝ)
    (hφ : HasFDerivAt (fun u => φ (configurationBulkPoint x u) (configurationBoundaryPoint y u))
      dφ (configurationCoordinates x y))
    (hη : DifferentiableAt ℝ (configurationReading η x y) (configurationCoordinates x y))
    (w : Fin (q + 1) → ConfigurationVector n k m) :
    configurationDifferential (fun x y => φ x y • η x y) x y w =
      wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)
        dφ) (η x y) (w ∘ Fin.cast (Nat.add_comm 1 q)) +
      φ x y * configurationDifferential η x y w := by
  obtain ⟨hx, hy⟩ := points_configurationCoordinates (n := n) x y
  have h : configurationReading (fun x y => φ x y • η x y) x y = fun u =>
      φ (configurationBulkPoint x u) (configurationBoundaryPoint y u) •
        configurationReading η x y u := rfl
  have h0 : configurationReading η x y (configurationCoordinates x y) = η x y := by
    ext v
    simp [configurationReading, hx, hy, chartTangent_configurationCoordinates]
  simp only [configurationDifferential, h, _root_.extDeriv]
  rw [(hφ.fun_smul hη.hasFDerivAt).fderiv, h0, hx, hy,
    ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul, ContinuousAlternatingMap.add_apply,
    alternatizeUncurryFin_smulRight, add_comm]
  rfl

end BVBFV
