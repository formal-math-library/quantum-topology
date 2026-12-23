/-
Stokes' theorem for forms with compact support in the configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationDifferential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Stokes' theorem away from the faces

A field of forms of degree one less than the dimension which vanishes off a closed set of
configurations with interior distinct bulk points has an integrable differential of integral zero.
Boundary points may coincide when the boundary has positive dimension, such configurations being
negligible.

## Main results

* `BVBFV.integral_extDeriv_eq_zero_of_hasCompactSupport`: the statement in coordinates.
* `BVBFV.configurationIntegral_congr`: only distinct points with interior bulk points count.
* `BVBFV.configurationIntegral_configurationDifferential`: the statement on configurations.
* `BVBFV.configurationIntegral_smul_stokes`: integration by parts against a scalar weight.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- In coordinates the exterior derivative of a form with compact support has integral zero. -/
theorem integral_extDeriv_eq_zero_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {q : ℕ} {h : E → E [⋀^Fin q]→L[ℝ] ℝ} (hd : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (w : Fin (q + 1) → E) :
    ∫ u, _root_.extDeriv h u w ∂μ = 0 := by
  have hdiff : Differentiable ℝ h := hd.differentiable (by simp)
  have hg : ∀ i : Fin (q + 1), ContDiff ℝ 1 (fun u => h u (i.removeNth w)) := fun i =>
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth w)).contDiff.comp hd
  have hgc : ∀ i : Fin (q + 1), HasCompactSupport (fun u => h u (i.removeNth w)) := fun i =>
    hc.comp_left (g := fun a : E [⋀^Fin q]→L[ℝ] ℝ => a (i.removeNth w)) rfl
  have hint : ∀ i : Fin (q + 1),
      Integrable (fun u => fderiv ℝ (fun u => h u (i.removeNth w)) u (w i)) μ := fun i =>
    (((hg i).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hgc i).fderiv_apply ℝ (w i))
  simp only [fun u => extDeriv_apply (hdiff u) w, zsmul_eq_mul]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (v := w i)
    (f := fun _ : E => (1 : ℝ)) (g := fun u => h u (i.removeNth w))
    (by simp) (by simpa using hint i)
    (by simpa using (hg i).continuous.integrable_of_hasCompactSupport (hgc i))
    (fun _ _ => differentiableAt_const _) (fun x _ => (hg i).differentiable (by simp) x)
  simp only [one_smul, fderiv_fun_const, Pi.zero_apply, zero_apply,
    zero_smul, integral_zero, neg_zero] at h0
  rw [integral_const_mul, h0, mul_zero]

variable {n k m q : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {η : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ}
  {K : Set ((Fin k → M) × (Fin m → N))}

/-- A field that vanishes off a closed set of configurations of distinct points is smooth at all
interior coordinates once it is smooth at those of distinct points. -/
theorem contDiffAt_configurationReading_of_support (hK : IsClosed K)
    (hKgood : ∀ p ∈ K, Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hsupp : ∀ x y, (x, y) ∉ K → η x y = 0)
    (hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading η c e) u)
    {c : Fin k → M} {e : Fin m → N} {u : ConfigurationVector n k m}
    (hu : IsInteriorCoordinate c e u) : ContDiffAt ℝ 1 (configurationReading η c e) u := by
  by_cases h : (configurationBulkPoint c u, configurationBoundaryPoint e u) ∈ K
  · exact hη c e u hu (hKgood _ h).1 (hKgood _ h).2.1
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun u : ConfigurationVector n k m =>
        (configurationBulkPoint c u, configurationBoundaryPoint e u)) u :=
      (continuousAt_pi.2 fun v => (contMDiffAt_configurationBulkPoint hu v).continuousAt).prodMk
        (continuousAt_pi.2 fun b =>
          (contMDiffAt_configurationBoundaryPoint hu b).continuousAt)
    filter_upwards [hcont.eventually_mem (hK.isOpen_compl.mem_nhds h)] with u' hu'
    ext w
    simp [configurationReading, hsupp _ _ hu']

/-- The value of the differential on a frame of charts is the derivative of the reading. -/
theorem configurationDifferential_frame (hK : IsClosed K)
    (hKgood : ∀ p ∈ K, Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hsupp : ∀ x y, (x, y) ∉ K → η x y = 0)
    (hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading η c e) u)
    (hq : q + 1 = k * (n + 1) + m * n)
    {c : Fin k → M} {e : Fin m → N} {u : ConfigurationVector n k m}
    (hu : IsInteriorCoordinate c e u) :
    configurationDifferential η (configurationBulkPoint c u) (configurationBoundaryPoint e u)
        (configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) ∘
          Fin.cast hq) =
      _root_.extDeriv (configurationReading η c e) u
        (⇑(configurationBasis n k m) ∘ Fin.cast hq) := by
  have hd : DifferentiableAt ℝ (configurationReading η (configurationBulkPoint c u)
      (configurationBoundaryPoint e u))
      (configurationCoordinates (configurationBulkPoint c u) (configurationBoundaryPoint e u)) :=
    (contDiffAt_configurationReading_of_support hK hKgood hsupp hη
      (isInteriorCoordinate_configurationCoordinates (x := configurationBulkPoint c u)
        (configurationBoundaryPoint e u)
        fun v => isInteriorPoint_symm_of_pos (hu.1 v).1 (hu.1 v).2)).differentiableAt (by simp)
  rw [extDeriv_configurationReading hu hd]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact (configurationFrame_eq_chartTangent c e u _).trans
    (congrArg (chartTangent c e u) (configurationBasis_apply _).symm)

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The sign of the frames of a product of charts is continuous at interior coordinates. -/
theorem continuousOn_configurationSign (c : Fin k → M) (e : Fin m → N) :
    ContinuousOn (fun u : ConfigurationVector n k m => configurationSign oM oN c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u))
      {u | IsInteriorCoordinate c e u} := by
  refine (continuousOn_finsetProd _ fun v _ => ?_).mul (continuousOn_finsetProd _ fun b _ => ?_)
  · have h := (continuousOn_frameSign_tangentCoordChange (𝓡∂ (n + 1)) oM (c v)
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp
      (f := fun u => configurationBulkPoint c u v) (s := {u | IsInteriorCoordinate c e u})
      (fun u (hu : IsInteriorCoordinate c e u) =>
        (contMDiffAt_configurationBulkPoint hu v).continuousAt.continuousWithinAt)
      fun u hu => (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v).1
    simpa [Function.comp_def] using h
  · have h := (continuousOn_frameSign_tangentCoordChange (𝓡 n) oN (e b)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp
      (f := fun u => configurationBoundaryPoint e u b) (s := {u | IsInteriorCoordinate c e u})
      (fun u (hu : IsInteriorCoordinate c e u) =>
        (contMDiffAt_configurationBoundaryPoint hu b).continuousAt.continuousWithinAt)
      fun u hu => (extChartAt (𝓡 n) (e b)).map_target (hu.2 b)
    simpa [Function.comp_def] using h

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Near interior coordinates the sign of the frames does not change. -/
theorem eventually_configurationSign_eq {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) :
    ∀ᶠ u' in 𝓝 u,
      configurationSign oM oN c (configurationBulkPoint c u') e
          (configurationBoundaryPoint e u') =
        configurationSign oM oN c (configurationBulkPoint c u) e
          (configurationBoundaryPoint e u) := by
  have habs : ∀ u : ConfigurationVector n k m, |configurationSign oM oN c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u)| = 1 := fun u => by
    rw [configurationSign, abs_mul, Finset.abs_prod, Finset.abs_prod]
    exact (congrArg₂ (· * ·) (Finset.prod_eq_one fun v _ => abs_frameSign _ _)
      (Finset.prod_eq_one fun b _ => abs_frameSign _ _)).trans (one_mul 1)
  have hc := (continuousOn_configurationSign (oM := oM) (oN := oN) c e u hu).continuousAt
    (eventually_isInteriorCoordinate hu)
  filter_upwards [hc.eventually_mem (Metric.ball_mem_nhds _ one_pos)] with u' h'
  rw [Metric.mem_ball, Real.dist_eq] at h'
  rcases abs_choice (configurationSign oM oN c (configurationBulkPoint c u') e
      (configurationBoundaryPoint e u')) with a | a <;>
    rcases abs_choice (configurationSign oM oN c (configurationBulkPoint c u) e
      (configurationBoundaryPoint e u)) with b | b <;>
    rw [habs] at a b <;> [linarith; skip; skip; linarith] <;>
    (exfalso; rw [abs_lt] at h'; linarith)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [T2Space N] in
/-- The coordinates of a closed set of configurations in a product of charts form a compact set. -/
theorem exists_compact_coordinates {c : Fin k → M} {e : Fin m → N} (hK : IsClosed K)
    (hc : ∀ p ∈ K, IsInCharts (n := n) c e p.1 p.2) :
    ∃ Q : Set (ConfigurationVector n k m), IsCompact Q ∧
      (∀ u ∈ Q, u ∈ configurationBox c e ∧
        (configurationBulkPoint c u, configurationBoundaryPoint e u) ∈ K) ∧
      ∀ u ∈ configurationBox c e,
        (configurationBulkPoint c u, configurationBoundaryPoint e u) ∈ K → u ∈ Q := by
  let C : (Fin k → M) × (Fin m → N) → ConfigurationVector n k m := fun p =>
    (fun v => extChartAt (𝓡∂ (n + 1)) (c v) (p.1 v), fun b => extChartAt (𝓡 n) (e b) (p.2 b))
  refine ⟨C '' K, hK.isCompact.image_of_continuousOn ?_, ?_, fun u hu h => ⟨_, h, ?_⟩⟩
  · refine ContinuousOn.prodMk (continuousOn_pi.2 fun v => ?_) (continuousOn_pi.2 fun b => ?_)
    · exact (continuousOn_extChartAt (c v)).comp
        ((continuous_apply v).comp continuous_fst).continuousOn fun p hp => (hc p hp).1 v
    · exact (continuousOn_extChartAt (e b)).comp
        ((continuous_apply b).comp continuous_snd).continuousOn fun p hp => (hc p hp).2 b
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).map_source ((hc p hp).1 v),
      fun b => (extChartAt (𝓡 n) (e b)).map_source ((hc p hp).2 b)⟩, ?_⟩
    rw [show configurationBulkPoint c (C p) = p.1 from
      funext fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).left_inv ((hc p hp).1 v),
      show configurationBoundaryPoint e (C p) = p.2 from
      funext fun b => (extChartAt (𝓡 n) (e b)).left_inv ((hc p hp).2 b)]
    exact hp
  · exact Prod.ext (funext fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hu.1 v))
      (funext fun b => (extChartAt (𝓡 n) (e b)).right_inv (hu.2 b))

omit [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Coordinates in a box of interior points are interior coordinates. -/
theorem isInteriorCoordinate_of_isInteriorPoint {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : u ∈ configurationBox c e)
    (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (configurationBulkPoint c u v)) :
    IsInteriorCoordinate c e u := by
  refine ⟨fun v => ⟨hu.1 v, ?_⟩, hu.2⟩
  have hnn := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (c v) (hu.1 v)
  rw [range_modelWithCornersEuclideanHalfSpace] at hnn
  refine lt_of_le_of_ne hnn fun h => ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (hint v) ((extChartAt_apply_zero_eq_zero_iff
      ((extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v))).1 ?_)
  show extChartAt (𝓡∂ (n + 1)) (c v) ((extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)) 0 = 0
  rw [(extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hu.1 v)]
  exact h.symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [CompactSpace N] [T2Space N] in
/-- On a boundary of positive dimension almost all coordinates give distinct boundary points. -/
theorem ae_injective_boundaryPoint (c : Fin k → M) (e : Fin m → N) :
    ∀ᵐ u ∂(volume : Measure (ConfigurationVector n k m)),
      n ≠ 0 → u ∈ configurationBox c e → Injective (configurationBoundaryPoint e u) := by
  by_cases hn : n = 0
  · exact Eventually.of_forall fun u h => absurd hn h
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  have key : ∀ b b' : Fin m, b ≠ b' → ∀ᵐ u ∂(volume : Measure (ConfigurationVector n k m)),
      u ∈ configurationBox c e →
        configurationBoundaryPoint e u b ≠ configurationBoundaryPoint e u b' := by
    intro b b' hb
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      extChartAt (𝓡 n) (e b) ∘ (extChartAt (𝓡 n) (e b')).symm
    let D : Set (ConfigurationVector n k m) := {w | w.2 b = 0 ∧
      w.2 b' ∈ (extChartAt (𝓡 n) (e b')).target ∧
      (extChartAt (𝓡 n) (e b')).symm (w.2 b') ∈ (extChartAt (𝓡 n) (e b)).source}
    let Ψ : ConfigurationVector n k m → ConfigurationVector n k m := fun w =>
      (w.1, Function.update w.2 b (T (w.2 b')))
    have hΨ : DifferentiableOn ℝ Ψ D := by
      intro w hw
      refine DifferentiableAt.differentiableWithinAt (differentiableAt_fst.prodMk
        (differentiableAt_pi.2 fun a => ?_))
      by_cases ha : a = b
      · subst ha
        simp only [update_self]
        have hT : ContDiffAt ℝ ∞ T (w.2 b') := contMDiffAt_iff_contDiffAt.1
          ((contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓡 n)]; exact hw.2.2)).comp _
            ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (e b') _ hw.2.1).contMDiffAt
              ((isOpen_extChartAt_target (e b')).mem_nhds hw.2.1)))
        exact DifferentiableAt.comp (g := T) (f := fun w : ConfigurationVector n k m => w.2 b') w
          (hT.differentiableAt (by simp)) (differentiableAt_pi.1 differentiableAt_snd b')
      · simp only [update_of_ne ha]
        exact differentiableAt_pi.1 differentiableAt_snd a
    have hD : volume D = 0 := by
      let ℓ : ConfigurationVector n k m →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        (LinearMap.proj b).comp (LinearMap.snd ℝ _ _)
      have hne : LinearMap.ker ℓ ≠ ⊤ := fun h => by
        have h1 := congrArg (fun v => v ⟨0, Nat.pos_of_ne_zero hn⟩) (LinearMap.congr_fun
          (LinearMap.ker_eq_top.1 h) ((0, Pi.single b
            (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1)) : ConfigurationVector n k m))
        simp [ℓ] at h1
      exact measure_mono_null (fun w hw => hw.1)
        (Measure.addHaar_submodule (volume : Measure (ConfigurationVector n k m)) _ hne)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΨ hD)]
      with u hu hbox he
    refine hu ⟨(u.1, Function.update u.2 b 0), ⟨update_self .., ?_, ?_⟩, ?_⟩
    · simpa [update_of_ne hb.symm] using hbox.2 b'
    · simp only [update_of_ne hb.symm]
      rw [show (extChartAt (𝓡 n) (e b')).symm (u.2 b') = configurationBoundaryPoint e u b' from rfl,
        ← he]
      exact (extChartAt (𝓡 n) (e b)).map_target (hbox.2 b)
    · refine Prod.ext rfl ?_
      simp only [Ψ, T, update_idem, Function.comp_apply, update_of_ne hb.symm]
      conv_rhs => rw [← update_eq_self b u.2]
      congr 1
      exact (congrArg (extChartAt (𝓡 n) (e b)) he.symm).trans
        ((extChartAt (𝓡 n) (e b)).right_inv (hbox.2 b))
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 fun b' => eventually_imp_distrib_left.2
    fun h => key b b' h]
    with u hu _ hbox b b' he
  exact by_contra fun h => hu b b' h hbox he

/-- **Integrals over configurations see only distinct points with interior bulk points.** -/
theorem configurationIntegral_congr {F F' : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (h : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w, F x y w = F' x y w) :
    (IsConfigurationIntegrable oM oN F ↔ IsConfigurationIntegrable oM oN F') ∧
      configurationIntegral oM oN F = configurationIntegral oM oN F' := by
  have hnull : volume (⋃ v : Fin k, {u : ConfigurationVector n k m | u.1 v 0 = 0}) = 0 :=
    measure_iUnion_null fun v => volume_height_eq_zero v
  have hae : ∀ c e, configurationIntegrand oM oN F c e =ᵐ[volume.restrict
      (configurationTarget c e)] configurationIntegrand oM oN F' c e := by
    intro c e
    filter_upwards [ae_restrict_mem measurableSet_target,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with u hu hu0
    refine congrArg (_ * ·) (h _ _ hu.2.2.1 hu.2.2.2 (fun v => ?_) _)
    have hnn := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (c v) (hu.1 v)
    rw [range_modelWithCornersEuclideanHalfSpace] at hnn
    exact isInteriorPoint_symm_of_pos (hu.1 v)
      (lt_of_le_of_ne hnn fun h0 => hu0 (mem_iUnion.2 ⟨v, h0.symm⟩))
  exact Supplements.configurationIntegral_congr_integrand
    ⟨fun hF => hF.congr fun x y hx hy hi w => (h x y hx hy hi w).symm, fun hF' => hF'.congr h⟩ hae

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The differential of a field is a form of top degree. -/
theorem isTopForm_configurationDifferential
    (η : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ)
    (hq : q + 1 = k * (n + 1) + m * n) : IsTopForm (fun x y w =>
      ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) := fun x y =>
  ⟨(Algebra.linearMap ℝ ℂ).compAlternatingMap
    ((configurationDifferential η x y).toAlternatingMap.domDomCongr (finCongr hq)), fun _ => rfl⟩

/-- The differential of a field with compact support in the configurations is integrable. -/
theorem isConfigurationIntegrable_configurationDifferential (hK : IsClosed K)
    (hKgood : ∀ p ∈ K, Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hsupp : ∀ x y, (x, y) ∉ K → η x y = 0)
    (hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading η c e) u)
    (hq : q + 1 = k * (n + 1) + m * n) :
    IsConfigurationIntegrable oM oN
      (fun x y w => ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) := by
  refine ⟨(isTopForm_configurationDifferential η hq).isConfigurationForm, fun c e => ?_⟩
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  set ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) M).1
  set σ := (Manifold.chartPartition (𝓡 n) N).1
  let T : Set ((Fin k → M) × (Fin m → N)) :=
    K ∩ ((univ.pi fun v => tsupport (ρ (c v))) ×ˢ univ.pi fun b => tsupport (σ (e b)))
  have hT : IsClosed T := hK.inter ((isClosed_set_pi fun v _ => isClosed_tsupport _).prod
    (isClosed_set_pi fun b _ => isClosed_tsupport _))
  have hTc : ∀ p ∈ T, IsInCharts (n := n) c e p.1 p.2 := fun p hp => by
    refine ⟨fun v => ?_, fun b => ?_⟩
    · rw [extChartAt_source]
      exact (Manifold.chartPartition (𝓡∂ (n + 1)) M).2 _ (hp.2.1 v (mem_univ _))
    · rw [extChartAt_source]
      exact (Manifold.chartPartition (𝓡 n) N).2 _ (hp.2.2 b (mem_univ _))
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_compact_coordinates hT hTc
  have hint : ∀ u ∈ Q, IsInteriorCoordinate c e u := fun u hu =>
    isInteriorCoordinate_of_isInteriorPoint (hQ1 u hu).1 (hKgood _ (hQ1 u hu).2.1).2.2
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Q) ?_ measurableSet_target ?_
  · refine ContinuousOn.integrableOn_compact hQ ?_
    have hc1 : ContinuousOn (fun u => partitionWeight (n := n) (c, e) (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) * configurationSign oM oN c (configurationBulkPoint c u)
          e (configurationBoundaryPoint e u)) Q := by
      refine (((continuousOn_finsetProd _ fun v _ => ?_).mul
        (continuousOn_finsetProd _ fun b _ => ?_))).mul
          ((continuousOn_configurationSign c e).mono hint)
      · exact (ρ (c v)).contMDiff.continuous.comp_continuousOn
          ((continuousOn_configurationBulkPoint v).mono fun u hu => (hQ1 u hu).1)
      · exact (σ (e b)).contMDiff.continuous.comp_continuousOn
          ((continuousOn_configurationBoundaryPoint b).mono fun u hu => (hQ1 u hu).1)
    have hc2 : ContinuousOn (fun u => _root_.extDeriv (configurationReading η c e) u
        (⇑(configurationBasis n k m) ∘ Fin.cast hq)) Q := fun u hu => by
      refine ContinuousAt.continuousWithinAt ?_
      exact ((ContinuousAlternatingMap.apply ℝ (ConfigurationVector n k m) ℝ
        (⇑(configurationBasis n k m) ∘ Fin.cast hq)).continuous.comp
          (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
            (ConfigurationVector n k m) ℝ (n := q)).continuous).continuousAt.comp
        ((contDiffAt_configurationReading_of_support hK hKgood hsupp hη (hint u hu)).fderiv_right
          (m := 0) le_rfl).continuousAt
    refine ((Complex.continuous_ofReal.comp_continuousOn hc1).mul
      (Complex.continuous_ofReal.comp_continuousOn hc2)).congr fun u hu => ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [← configurationDifferential_frame hK hKgood hsupp hη hq (hint u hu)]
    rfl
  · rintro u ⟨hu, hnu⟩
    simp only [configurationIntegrand]
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    rw [Ne, Complex.ofReal_eq_zero] at h1 h2
    obtain ⟨hM, hN⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h1).1
    refine hnu (hQ2 u ⟨hu.1, hu.2.1⟩ ⟨?_, fun v _ => ?_, fun b _ => ?_⟩)
    · exact by_contra fun h => h2 (by
        rw [show configurationDifferential η (fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm
            (u.1 v)) (fun b => (extChartAt (𝓡 n) (e b)).symm (u.2 b)) = 0 from
          configurationDifferential_eq_zero hK hsupp h]
        rfl)
    · exact subset_tsupport _ (Finset.prod_ne_zero_iff.1 hM v (Finset.mem_univ _))
    · exact subset_tsupport _ (Finset.prod_ne_zero_iff.1 hN b (Finset.mem_univ _))

/-- Stokes' theorem for a field supported in one product of charts. -/
theorem configurationIntegral_configurationDifferential_of_isInCharts (hK : IsClosed K)
    (hKgood : ∀ p ∈ K, Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hsupp : ∀ x y, (x, y) ∉ K → η x y = 0)
    (hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading η c e) u)
    (hq : q + 1 = k * (n + 1) + m * n) {c : Fin k → M} {e : Fin m → N}
    (hc : ∀ p ∈ K, IsInCharts (n := n) c e p.1 p.2) :
    configurationIntegral oM oN
      (fun x y w => ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) = 0 := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  have hF := isTopForm_configurationDifferential η hq
  have hzero : ∀ x y, (x, y) ∉ K → ∀ w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m,
      ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ) = 0 := fun x y h w => by
    rw [configurationDifferential_eq_zero hK hsupp h]
    simp
  obtain ⟨-, h⟩ := configurationIntegral_eq_chart hF
    (isConfigurationIntegrable_configurationDifferential (oM := oM) (oN := oN) hK hKgood hsupp hη
      hq) c e fun x y hxy => hzero x y fun h' => hxy (hc _ h')
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_compact_coordinates hK hc
  have hint : ∀ u ∈ Q, IsInteriorCoordinate c e u := fun u hu =>
    isInteriorCoordinate_of_isInteriorPoint (hQ1 u hu).1 (hKgood _ (hQ1 u hu).2).2.2
  let s : ConfigurationVector n k m → ℝ := fun u => configurationSign oM oN c
    (configurationBulkPoint c u) e (configurationBoundaryPoint e u)
  let O : Set (ConfigurationVector n k m) := {u | IsInteriorCoordinate c e u}
  let g : ConfigurationVector n k m → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ :=
    O.indicator fun u => s u • configurationReading η c e u
  have hg0 : ∀ u ∉ Q, g u = 0 := fun u hu => by
    by_cases ho : u ∈ O
    · have hp : (configurationBulkPoint c u, configurationBoundaryPoint e u) ∉ K := fun hp =>
        hu (hQ2 u ⟨fun v => (ho.1 v).1, ho.2⟩ hp)
      simp only [g, indicator_of_mem ho]
      ext w
      simp [configurationReading, hsupp _ _ hp]
    · exact indicator_of_notMem ho _
  have hgev : ∀ u ∉ Q, g =ᶠ[𝓝 u] fun _ => 0 := fun u hu => by
    filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hu] with u' hu'
    exact hg0 u' hu'
  have hgO : ∀ u ∈ O, g =ᶠ[𝓝 u] s u • configurationReading η c e := fun u hu => by
    filter_upwards [eventually_isInteriorCoordinate hu,
      eventually_configurationSign_eq (oM := oM) (oN := oN) hu] with u' h' hs
    simp only [g, indicator_of_mem (show u' ∈ O from h'), Pi.smul_apply, s, hs]
  have hgd : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : u ∈ Q
    · exact ((contDiffAt_configurationReading_of_support hK hKgood hsupp hη
        (hint u hu)).const_smul (s u)).congr_of_eventuallyEq (hgO u (hint u hu))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hgev u hu)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro hQ hg0
  set w := ⇑(configurationBasis n k m) ∘ Fin.cast hq
  have hout : ∀ u ∉ Q, _root_.extDeriv g u w = 0 := fun u hu => by
    rw [(hgev u hu).extDeriv_eq, _root_.extDeriv, fderiv_fun_const, Pi.zero_apply,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
    rfl
  have hQt : ∀ᵐ u ∂(volume : Measure (ConfigurationVector n k m)),
      u ∈ Q → u ∈ configurationTarget c e := by
    filter_upwards [ae_injective_boundaryPoint c e] with u hb hu
    rw [configurationTarget_eq]
    refine ⟨(hQ1 u hu).1, (hKgood _ (hQ1 u hu).2).1, ?_⟩
    by_cases hn : n = 0
    · exact (hKgood _ (hQ1 u hu).2).2.1 hn
    · exact hb hn (hQ1 u hu).1
  have heq : EqOn (chartCoefficient oM oN
      (fun x y w => ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) c e)
      (fun u => ((_root_.extDeriv g u w : ℝ) : ℂ)) (configurationTarget c e) := fun u hu => by
    by_cases huQ : u ∈ Q
    · simp only [chartCoefficient, (hgO u (hint u huQ)).extDeriv_eq]
      rw [_root_.extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        configurationDifferential_frame hK hKgood hsupp hη hq (hint u huQ)]
      push_cast
      rfl
    · simp only [chartCoefficient, hout u huQ, Complex.ofReal_zero]
      rw [hzero _ _ (fun hp => huQ (hQ2 u ⟨hu.1, hu.2.1⟩ hp)), mul_zero]
  rw [h, setIntegral_congr_fun measurableSet_target heq,
    setIntegral_eq_integral_of_ae_compl_eq_zero (hQt.mono fun u h hu => by
      rw [hout u fun hq' => hu (h hq'), Complex.ofReal_zero])]
  rw [integral_complex_ofReal, integral_extDeriv_eq_zero_of_hasCompactSupport volume hgd hgc w,
    Complex.ofReal_zero]

/-- **Stokes' theorem away from the faces.** -/
theorem configurationIntegral_configurationDifferential (hK : IsClosed K)
    (hKgood : ∀ p ∈ K, Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hsupp : ∀ x y, (x, y) ∉ K → η x y = 0)
    (hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading η c e) u)
    (hq : q + 1 = k * (n + 1) + m * n) :
    configurationIntegral oM oN
      (fun x y w => ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) = 0 := by
  set ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) M).1
  set σ := (Manifold.chartPartition (𝓡 n) N).1
  obtain ⟨S, hS, hS1⟩ := exists_finset_partitionWeight n k m M N
  let θ : (Fin k → M) × (Fin m → N) → (Fin k → M) → (Fin m → N) →
      ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ :=
    fun ce x y => partitionWeight (n := n) ce x y • η x y
  let Kc : (Fin k → M) × (Fin m → N) → Set ((Fin k → M) × (Fin m → N)) := fun ce =>
    K ∩ ((univ.pi fun v => tsupport (ρ (ce.1 v))) ×ˢ univ.pi fun b => tsupport (σ (ce.2 b)))
  have hKc : ∀ ce, IsClosed (Kc ce) := fun ce =>
    hK.inter ((isClosed_set_pi fun v _ => isClosed_tsupport _).prod
      (isClosed_set_pi fun b _ => isClosed_tsupport _))
  have hθsupp : ∀ ce x y, (x, y) ∉ Kc ce → θ ce x y = 0 := by
    intro ce x y h
    simp only [θ]
    by_cases hp : (x, y) ∈ K
    · have h' : ¬((∀ v, x v ∈ tsupport (ρ (ce.1 v))) ∧ ∀ b, y b ∈ tsupport (σ (ce.2 b))) :=
        fun h' => h ⟨hp, fun v _ => h'.1 v, fun b _ => h'.2 b⟩
      simp only [not_and_or, not_forall] at h'
      rcases h' with ⟨v, hv⟩ | ⟨b, hb⟩
      · rw [partitionWeight, Finset.prod_eq_zero (Finset.mem_univ v)
          (image_eq_zero_of_notMem_tsupport (f := ⇑(ρ (ce.1 v))) hv), zero_mul, zero_smul]
      · rw [partitionWeight, Finset.prod_eq_zero (f := fun b => σ (ce.2 b) (y b))
          (Finset.mem_univ b) (image_eq_zero_of_notMem_tsupport (f := ⇑(σ (ce.2 b))) hb),
          mul_zero, zero_smul]
    · rw [hsupp x y hp, smul_zero]
  have hθ : ∀ ce c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading (θ ce) c e) u := by
    intro ce c e u hu hx hy
    refine ContDiffAt.smul (f := fun u => partitionWeight (n := n) ce
      (configurationBulkPoint c u) (configurationBoundaryPoint e u)) ?_ (hη c e u hu hx hy)
    refine ContDiffAt.mul (contDiffAt_prod fun v _ => ?_) (contDiffAt_prod fun b _ => ?_)
    · exact ((ρ (ce.1 v)).contMDiff.contMDiffAt.comp u
        (contMDiffAt_configurationBulkPoint hu v)).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    · exact ((σ (ce.2 b)).contMDiff.contMDiffAt.comp u
        (contMDiffAt_configurationBoundaryPoint hu b)).contDiffAt.of_le
          (WithTop.coe_le_coe.2 le_top)
  have hθgood : ∀ ce, ∀ p ∈ Kc ce, Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v) := fun ce p hp => hKgood p hp.1
  have hsum : configurationIntegral oM oN
      (fun x y w => ((configurationDifferential η x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) =
      configurationIntegral oM oN (fun x y w => ∑ ce ∈ S,
        ((configurationDifferential (θ ce) x y (w ∘ Fin.cast hq) : ℝ) : ℂ)) := by
    refine (configurationIntegral_congr fun x y hx hy hxi w => ?_).2
    have he : η = fun x y => ∑ ce ∈ S, θ ce x y := funext₂ fun x y => by
      simp only [θ, ← Finset.sum_smul, hS1, one_smul]
    rw [← Complex.ofReal_sum]
    congr 1
    conv_lhs => rw [he]
    obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
    rw [configurationDifferential_finsetSum S θ fun ce _ =>
      ((hθ ce x y _ (isInteriorCoordinate_configurationCoordinates y hxi) (h1.symm ▸ hx)
        fun _ => h2.symm ▸ hy).differentiableAt (by simp))]
    simp
  rw [hsum, (configurationIntegral_finsetSum S
    (fun ce x y w => ((configurationDifferential (θ ce) x y (w ∘ Fin.cast hq) : ℝ) : ℂ))
    fun ce _ => isConfigurationIntegrable_configurationDifferential (hKc ce) (hθgood ce)
      (hθsupp ce) (hθ ce) hq).2]
  refine Finset.sum_eq_zero fun ce _ => ?_
  refine configurationIntegral_configurationDifferential_of_isInCharts (hKc ce) (hθgood ce)
    (hθsupp ce) (hθ ce) hq (c := ce.1) (e := ce.2) fun p hp => ⟨fun v => ?_, fun b => ?_⟩
  · rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡∂ (n + 1)) M).2 _ (hp.2.1 v (mem_univ _))
  · rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) N).2 _ (hp.2.2 b (mem_univ _))

/-- **Integration by parts against a weight** which vanishes near every configuration with equal
bulk points or a bulk point on the boundary; `dφ` is the differential of the weight. -/
theorem configurationIntegral_smul_stokes (φ : (Fin k → M) → (Fin m → N) → ℝ)
    (dφ : (Fin k → M) → (Fin m → N) → ConfigurationVector n k m →L[ℝ] ℝ)
    (hφ0 : ∀ p ∈ tsupport (uncurry φ), Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hφ : ∀ (c : Fin k → M) (e : Fin m → N) (u : ConfigurationVector n k m),
      IsInteriorCoordinate c e u →
      ContDiffAt ℝ 1 (fun u => φ (configurationBulkPoint c u) (configurationBoundaryPoint e u)) u)
    (hdφ : ∀ x y, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      HasFDerivAt (fun u => φ (configurationBulkPoint x u) (configurationBoundaryPoint y u))
        (dφ x y) (configurationCoordinates x y))
    (hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading η c e) u)
    (hq : q + 1 = k * (n + 1) + m * n)
    {Dη : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℝ}
    (hDη : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w, Dη x y w = configurationDifferential η x y (w ∘ Fin.cast hq)) :
    IsConfigurationIntegrable oM oN (fun x y w =>
        (wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
          (0 : Fin 1) (dφ x y)) (η x y) (w ∘ Fin.cast ((Nat.add_comm 1 q).trans hq)) : ℂ) +
          (φ x y : ℂ) * (Dη x y w : ℂ)) ∧
      configurationIntegral oM oN (fun x y w =>
        (wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
          (0 : Fin 1) (dφ x y)) (η x y) (w ∘ Fin.cast ((Nat.add_comm 1 q).trans hq)) : ℂ) +
          (φ x y : ℂ) * (Dη x y w : ℂ)) = 0 := by
  have hsupp : ∀ x y, (x, y) ∉ tsupport (uncurry φ) → φ x y • η x y = 0 := fun x y h => by
    have h' : φ x y = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry φ) h
    rw [h', zero_smul]
  have hθ : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading (fun x y => φ x y • η x y) c e) u :=
    fun c e u hu hx hy => (hφ c e u hu).smul (hη c e u hu hx hy)
  obtain ⟨hi, he⟩ := configurationIntegral_congr (oM := oM) (oN := oN)
    (F := fun x y w => (wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ
        (ConfigurationVector n k m) ℝ (0 : Fin 1) (dφ x y)) (η x y)
          (w ∘ Fin.cast ((Nat.add_comm 1 q).trans hq)) : ℂ) + (φ x y : ℂ) * (Dη x y w : ℂ))
    (F' := fun x y w =>
      ((configurationDifferential (fun x y => φ x y • η x y) x y (w ∘ Fin.cast hq) : ℝ) : ℂ))
    fun x y hx hy hxi w => by
      obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
      rw [configurationDifferential_smul φ (dφ x y) (hdφ x y hxi)
        ((hη x y _ (isInteriorCoordinate_configurationCoordinates y hxi) (h1.symm ▸ hx)
          fun _ => h2.symm ▸ hy).differentiableAt (by simp)), hDη x y hx hy hxi w]
      push_cast
      rfl
  exact ⟨hi.2 (isConfigurationIntegrable_configurationDifferential (isClosed_tsupport _) hφ0
    hsupp hθ hq), he.trans (configurationIntegral_configurationDifferential (isClosed_tsupport _)
      hφ0 hsupp hθ hq)⟩

end BVBFV
