/-
Tests for integrals over configurations with boundary points.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral
import Canon.Lemmas.FieldTheory.BVBFV.TopForm
import Canon.Lemmas.Manifold.AngularForm.Data
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.TopFormIntegrable
import Canon.Manifold.Integral
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Interval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for `BVBFV.configurationIntegral`

* the space of no points has the value of the form as integral;
* a single boundary point of a one-point manifold counts with its orientation sign;
* two boundary points cannot both sit at the only point;
* the integral is homogeneous;
* over one point of either manifold it is the usual integral of a form of top degree, and over one
  point of each it is the product of both;
* the partitions of unity do not matter for the integral;
* the coordinates run through the points of `M`, then through those of `N`, and the frame consists
  of the coordinate vectors of the charts;
* two points of a pair are configured in both orders with the product of their orientation signs;
* every form on one boundary point is integrable, and `dx / x` is not integrable over one point of
  the interval;
* integrable values change their sign with the order of the tangent vectors, so the absolute value
  of a form is not integrated;
* neither the partitions of unity nor the orientations matter for integrability;
* over points of a domain of Euclidean space integrability and the integral are those of Lebesgue,
  so the configurations in a ball have a power of its volume, and for two points the order of a
  singularity on the diagonal decides;
* forms that are smooth on compactified configurations and the integrands of Feynman graphs are
  integrable.
-/

namespace Supplements

open BVBFV
open scoped Manifold

variable {n k m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type*}

/-- The absolute value of a form of positive degree is no form, unless it vanishes. -/
theorem not_isConfigurationForm_abs (hd : k * (n + 1) + m * n ≠ 0)
    {α : (Fin k → M) → (Fin m → N) →
      ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ}
    {x : Fin k → M} {y : Fin m → N} (hx : Function.Injective x) (hy : Function.Injective y)
    (hi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) (hα : α x y ≠ 0) :
    ¬ IsConfigurationForm fun x y w => ((|α x y w| : ℝ) : ℂ) := by
  intro h
  obtain ⟨Ω, hΩ : ∀ w, ((|α x y w| : ℝ) : ℂ) = Ω w⟩ := h x y hx hy hi
  refine hα (AlternatingMap.ext fun w => ?_)
  let i : Fin (k * (n + 1) + m * n) := ⟨0, Nat.pos_of_ne_zero hd⟩
  have h1 := Ω.map_update_neg w i (w i)
  rw [Function.update_eq_self, ← hΩ, ← hΩ, AlternatingMap.map_update_neg, Function.update_eq_self,
    abs_neg, self_eq_neg, Complex.ofReal_eq_zero, abs_eq_zero] at h1
  exact h1

end Supplements

namespace BVBFV

noncomputable section

open Supplements MeasureTheory Module Set
open scoped Manifold ContDiff Topology

section

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

variable {oM oN} in
/-- Every form of degree zero is integrable. -/
private theorem isConfigurationIntegrable_of_eq_zero {k m : ℕ} (h : k * (n + 1) + m * n = 0)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    IsConfigurationIntegrable oM oN F := by
  have hsub : Subsingleton (ConfigurationVector n k m) := by
    refine ⟨fun u v => Prod.ext (funext fun a => ?_) (funext fun b => ?_)⟩
    · exact absurd (Nat.add_eq_zero_iff.1 h).1 (Nat.mul_pos a.pos n.succ_pos).ne'
    · ext i
      exact absurd (Nat.add_eq_zero_iff.1 h).2 (Nat.mul_pos b.pos i.pos).ne'
  refine ⟨fun x y _ _ _ => ?_, fun c e => ?_⟩
  · have h0 : ∀ w, F x y w = F x y fun _ => 0 := fun w =>
      congrArg (F x y) (funext fun i => absurd h i.pos.ne')
    exact ⟨{ toFun := fun _ => F x y fun _ => 0
             map_update_add' := fun _ i => absurd h i.pos.ne'
             map_update_smul' := fun _ i => absurd h i.pos.ne'
             map_eq_zero_of_eq' := fun _ i => absurd h i.pos.ne' }, fun w => h0 w⟩
  · have hhaar := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
    have hfin : volume (configurationTarget (n := n) c e) ≠ ⊤ :=
      (Set.subsingleton_of_subsingleton
        (s := configurationTarget (n := n) c e)).isCompact.measure_lt_top.ne
    have hc : configurationIntegrand oM oN F c e =
        fun _ => configurationIntegrand oM oN F c e 0 :=
      funext fun u => congrArg (configurationIntegrand oM oN F c e) (Subsingleton.elim u 0)
    rw [hc]
    exact integrableOn_const hfin

/-- Over the configurations of no points the integral of a form of degree zero is its value. -/
theorem configurationIntegral_no_points
    (F : (Fin 0 → M) → (Fin 0 → N) →
      (Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) → ℂ) :
    configurationIntegral oM oN F =
      F Fin.elim0 Fin.elim0 (fun i => (Fin.cast (by simp) i : Fin 0).elim0) := by
  unfold configurationIntegral
  rw [if_pos (isConfigurationIntegrable_of_eq_zero (by simp) F), finsum_eq_single _
    ((Fin.elim0 : Fin 0 → M), (Fin.elim0 : Fin 0 → N))
    (fun b hb => absurd (Subsingleton.elim _ _) hb)]
  have h1 : configurationTarget (n := n) (M := M) (N := N)
      (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) = univ := by
    refine eq_univ_of_forall fun u => ⟨fun v => v.elim0, fun v => v.elim0, ?_, ?_⟩ <;>
      exact Function.injective_of_subsingleton _
  rw [h1, setIntegral_univ]
  have h2 : ∀ u, configurationIntegrand oM oN F (Fin.elim0 : Fin 0 → M)
      (Fin.elim0 : Fin 0 → N) u =
      F Fin.elim0 Fin.elim0 (fun i => (Fin.cast (by simp) i : Fin 0).elim0) := by
    intro u
    simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, Complex.ofReal_one, one_mul]
    congr 1
    · exact funext fun v => v.elim0
    · exact funext fun v => v.elim0
    · exact funext fun i => (Fin.cast (by simp) i : Fin 0).elim0
  simp only [h2, integral_const]
  simp [Measure.real, Measure.volume_eq_prod, Measure.prod_apply, volume_pi]

/-- The integral is homogeneous. -/
theorem configurationIntegral_const_mul {k m : ℕ} (c : ℂ)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    configurationIntegral oM oN (fun x y w => c * F x y w) =
      c * configurationIntegral oM oN F := by
  have hI : ∀ (a : ℂ) (G : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) (b : Fin k → M)
      (e : Fin m → N), configurationIntegrand oM oN (fun x y w => a * G x y w) b e =
        fun u => a * configurationIntegrand oM oN G b e u := by
    intro a G b e
    funext u
    simp only [configurationIntegrand]
    ring
  have hmul : ∀ (a : ℂ) (G : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ),
      IsConfigurationIntegrable oM oN G →
        IsConfigurationIntegrable oM oN fun x y w => a * G x y w := by
    intro a G hG
    refine ⟨fun x y hx hy hi => ?_, fun b e => ?_⟩
    · obtain ⟨Ω, hΩ⟩ := hG.1 x y hx hy hi
      exact ⟨a • Ω, fun w => congrArg (fun t : ℂ => a * t) (hΩ w)⟩
    · rw [hI a G b e]
      exact Integrable.const_mul (hG.2 b e) a
  by_cases hF : IsConfigurationIntegrable oM oN F
  · unfold configurationIntegral
    rw [if_pos (hmul c F hF), if_pos hF, ← smul_eq_mul c (∑ᶠ _, _), smul_finsum]
    refine finsum_congr fun ce => ?_
    rw [smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
      congrFun (hI c F ce.1 ce.2) u)
  · by_cases hc : c = 0
    · subst hc
      unfold configurationIntegral
      rw [if_neg hF, mul_zero]
      split_ifs
      · exact finsum_eq_zero_of_forall_eq_zero fun ce =>
          setIntegral_eq_zero_of_forall_eq_zero fun u _ =>
            (congrFun (hI 0 F ce.1 ce.2) u).trans (zero_mul _)
      · rfl
    · have hnot : ¬ IsConfigurationIntegrable oM oN fun x y w => c * F x y w := fun h => by
        have h' := hmul c⁻¹ _ h
        simp only [inv_mul_cancel_left₀ hc] at h'
        exact hF h'
      unfold configurationIntegral
      rw [if_neg hnot, if_neg hF, mul_zero]

/-- Adding integrable forms gives an integrable form. -/
theorem isConfigurationIntegrable_add {k m : ℕ}
    {F F' : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) (hF' : IsConfigurationIntegrable oM oN F') :
    IsConfigurationIntegrable oM oN fun x y w => F x y w + F' x y w := by
  refine ⟨fun x y hx hy hi => ?_, fun c e => ?_⟩
  · obtain ⟨Ω, hΩ⟩ := hF.1 x y hx hy hi
    obtain ⟨Ω', hΩ'⟩ := hF'.1 x y hx hy hi
    exact ⟨Ω + Ω', fun w => congrArg₂ (fun s t : ℂ => s + t) (hΩ w) (hΩ' w)⟩
  · refine (Integrable.add (hF.2 c e) (hF'.2 c e)).congr (Filter.Eventually.of_forall fun u => ?_)
    show configurationIntegrand oM oN F c e u + configurationIntegrand oM oN F' c e u =
      configurationIntegrand oM oN (fun x y w => F x y w + F' x y w) c e u
    simp only [configurationIntegrand]
    ring

end

section Point

/-- The one point manifold. -/
abbrev PointManifold : Type := EuclideanSpace ℝ (Fin 0)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)

/-- The point has volume one. -/
theorem volume_univ_pointManifold : (volume : Measure PointManifold) univ = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h]
  simp [volume_pi]

/-- One boundary point on the one-point manifold counts with the sign of the empty frame for the
orientation. -/
theorem configurationIntegral_point (oN : Manifold.Orientation (𝓡 0) PointManifold)
    (F : (Fin 0 → M) → (Fin 1 → PointManifold) →
      (Fin (0 * (0 + 1) + 1 * 0) → ConfigurationVector 0 0 1) → ℂ) :
    configurationIntegral oM oN F =
      (Manifold.frameSign (oN.toFun 0)
          (fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0) : ℂ) *
        F Fin.elim0 (fun _ => 0) (fun i => (Fin.cast (by simp) i : Fin 0).elim0) := by
  unfold configurationIntegral
  rw [if_pos (isConfigurationIntegrable_of_eq_zero (by simp) F), finsum_eq_single _
    ((Fin.elim0 : Fin 0 → M), (fun _ => 0 : Fin 1 → PointManifold))
    (fun b hb => absurd (Subsingleton.elim _ _) hb)]
  have h1 : configurationTarget (n := 0) (M := M) (N := PointManifold)
      (Fin.elim0 : Fin 0 → M)
      (fun _ => 0 : Fin 1 → PointManifold) = univ := by
    refine eq_univ_of_forall fun u =>
      ⟨fun v => v.elim0, fun v => by simp [chartAt_self_eq], ?_, ?_⟩ <;>
      exact Function.injective_of_subsingleton _
  rw [h1, setIntegral_univ]
  have hρ : ∀ c x : PointManifold, (Manifold.chartPartition (𝓡 0) PointManifold).1 c x = 1 := by
    intro c x
    have := (Manifold.chartPartition (𝓡 0) PointManifold).1.sum_eq_one (mem_univ x)
    rw [finsum_eq_single _ c (fun b hb => absurd (Subsingleton.elim b c) hb)] at this
    exact this
  have h2 : ∀ u, configurationIntegrand oM oN F
      (Fin.elim0 : Fin 0 → M)
      (fun _ => 0 : Fin 1 → PointManifold) u =
      (Manifold.frameSign (oN.toFun 0)
          (fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0) : ℂ) *
        F Fin.elim0 (fun _ => 0) (fun i => (Fin.cast (by simp) i : Fin 0).elim0) := by
    intro u
    simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.univ_unique, Finset.prod_singleton, one_mul, hρ]
    congr 2
    · congr 1
      · exact congrArg _ (Subsingleton.elim _ _)
      · exact funext fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0
    · exact funext fun v => v.elim0
    · exact funext fun v => Subsingleton.elim _ _
    · exact funext fun i => (Fin.cast (by simp) i : Fin 0).elim0
  simp only [h2, integral_const]
  simp [Measure.real, Measure.volume_eq_prod, volume_pi]
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Measure.pi_univ]
  simp [volume_univ_pointManifold]

/-- Two boundary points cannot both be the only point. -/
theorem configurationIntegral_two_points (oN : Manifold.Orientation (𝓡 0) PointManifold)
    (F : (Fin 0 → M) → (Fin 2 → PointManifold) →
      (Fin (0 * (0 + 1) + 2 * 0) → ConfigurationVector 0 0 2) → ℂ) :
    configurationIntegral oM oN F = 0 := by
  unfold configurationIntegral
  rw [if_pos (isConfigurationIntegrable_of_eq_zero (by simp) F)]
  refine finsum_eq_zero_of_forall_eq_zero fun ce => ?_
  have h1 : configurationTarget (n := 0) ce.1 ce.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    exact absurd (hu.2.2.2 (a₁ := 0) (a₂ := 1) (Subsingleton.elim _ _)) (by decide)
  rw [h1]; simp

/-- Every form on one boundary point of the one-point manifold is integrable. -/
theorem isConfigurationIntegrable_point (oN : Manifold.Orientation (𝓡 0) PointManifold)
    (F : (Fin 0 → M) → (Fin 1 → PointManifold) →
      (Fin (0 * (0 + 1) + 1 * 0) → ConfigurationVector 0 0 1) → ℂ) :
    IsConfigurationIntegrable oM oN F :=
  isConfigurationIntegrable_of_eq_zero (by simp) F

end Point

section Interval

/-- The unit interval has the dimension `0 + 1`. -/
abbrev intervalCharts : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

attribute [local instance] intervalCharts

/-- The unit interval is smooth. -/
theorem isManifold_intervalCharts : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

attribute [local instance] isManifold_intervalCharts

/-- The sign of a family of vectors has absolute value one. -/
theorem abs_frameSign_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (o : _root_.Orientation ℝ V ι) (v : ι → V) :
    |Manifold.frameSign o v| = 1 := by
  unfold Manifold.frameSign
  split_ifs <;> simp

/-- The inverse of the chart of the interval at a point other than `1` sends a coordinate in
`[0, 1)` to itself. -/
theorem extChartAt_left_symm {x : unitInterval} (hx : (x : ℝ) < 1)
    {v : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ v 0) (h1 : v 0 < 1) :
    v ∈ (extChartAt (𝓡∂ 1) x).target ∧
      (((extChartAt (𝓡∂ 1) x).symm v : unitInterval) : ℝ) = v 0 := by
  constructor
  · simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage,
      range_modelWithCornersEuclideanHalfSpace]
    refine ⟨?_, h0⟩
    simp [IccLeftChart, modelWithCornersEuclideanHalfSpace_symm_apply, h0, h1]
  · simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, IccLeftChart_symm_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply]
    simp [h0, h1.le]

/-- The coordinate of the point, as a map from the coordinates of one point of a one-manifold and
no point of a zero-manifold, preserves Lebesgue measure. -/
theorem measurePreserving_coordinate :
    MeasurePreserving
      (fun u : (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin 0)) =>
        u.1 0 0) volume volume := by
  have h1 : MeasurePreserving
      (Prod.fst : (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin 0)) →
        _) volume volume := by
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin 0))) :=
      ⟨by rw [volume_pi, Measure.pi_univ]; simp⟩
    exact measurePreserving_fst
  have h2 := volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (0 + 1)))
  have h3 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin (0 + 1)) => v 0) volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  exact h3.comp (h2.comp h1)

/-- A form whose coefficient is at least the weight over the coordinate near the end point `0` is
not integrable over one point of the interval. -/
theorem not_isConfigurationIntegrable_of_inv_le
    (oM : Manifold.Orientation (𝓡∂ (0 + 1)) unitInterval)
    (oN : Manifold.Orientation (𝓡 0) PointManifold)
    {F : (Fin 1 → unitInterval) → (Fin 0 → PointManifold) →
      (Fin (1 * (0 + 1) + 0 * 0) → ConfigurationVector 0 1 0) → ℂ}
    (hF : ∀ (c x : unitInterval) (u : ConfigurationVector 0 1 0), (c : ℝ) < 1 → (x : ℝ) < 1 →
      0 < (x : ℝ) → (extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0) = x →
      |(Manifold.chartPartition (𝓡∂ (0 + 1)) unitInterval).1 c x * (x : ℝ)⁻¹| ≤
        ‖configurationIntegrand oM oN F (fun _ => c) Fin.elim0 u‖) :
    ¬ IsConfigurationIntegrable oM oN F := by
  intro hint
  set ρ := (Manifold.chartPartition (𝓡∂ (0 + 1)) unitInterval).1 with hρ
  obtain ⟨c, hc⟩ : ∃ c, ρ c 0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := ρ.sum_eq_one (mem_univ (0 : unitInterval))
    simp [hcon] at this
  have hc1 : (c : ℝ) < 1 := by
    by_contra hge
    have hmem := (Manifold.chartPartition (𝓡∂ (0 + 1)) unitInterval).2 c (subset_tsupport _ hc)
    have hR : chartAt (EuclideanHalfSpace (0 + 1)) c = IccRightChart 0 1 :=
      Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hge)
    simp only [hR] at hmem
    simp [IccRightChart] at hmem
  have hpos : 0 < ρ c 0 := lt_of_le_of_ne (ρ.nonneg c 0) (Ne.symm hc)
  have hev : ∀ᶠ z in 𝓝 (0 : unitInterval), ρ c 0 / 2 < ρ c z :=
    (ρ c).contMDiff.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min ε₀ 1 with hε
  have hε0 : 0 < ε := lt_min hε₀ one_pos
  let q : (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin 0)) → ℝ :=
    fun u => u.1 0 0
  have hA : MeasurableSet (q ⁻¹' Ioo 0 ε) :=
    measurePreserving_coordinate.measurable measurableSet_Ioo
  have hsymm : ∀ u, q u ∈ Ioo 0 ε →
      u.1 0 ∈ (extChartAt (𝓡∂ (0 + 1)) c).target ∧
        (((extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0) : unitInterval) : ℝ) = q u := by
    intro u hu
    have h0 : (0 : ℝ) < u.1 0 0 := hu.1
    have h1 : u.1 0 0 < 1 := hu.2.trans_le (min_le_right _ _)
    exact extChartAt_left_symm hc1 h0.le h1
  have hsub : q ⁻¹' Ioo 0 ε ⊆ configurationTarget (N := PointManifold) (fun _ => c) Fin.elim0 := by
    intro u hu
    refine ⟨fun v => ?_, fun v => v.elim0, ?_, ?_⟩
    · rw [Subsingleton.elim v 0]; exact (hsymm u hu).1
    · exact Function.injective_of_subsingleton _
    · exact Function.injective_of_subsingleton _
  have hA' : IntegrableOn _ (q ⁻¹' Ioo 0 ε) := (hint.2 (fun _ => c) Fin.elim0).mono_set hsub
  have hinv : IntegrableOn (fun u => (q u)⁻¹) (q ⁻¹' Ioo 0 ε) := by
    refine (hA'.norm.const_mul (2 / ρ c 0)).mono'
      measurePreserving_coordinate.measurable.inv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hA]
    refine Filter.Eventually.of_forall fun u hu => ?_
    obtain ⟨-, hx⟩ := hsymm u hu
    have hz : ρ c 0 / 2 < ρ c ((extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0)) := by
      refine hball ?_
      rw [Subtype.dist_eq, hx]
      simpa [abs_of_pos hu.1] using hu.2.trans_le (min_le_left _ _)
    have hb := hF c _ u hc1 (by rw [hx]; exact hu.2.trans_le (min_le_right _ _))
      (by rw [hx]; exact hu.1) rfl
    rw [hx, abs_mul, abs_inv, abs_of_pos hu.1, abs_of_nonneg (ρ.nonneg c _)] at hb
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hu.1]
    have hq : 0 ≤ (q u)⁻¹ := inv_nonneg.2 hu.1.le
    calc (q u)⁻¹ = 2 / ρ c 0 * (ρ c 0 / 2) * (q u)⁻¹ := by field_simp
      _ ≤ 2 / ρ c 0 * (ρ c ((extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0))) * (q u)⁻¹ := by gcongr
      _ = 2 / ρ c 0 * (ρ c ((extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0)) * (q u)⁻¹) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hcomp : Integrable ((Ioo 0 ε).indicator (fun t : ℝ => t⁻¹) ∘ q) := by
    have : (Ioo 0 ε).indicator (fun t : ℝ => t⁻¹) ∘ q =
        (q ⁻¹' Ioo 0 ε).indicator (fun u => (q u)⁻¹) :=
      funext fun u => (indicator_comp_right (s := Ioo 0 ε) (g := fun t : ℝ => t⁻¹) q).symm
    rw [this]
    exact hinv.integrable_indicator hA
  rw [measurePreserving_coordinate.integrable_comp
    (measurable_inv.indicator measurableSet_Ioo).aestronglyMeasurable,
    integrable_indicator_iff measurableSet_Ioo, ← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le, intervalIntegrable_inv_iff] at hcomp
  exact hcomp.elim hε0.ne fun h => h left_mem_uIcc

/-- The charts of the interval at two points other than `1` give the same tangent vectors. -/
theorem _root_.Supplements.tangentCoordChange_left {c x : unitInterval} (hc : (c : ℝ) < 1)
    (hx : (x : ℝ) < 1) (v : EuclideanSpace ℝ (Fin (0 + 1))) :
    tangentCoordChange (𝓡∂ (0 + 1)) c x x v = v := by
  have h : achart (EuclideanHalfSpace (0 + 1)) c = achart (EuclideanHalfSpace (0 + 1)) x :=
    Subtype.ext ((Icc_chartedSpaceChartAt_of_le_top hc).trans
      (Icc_chartedSpaceChartAt_of_le_top hx).symm)
  show (tangentBundleCore (𝓡∂ (0 + 1)) unitInterval).coordChange (achart _ c) (achart _ x) x v = v
  rw [h]
  exact (tangentBundleCore (𝓡∂ (0 + 1)) unitInterval).coordChange_self _ _
    (mem_achart_source _ x) v

/-- The form `dx / x` is not integrable over one point of the interval: near the end point `0` it
is not integrable. -/
theorem not_isConfigurationIntegrable_inv (oM : Manifold.Orientation (𝓡∂ (0 + 1)) unitInterval)
    (oN : Manifold.Orientation (𝓡 0) PointManifold) :
    ¬ IsConfigurationIntegrable oM oN
      (fun (x : Fin 1 → unitInterval) (_ : Fin 0 → PointManifold) w =>
        (((x 0 : ℝ)⁻¹ * (w 0).1 0 0 : ℝ) : ℂ)) :=
  not_isConfigurationIntegrable_of_inv_le oM oN fun c x u hc hx1 _ hx => by
    subst hx
    have hw : ∀ (x : Fin 1 → unitInterval) (e y : Fin 0 → PointManifold), (x 0 : ℝ) < 1 →
        (configurationFrame (n := 0) (fun _ : Fin 1 => c) x e y 0).1 0 0 = 1 := fun x e y hx => by
      rcases h : coordinateIndex 0 1 0 0 with ⟨v, a⟩ | b
      · simp only [configurationFrame, h, Fin.fin_one_eq_zero, Pi.single_eq_same]
        rw [tangentCoordChange_left hc hx]
        simp
      · exact b.1.elim0
    simp only [configurationIntegrand, configurationSign, Finset.univ_unique,
      Finset.prod_singleton, Finset.univ_eq_empty, Finset.prod_empty, Fin.default_eq_zero, mul_one,
      Real.norm_eq_abs, norm_mul, Complex.norm_real, abs_mul, abs_inv]
    erw [abs_frameSign_eq_one, hw _ _ _ hx1]
    simp

end Interval

section Product

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinates of `M^k × N^m` run through the points of `M`, then through those of `N`, and
at each point through the standard basis. -/
theorem configurationFrame_self {k m : ℕ} (x : Fin k → M) (y : Fin m → N) :
    (∀ (v : Fin k) (a : Fin (n + 1)),
        configurationFrame x x y y (Fin.castAdd (m * n) (finProdFinEquiv (v, a))) =
          (Pi.single v (EuclideanSpace.single a 1), 0)) ∧
      ∀ (v : Fin m) (a : Fin n),
        configurationFrame x x y y (Fin.natAdd (k * (n + 1)) (finProdFinEquiv (v, a))) =
          (0, Pi.single v (EuclideanSpace.single a 1)) := by
  constructor <;> intro v a
  · simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply]
    rw [tangentCoordChange_self (mem_extChartAt_source (x v))]
  · simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_apply_apply]
    rw [tangentCoordChange_self (mem_extChartAt_source (y v))]

end Product

section OnePoint

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- The coefficient of a form of top degree in a chart, weighted by the partition of unity. -/
def chartTerm {d : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [CompactSpace X] (o : Manifold.Orientation I X)
    (α : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] ℂ) (c : X) (z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  let x := (extChartAt I c).symm z
  ((Manifold.chartPartition I X).1 c x *
    Manifold.frameSign (o.toFun x) fun j => tangentCoordChange I c x x (stdBasis d j)) •
      α x fun j =>
        tangentCoordChange I c x x (stdBasis d (Fin.cast finrank_euclideanSpace_fin.symm j))

/-- The integral of a form of top degree in the standard coordinates. -/
theorem integral_eq_finsum_chartTerm {d : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [CompactSpace X] (o : Manifold.Orientation I X)
    (α : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] ℂ) :
    Manifold.integral I o α = ∑ᶠ c, ∫ z in (extChartAt I c).target, chartTerm o α c z := by
  have h := Manifold.chartSum_basis I o α finrank_euclideanSpace_fin.symm (finBasis ℝ _)
    (stdBasis d) (fun c => ⇑((Manifold.chartPartition I X).1 c)) id
  rw [stdBasis_addHaar] at h
  refine Eq.trans ?_ h.symm
  unfold Manifold.integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  rfl

/-- In each chart the weighted coefficient of a continuous form of top degree is integrable. -/
theorem integrableOn_chartTerm {d : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [CompactSpace X] (o : Manifold.Orientation I X)
    {α : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] ℂ} (hα : Manifold.ContinuousInCharts I α)
    (c : X) : IntegrableOn (chartTerm o α c) (extChartAt I c).target := by
  have hs : ContinuousOn (extChartAt I c).symm (extChartAt I c).target :=
    continuousOn_extChartAt_symm c
  have hρ := ((Manifold.chartPartition I X).1 c).contMDiff.continuous.comp_continuousOn hs
  have hf := (continuousOn_frameSign_tangentCoordChange I o c (stdBasis d)).comp hs
    fun z hz => (extChartAt I c).map_target hz
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun j =>
    stdBasis d (Fin.cast finrank_euclideanSpace_fin.symm j)
  have hv : ContinuousOn (fun z => α ((extChartAt I c).symm z) fun j =>
      tangentCoordChange I c ((extChartAt I c).symm z) ((extChartAt I c).symm z) (v j))
      (extChartAt I c).target := by
    have h := (hα c v).comp hs fun z hz => (extChartAt I c).map_target hz
    exact h
  have hc : ContinuousOn (chartTerm o α c) (extChartAt I c).target := by
    have h := (hρ.mul hf).smul hv
    exact h
  have hsub : tsupport ⇑((Manifold.chartPartition I X).1 c) ⊆ (extChartAt I c).source := by
    rw [extChartAt_source]
    exact (Manifold.chartPartition I X).2 c
  have hK : IsCompact (extChartAt I c '' tsupport ⇑((Manifold.chartPartition I X).1 c)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn ((continuousOn_extChartAt c).mono hsub)
  have hKt : extChartAt I c '' tsupport ⇑((Manifold.chartPartition I X).1 c) ⊆
      (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I c).map_source (hsub hx)
  have hm : MeasurableSet (extChartAt I c).target := by
    rw [extChartAt_target]
    exact ((chartAt H c).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosedEmbedding.isClosed_range.measurableSet
  refine IntegrableOn.of_forall_sdiff_eq_zero ((hc.mono hKt).integrableOn_compact hK) hm
    fun z hz => ?_
  have h0 : (Manifold.chartPartition I X).1 c ((extChartAt I c).symm z) = 0 := by
    by_contra h
    exact hz.2 ⟨_, subset_tsupport _ h, (extChartAt I c).right_inv hz.1⟩
  simp only [chartTerm, h0, zero_mul, zero_smul]

/-- Only finitely many charts contribute to the integral of a form. -/
theorem finite_support_chartTerm {d : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [CompactSpace X] (o : Manifold.Orientation I X)
    (α : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] ℂ) :
    (Function.support fun c => ∫ z in (extChartAt I c).target, chartTerm o α c z).Finite :=
  (Manifold.chartPartition I X).1.locallyFinite.finite_nonempty_of_compact.subset fun c hc => by
    by_contra h
    refine hc (setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_)
    have h0 : (Manifold.chartPartition I X).1 c ((extChartAt I c).symm z) = 0 := by
      by_contra h1
      exact h ⟨_, h1⟩
    simp only [chartTerm, h0, zero_mul, zero_smul]

/-- One point of the boundary manifold alone integrates a form of top degree as usual. -/
theorem configurationIntegral_one_boundary_point
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts (𝓡 n) α) :
    configurationIntegral (k := 0) (m := 1) oM oN
        (fun _ y w => α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0) =
      Manifold.integral (𝓡 n) oN α := by
  set F : (Fin 0 → M) → (Fin 1 → N) → (Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) → ℂ :=
    fun _ y w => α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0
  let π : ConfigurationVector n 0 1 ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u => u.2 0
      invFun := fun z => (Fin.elim0, fun _ => z)
      left_inv := fun u => Prod.ext (Subsingleton.elim _ _)
        (funext fun i => congrArg u.2 (Subsingleton.elim _ _))
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_pi_apply 0).comp measurable_snd
      measurable_invFun := measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id) }
  have hπ : MeasurePreserving π volume volume := by
    have h1 : MeasurePreserving (Prod.snd : ConfigurationVector n 0 1 → _) volume volume := by
      refine ⟨measurable_snd, ?_⟩
      rw [Measure.volume_eq_prod, Measure.map_snd_prod]
      simp [volume_pi]
    exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))).comp h1
  have ht (c : Fin 0 → M) (e : Fin 1 → N) :
      configurationTarget c e = π ⁻¹' (extChartAt (𝓡 n) (e 0)).target := by
    ext u
    exact ⟨fun hu => hu.2.1 0, fun hu => ⟨fun v => v.elim0,
      fun v => (Subsingleton.elim 0 v) ▸ hu, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _⟩⟩
  have hF (c : Fin 0 → M) (e : Fin 1 → N) :
      configurationIntegrand oM oN F c e = chartTerm oN α (e 0) ∘ π := by
    funext u
    simp only [F, configurationIntegrand, configurationSign, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.univ_unique, Finset.prod_singleton, one_mul, chartTerm,
      Function.comp_apply, Complex.real_smul, stdBasis_apply]
    refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun a => ?_))
    have ha : (Fin.cast (by simp) a : Fin (0 * (n + 1) + 1 * n)) =
        Fin.natAdd (0 * (n + 1)) (finProdFinEquiv ((0 : Fin 1), a)) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [ha]
    simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_apply_apply, Pi.single_eq_same]
    rfl
  have hint : IsConfigurationIntegrable oM oN F := by
    refine ⟨fun _ y _ _ _ => ⟨((α (y 0)).toAlternatingMap.compLinearMap
      (LinearMap.proj 0 ∘ₗ LinearMap.snd ℝ _ _)).domDomCongr (finCongr (by simp)), fun _ => rfl⟩,
        fun c e => ?_⟩
    rw [ht, hF]
    exact (hπ.integrableOn_comp_preimage π.measurableEmbedding).2 (integrableOn_chartTerm oN hα _)
  rw [configurationIntegral, if_pos hint, integral_eq_finsum_chartTerm, ← finsum_comp_equiv
    ((Equiv.uniqueProd _ (Fin 0 → M)).trans (Equiv.funUnique (Fin 1) N))]
  refine finsum_congr fun ce => ?_
  rw [ht, hF]
  exact hπ.setIntegral_preimage_emb π.measurableEmbedding _ _

/-- One point of the manifold with boundary alone integrates a form of top degree as usual. -/
theorem configurationIntegral_one_bulk_point
    {α : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts (𝓡∂ (n + 1)) α) :
    configurationIntegral (k := 1) (m := 0) oM oN
        (fun x _ w => α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0) =
      Manifold.integral (𝓡∂ (n + 1)) oM α := by
  set F : (Fin 1 → M) → (Fin 0 → N) → (Fin (1 * (n + 1) + 0 * n) → ConfigurationVector n 1 0) → ℂ :=
    fun x _ w => α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0
  let π : ConfigurationVector n 1 0 ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun u => u.1 0
      invFun := fun z => (fun _ => z, Fin.elim0)
      left_inv := fun u => Prod.ext (funext fun i => congrArg u.1 (Subsingleton.elim _ _))
        (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
      measurable_invFun := (measurable_pi_lambda _ fun _ => measurable_id).prodMk measurable_const }
  have hπ : MeasurePreserving π volume volume := by
    have h1 : MeasurePreserving (Prod.fst : ConfigurationVector n 1 0 → _) volume volume := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.volume_eq_prod, Measure.map_fst_prod]
      simp [volume_pi]
    exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (n + 1)))).comp h1
  have ht (c : Fin 1 → M) (e : Fin 0 → N) :
      configurationTarget c e = π ⁻¹' (extChartAt (𝓡∂ (n + 1)) (c 0)).target := by
    ext u
    exact ⟨fun hu => hu.1 0, fun hu => ⟨fun v => (Subsingleton.elim 0 v) ▸ hu,
      fun v => v.elim0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _⟩⟩
  have hF (c : Fin 1 → M) (e : Fin 0 → N) :
      configurationIntegrand oM oN F c e = chartTerm oM α (c 0) ∘ π := by
    funext u
    simp only [F, configurationIntegrand, configurationSign, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.univ_unique, Finset.prod_singleton, mul_one, chartTerm,
      Function.comp_apply, Complex.real_smul, stdBasis_apply]
    refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun a => ?_))
    have ha : (Fin.cast (by simp) a : Fin (1 * (n + 1) + 0 * n)) =
        Fin.castAdd (0 * n) (finProdFinEquiv ((0 : Fin 1), a)) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [ha]
    simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Pi.single_eq_same]
    rfl
  have hint : IsConfigurationIntegrable oM oN F := by
    refine ⟨fun x _ _ _ _ => ⟨((α (x 0)).toAlternatingMap.compLinearMap
      (LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ _ _)).domDomCongr (finCongr (by simp)), fun _ => rfl⟩,
        fun c e => ?_⟩
    rw [ht, hF]
    exact (hπ.integrableOn_comp_preimage π.measurableEmbedding).2 (integrableOn_chartTerm oM hα _)
  rw [configurationIntegral, if_pos hint, integral_eq_finsum_chartTerm, ← finsum_comp_equiv
    ((Equiv.prodUnique _ (Fin 0 → N)).trans (Equiv.funUnique (Fin 1) M))]
  refine finsum_congr fun ce => ?_
  rw [ht, hF]
  exact hπ.setIntegral_preimage_emb π.measurableEmbedding _ _

/-- **A bulk point and a boundary point** are integrated one after the other: the integral of the
product of a form on each factor is the product of the integrals. -/
theorem configurationIntegral_wedge
    {α : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts (𝓡∂ (n + 1)) α)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : Manifold.ContinuousInCharts (𝓡 n) β) :
    configurationIntegral (k := 1) (m := 1) oM oN (fun x y w =>
        Manifold.wedgeAt (E := ConfigurationVector n 1 1)
          ((α (x 0)).compContinuousLinearMap
            ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)))
          ((β (y 0)).compContinuousLinearMap
            ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)))
          fun i => w (Fin.cast (by ring) i)) =
      Manifold.integral (𝓡∂ (n + 1)) oM α * Manifold.integral (𝓡 n) oN β := by
  classical
  set F : (Fin 1 → M) → (Fin 1 → N) → (Fin (1 * (n + 1) + 1 * n) → ConfigurationVector n 1 1) → ℂ :=
    fun x y w => Manifold.wedgeAt (E := ConfigurationVector n 1 1)
      ((α (x 0)).compContinuousLinearMap
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)))
      ((β (y 0)).compContinuousLinearMap
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)))
      fun i => w (Fin.cast (by ring) i)
  let π : ConfigurationVector n 1 1 ≃ᵐ
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.funUnique (Fin 1) _).prodCongr (MeasurableEquiv.funUnique (Fin 1) _)
  have hπ : MeasurePreserving π volume (volume.prod volume) :=
    (volume_preserving_funUnique (Fin 1) _).prod (volume_preserving_funUnique (Fin 1) _)
  have ht (c : Fin 1 → M) (e : Fin 1 → N) : configurationTarget c e = π ⁻¹'
      ((extChartAt (𝓡∂ (n + 1)) (c 0)).target ×ˢ (extChartAt (𝓡 n) (e 0)).target) := by
    ext u
    exact ⟨fun hu => ⟨hu.1 0, hu.2.1 0⟩, fun hu => ⟨fun v => Subsingleton.elim 0 v ▸ hu.1,
      fun v => Subsingleton.elim 0 v ▸ hu.2, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _⟩⟩
  have hF (c : Fin 1 → M) (e : Fin 1 → N) : configurationIntegrand oM oN F c e =
      (fun z => chartTerm oM α (c 0) z.1 * chartTerm oN β (e 0) z.2) ∘ π := by
    funext u
    set x : Fin 1 → M := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)
    set y : Fin 1 → N := fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)
    let v : Fin (n + 1) → Fin 1 → EuclideanSpace ℝ (Fin (n + 1)) := fun a =>
      Pi.single 0 (tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x 0) (x 0) (EuclideanSpace.single a 1))
    let w : Fin n → Fin 1 → EuclideanSpace ℝ (Fin n) := fun a =>
      Pi.single 0 (tangentCoordChange (𝓡 n) (e 0) (y 0) (y 0) (EuclideanSpace.single a 1))
    have hframe : (fun i : Fin (n + 1 + n) => configurationFrame c x e y (Fin.cast (by ring) i)) =
        Fin.append (fun a => (v a, (0 : Fin 1 → EuclideanSpace ℝ (Fin n)))) fun a =>
          ((0 : Fin 1 → EuclideanSpace ℝ (Fin (n + 1))), w a) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · have ha : Fin.cast (by ring) (Fin.castAdd n a) =
            Fin.castAdd (1 * n) (finProdFinEquiv ((0 : Fin 1), a)) := by
          apply Fin.ext
          simp [finProdFinEquiv]
        rw [ha, Fin.append_left]
        simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.symm_apply_apply, v]
      · have ha : Fin.cast (by ring) (Fin.natAdd (n + 1) a) =
            Fin.natAdd (1 * (n + 1)) (finProdFinEquiv ((0 : Fin 1), a)) := by
          apply Fin.ext
          simp [finProdFinEquiv]
        rw [ha, Fin.append_right]
        simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply, w]
    have hwedge := Manifold.WedgeAlgebra.wedgeAt_fst_snd
      ((α (x 0)).compContinuousLinearMap (ContinuousLinearMap.proj (0 : Fin 1)))
      ((β (y 0)).compContinuousLinearMap (ContinuousLinearMap.proj (0 : Fin 1))) v w
    rw [← hframe] at hwedge
    have hf : chartTerm oM α (c 0) (π u).1 =
        (((Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c 0) (x 0) *
          Manifold.frameSign (oM.toFun (x 0)) fun a =>
            tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x 0) (x 0) (EuclideanSpace.single
              (Fin.cast finrank_euclideanSpace_fin a) 1) : ℝ) : ℂ) * α (x 0) fun a => v a 0 := by
      simp only [chartTerm, stdBasis_apply, Complex.real_smul, v, Pi.single_eq_same]
      rfl
    have hg : chartTerm oN β (e 0) (π u).2 =
        (((Manifold.chartPartition (𝓡 n) N).1 (e 0) (y 0) *
          Manifold.frameSign (oN.toFun (y 0)) fun a =>
            tangentCoordChange (𝓡 n) (e 0) (y 0) (y 0) (EuclideanSpace.single
              (Fin.cast finrank_euclideanSpace_fin a) 1) : ℝ) : ℂ) * β (y 0) fun a => w a 0 := by
      simp only [chartTerm, stdBasis_apply, Complex.real_smul, w, Pi.single_eq_same]
      rfl
    refine (congrArg (_ * ·) hwedge).trans (Eq.trans ?_ (congrArg₂ (· * ·) hf hg).symm)
    change _ * (α (x 0) (fun a => v a 0) * β (y 0) fun a => w a 0) = _
    generalize α (x 0) (fun a => v a 0) = a
    generalize β (y 0) (fun a => w a 0) = b
    simp only [configurationSign]
    simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
    push_cast
    ring
  have hint : IsConfigurationIntegrable oM oN F := by
    refine ⟨fun x y _ _ _ => ⟨(Manifold.wedgeAt _ _).toAlternatingMap.domDomCongr
      (finCongr (by ring)), fun _ => rfl⟩, fun c e => ?_⟩
    rw [ht, hF, hπ.integrableOn_comp_preimage π.measurableEmbedding, IntegrableOn,
      ← Measure.prod_restrict]
    exact (integrableOn_chartTerm oM hα _).mul_prod (integrableOn_chartTerm oN hβ _)
  let A : M → ℂ := fun c => ∫ z in (extChartAt (𝓡∂ (n + 1)) c).target, chartTerm oM α c z
  let B : N → ℂ := fun e => ∫ z in (extChartAt (𝓡 n) e).target, chartTerm oN β e z
  have hprod (ce : (Fin 1 → M) × (Fin 1 → N)) : (∫ u in configurationTarget ce.1 ce.2,
      configurationIntegrand oM oN F ce.1 ce.2 u) = A (ce.1 0) * B (ce.2 0) := by
    rw [ht, hF]
    exact (hπ.setIntegral_preimage_emb π.measurableEmbedding _ _).trans
      (setIntegral_prod_mul (μ := volume) (ν := volume) _ _ _ _)
  rw [configurationIntegral, if_pos hint, integral_eq_finsum_chartTerm,
    integral_eq_finsum_chartTerm]
  simp only [hprod]
  have hfA : (Function.support A).Finite := finite_support_chartTerm oM α
  have hfB : (Function.support B).Finite := finite_support_chartTerm oN β
  rw [← finsum_comp_equiv ((Equiv.funUnique (Fin 1) M).prodCongr (Equiv.funUnique (Fin 1) N)).symm,
    finsum_eq_sum_of_support_subset (s := hfA.toFinset ×ˢ hfB.toFinset) _ fun p hp => ?_,
    finsum_eq_sum_of_support_subset (s := hfA.toFinset) A (by simp),
    finsum_eq_sum_of_support_subset (s := hfB.toFinset) B (by simp), Finset.sum_mul_sum,
    Finset.sum_product]
  · rfl
  · have h := mul_ne_zero_iff.1 (Function.mem_support.1 hp)
    simpa using h

end OnePoint

section TwoPoints

/-- A discrete space of two points. -/
abbrev pairCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Bool := ChartedSpace.ofDiscreteTopology

attribute [local instance] pairCharts

/-- Two points form a manifold of dimension zero. -/
theorem isManifold_pairCharts : IsManifold (𝓡 0) ∞ Bool := IsManifold.of_discreteTopology _

attribute [local instance] isManifold_pairCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) Bool)

/-- The sign of a point of the pair. -/
def pairSign (y : Bool) : ℝ :=
  Manifold.frameSign (oN.toFun y) fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0

/-- Two points of a pair are configured in two orders, each with the product of the signs. -/
theorem configurationIntegral_pair
    (F : (Fin 0 → M) → (Fin 2 → Bool) →
      (Fin (0 * (0 + 1) + 2 * 0) → ConfigurationVector 0 0 2) → ℂ) :
    configurationIntegral oM oN F =
      (pairSign oN true : ℂ) * (pairSign oN false : ℂ) *
        (F Fin.elim0 ![true, false] (fun i => (Fin.cast (by simp) i : Fin 0).elim0) +
          F Fin.elim0 ![false, true] (fun i => (Fin.cast (by simp) i : Fin 0).elim0)) := by
  unfold configurationIntegral
  rw [if_pos (isConfigurationIntegrable_of_eq_zero (by simp) F),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
  have hsrc : ∀ c : Bool, (chartAt (EuclideanSpace ℝ (Fin 0)) c).source = {c} := fun c => by simp
  have hρ : ∀ c : Bool, (Manifold.chartPartition (𝓡 0) Bool).1 c c = 1 := by
    intro c
    set ρ := Manifold.chartPartition (𝓡 0) Bool
    have := ρ.1.sum_eq_one (mem_univ c)
    rw [finsum_eq_single _ c (fun b hb => by
      by_contra hne
      have := ρ.2 b (subset_tsupport _ (Function.mem_support.2 hne))
      simp only [hsrc] at this
      exact hb this.symm)] at this
    exact this
  have hone : ∀ e : Fin 2 → Bool,
      (∫ u in configurationTarget (n := 0) (Fin.elim0 : Fin 0 → M) e,
        configurationIntegrand oM oN F Fin.elim0 e u) =
      if Function.Injective e then ((pairSign oN (e 0) : ℂ) * (pairSign oN (e 1) : ℂ)) *
        F Fin.elim0 e (fun i => (Fin.cast (by simp) i : Fin 0).elim0) else 0 := by
    intro e
    have hsymm : ∀ (c : Bool) (z : EuclideanSpace ℝ (Fin 0)),
        (extChartAt (𝓡 0) c).symm z = c := fun c z => rfl
    split_ifs with he
    · have h1 : configurationTarget (n := 0) (Fin.elim0 : Fin 0 → M) e = univ :=
        eq_univ_of_forall fun u => ⟨fun v => v.elim0,
          fun v => by
            simp [extChartAt]
            exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
          Function.injective_of_subsingleton _, by simpa only [hsymm] using he⟩
      rw [h1, setIntegral_univ]
      have hfs : ∀ (c : Bool) (f : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))) →
          TangentSpace (𝓡 0) c), Manifold.frameSign (oN.toFun c) f = pairSign oN c := fun c f =>
        congrArg _ (funext fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0)
      have h2 : ∀ u, configurationIntegrand oM oN F (Fin.elim0 : Fin 0 → M) e u =
          ((pairSign oN (e 0) : ℂ) * (pairSign oN (e 1) : ℂ)) *
            F Fin.elim0 e (fun i => (Fin.cast (by simp) i : Fin 0).elim0) := by
        intro u
        simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty,
          Finset.prod_empty, Fin.prod_univ_two, one_mul, hsymm, hρ, Complex.ofReal_mul]
        refine congrArg₂ (· * ·)
          (congrArg₂ (· * ·) (congrArg _ (hfs _ _)) (congrArg _ (hfs _ _))) ?_
        exact congrArg₂ (fun x w => F x e w) (funext fun v => v.elim0)
          (funext fun i => (Fin.cast (by simp) i : Fin 0).elim0)
      simp only [h2, integral_const]
      simp [Measure.real, Measure.volume_eq_prod, ← univ_prod_univ, volume_pi, Measure.pi_univ,
        volume_univ_pointManifold]
    · have h1 : configurationTarget (n := 0) (Fin.elim0 : Fin 0 → M) e = ∅ :=
        eq_empty_of_forall_notMem fun u hu => he (by simpa only [hsymm] using hu.2.2.2)
      rw [h1]; simp
  refine (Finset.sum_congr rfl fun e _ => (congrArg (fun c : Fin 0 → M =>
    ∫ u in configurationTarget (n := 0) c e, configurationIntegrand oM oN F c e u)
    (Subsingleton.elim _ Fin.elim0)).trans (hone e)).trans ?_
  rw [← Finset.sum_filter,
    show Finset.univ.filter (fun e : Fin 2 → Bool => Function.Injective e) =
      {![true, false], ![false, true]} by decide,
    Finset.sum_pair (by decide)]
  simp
  ring

/-- The same formula, for a number of points known to be two. -/
theorem configurationIntegral_eq_pair {m : ℕ} (hm : m = 2)
    (F : (Fin 0 → M) → (Fin m → Bool) →
      (Fin (0 * (0 + 1) + m * 0) → ConfigurationVector 0 0 m) → ℂ) :
    configurationIntegral oM oN F =
      (pairSign oN true : ℂ) * (pairSign oN false : ℂ) *
        (F Fin.elim0 (![true, false] ∘ Fin.cast hm)
            (fun i => (Fin.cast (by simp) i : Fin 0).elim0) +
          F Fin.elim0 (![false, true] ∘ Fin.cast hm)
            (fun i => (Fin.cast (by simp) i : Fin 0).elim0)) := by
  subst hm
  exact configurationIntegral_pair oM oN F

end TwoPoints

section Forms

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

omit [CompactSpace M] [CompactSpace N] in
/-- The sign of the frames of a product of charts is measurable in the coordinates. -/
theorem aestronglyMeasurable_configurationSign (c : Fin k → M) (e : Fin m → N) :
    AEStronglyMeasurable (fun u : ConfigurationVector n k m => (configurationSign oM oN c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u) : ℂ))
      (volume.restrict (configurationTarget c e)) := by
  refine (Complex.continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable measurableSet_target
  refine (continuousOn_finsetProd _ fun v _ => ?_).mul (continuousOn_finsetProd _ fun b _ => ?_)
  · have h := (continuousOn_frameSign_tangentCoordChange (𝓡∂ (n + 1)) oM (c v)
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp
      (f := fun u : ConfigurationVector n k m => configurationBulkPoint c u v)
      ((continuousOn_configurationBulkPoint v).mono fun u hu => ⟨hu.1, hu.2.1⟩)
      fun u (hu : u ∈ configurationTarget c e) =>
        (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v)
    simpa [Function.comp_def] using h
  · have h := (continuousOn_frameSign_tangentCoordChange (𝓡 n) oN (e b)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp
      (f := fun u : ConfigurationVector n k m => configurationBoundaryPoint e u b)
      ((continuousOn_configurationBoundaryPoint b).mono fun u hu => ⟨hu.1, hu.2.1⟩)
      fun u (hu : u ∈ configurationTarget c e) => (extChartAt (𝓡 n) (e b)).map_target (hu.2.1 b)
    simpa [Function.comp_def] using h

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The sign of a frame of a product of charts is `1` or `-1`. -/
theorem abs_configurationSign (c x : Fin k → M) (e y : Fin m → N) :
    |configurationSign oM oN c x e y| = 1 := by
  rw [configurationSign, abs_mul, Finset.abs_prod, Finset.abs_prod]
  exact (congrArg₂ (· * ·) (Finset.prod_eq_one fun v _ => abs_frameSign _ _)
    (Finset.prod_eq_one fun b _ => abs_frameSign _ _)).trans (one_mul 1)

/-- **Neither the partition of unity nor the orientations matter:** a form of top degree is
absolutely integrable over configurations exactly when in every product of charts its coefficient
is integrable over the coordinates of distinct points. -/
theorem isConfigurationIntegrable_iff_coefficient
    (α : (Fin k → M) → (Fin m → N) →
      ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ) :
    IsConfigurationIntegrable oM oN (fun x y w => α x y w) ↔
      ∀ (c : Fin k → M) (e : Fin m → N), IntegrableOn (fun u =>
        let x := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)
        let y := fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)
        α x y (configurationFrame c x e y)) (configurationTarget c e) := by
  classical
  have hF : IsTopForm fun x y w => α x y w := fun x y => ⟨α x y, fun _ => rfl⟩
  have hsign : ∀ (c : Fin k → M) (e : Fin m → N),
      IntegrableOn (fun u =>
        let x := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)
        let y := fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)
        α x y (configurationFrame c x e y)) (configurationTarget c e) ↔
      IntegrableOn (chartCoefficient oM oN (fun x y w => α x y w) c e)
        (configurationTarget c e) := by
    intro c e
    have hm := aestronglyMeasurable_configurationSign oM oN c e
    have hb : ∀ u : ConfigurationVector n k m, ‖(configurationSign oM oN c
        (configurationBulkPoint c u) e (configurationBoundaryPoint e u) : ℂ)‖ ≤ 1 := fun u => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_configurationSign]
    refine ⟨fun h => h.bdd_mul (c := 1) hm (Filter.Eventually.of_forall hb), fun h => ?_⟩
    refine (h.bdd_mul (c := 1) hm (Filter.Eventually.of_forall hb)).congr
      (Filter.Eventually.of_forall fun u => ?_)
    have h1 : (configurationSign oM oN c (configurationBulkPoint c u) e
        (configurationBoundaryPoint e u) : ℂ) * (configurationSign oM oN c
          (configurationBulkPoint c u) e (configurationBoundaryPoint e u) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← abs_mul_abs_self, abs_configurationSign, one_mul,
        Complex.ofReal_one]
    simp only [chartCoefficient, ← mul_assoc, h1, one_mul]
    rfl
  simp only [hsign]
  refine ⟨fun h c e => ?_, fun h => ⟨fun x y _ _ _ => hF x y, fun c e => ?_⟩⟩
  · -- the part of the form over the product of charts
    let G : (Fin k → M) → (Fin m → N) →
        (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ := fun x y w =>
      if IsInCharts (n := n) c e x y then α x y w else 0
    have hG : IsTopForm G := fun x y => by
      by_cases hxy : IsInCharts (n := n) c e x y
      · exact ⟨α x y, fun w => if_pos hxy⟩
      · exact ⟨0, fun w => if_neg hxy⟩
    have hGi : IsConfigurationIntegrable oM oN G := by
      refine ⟨fun x y _ _ _ => hG x y, fun c' e' => ?_⟩
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := configurationTarget c' e' ∩
        configurationOverlap c' c e' e) ?_ measurableSet_target fun u hu => ?_
      · refine ((h.2 c' e').mono_set inter_subset_left).congr_fun (fun u hu => ?_)
          measurableSet_target_inter_overlap
        exact congrArg (_ * ·) (if_pos hu.2.2).symm
      · have hnot : ¬IsInCharts (n := n) c e (configurationBulkPoint c' u)
            (configurationBoundaryPoint e' u) := fun hh => hu.2 ⟨hu.1, ⟨hu.1.1, hu.1.2.1⟩, hh⟩
        exact (congrArg (_ * ·) (if_neg hnot)).trans (mul_zero _)
    refine ((isConfigurationIntegrable_iff_chart hG c e fun x y hxy w =>
      if_neg hxy).1 hGi).congr_fun (fun u hu => ?_) measurableSet_target
    have hin : IsInCharts (n := n) c e (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) :=
      ⟨fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v),
        fun b => (extChartAt (𝓡 n) (e b)).map_target (hu.2.1 b)⟩
    simp only [chartCoefficient, G]
    rw [if_pos hin]
  · have hw : configurationIntegrand oM oN (fun x y w => α x y w) c e = fun u =>
        (partitionWeight (n := n) (c, e) (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) : ℂ) *
            chartCoefficient oM oN (fun x y w => α x y w) c e u := by
      rw [configurationIntegrand_eq_chartCoefficient (ce := (c, e))]
      funext u
      simp only [chartCoefficient]
      ring
    rw [hw]
    refine Integrable.bdd_mul (c := 1) (h c e) ?_ (Filter.Eventually.of_forall fun u => ?_)
    · refine (Complex.continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable
        measurableSet_target
      refine (continuousOn_finsetProd _ fun v _ => ?_).mul
        (continuousOn_finsetProd _ fun b _ => ?_)
      · exact (((Manifold.chartPartition (𝓡∂ (n + 1)) M).1
          (c v)).contMDiff.continuous).comp_continuousOn
            ((continuousOn_configurationBulkPoint v).mono fun u hu => ⟨hu.1, hu.2.1⟩)
      · exact ((Manifold.chartPartition (𝓡 n) N).1 (e b)).contMDiff.continuous.comp_continuousOn
          ((continuousOn_configurationBoundaryPoint b).mono fun u hu => ⟨hu.1, hu.2.1⟩)
    · rw [Complex.norm_real, Real.norm_eq_abs, partitionWeight, abs_mul, Finset.abs_prod,
        Finset.abs_prod]
      refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_ <;>
        refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_ <;>
        rw [abs_of_nonneg (SmoothPartitionOfUnity.nonneg _ _ _)] <;>
        exact SmoothPartitionOfUnity.le_one _ _ _

/-- **The partitions of unity do not matter:** however a form of top degree is cut into finitely
many integrable forms that vanish off a product of charts, its integral is the sum of their
integrals in these coordinates. -/
theorem configurationIntegral_eq_sum_charts {J : Type*} (S : Finset J)
    (α : J → (Fin k → M) → (Fin m → N) →
      ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ)
    (hα : ∀ j ∈ S, IsConfigurationIntegrable oM oN fun x y w => α j x y w)
    (c : J → Fin k → M) (e : J → Fin m → N)
    (h : ∀ j ∈ S, ∀ x y, ¬((∀ v, x v ∈ (chartAt (EuclideanHalfSpace (n + 1)) (c j v)).source) ∧
      ∀ v, y v ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e j v)).source) → α j x y = 0) :
    configurationIntegral oM oN (fun x y w => ∑ j ∈ S, α j x y w) =
      ∑ j ∈ S, ∫ u in configurationTarget (c j) (e j),
        let x := fun v => (extChartAt (𝓡∂ (n + 1)) (c j v)).symm (u.1 v)
        let y := fun v => (extChartAt (𝓡 n) (e j v)).symm (u.2 v)
        (configurationSign oM oN (c j) x (e j) y : ℂ) *
          α j x y (configurationFrame (c j) x (e j) y) := by
  rw [(configurationIntegral_finsetSum S _ hα).2]
  refine Finset.sum_congr rfl fun j hj => (configurationIntegral_eq_chart
    (fun x y => ⟨α j x y, fun _ => rfl⟩) (hα j hj) (c j) (e j) fun x y hxy w => ?_).2
  rw [h j hj x y (by simpa only [IsInCharts, extChartAt_source] using hxy)]
  rfl

end Forms

section Domain

variable {n k q : ℕ}

/-- An inverse power of the norm is integrable near the origin exactly when its order is less than
the dimension. -/
theorem integrableOn_inv_norm_pow_iff {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) => (‖z‖ ^ q)⁻¹) (Metric.ball 0 r) ↔
      q ≤ n := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => (y ^ q)⁻¹),
    finrank_euclideanSpace_fin,
    integrableOn_congr_fun (g := fun y : ℝ => y ^ ((n : ℝ) - q)) (fun y hy => ?_) measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  · constructor <;> intro h
    · have : (q : ℝ) < n + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · have : (q : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · show _ = y ^ ((n : ℝ) - q)
    rw [smul_eq_mul, Nat.add_sub_cancel, Real.rpow_sub hy.1, Real.rpow_natCast, Real.rpow_natCast,
      div_eq_mul_inv]

/-- An inverse power of the distance of two points is integrable near the diagonal exactly when its
order is less than the dimension. -/
theorem integrableOn_inv_dist_pow_iff {p₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      (‖p.1 - p.2‖ ^ q)⁻¹) (Metric.ball p₀ r ×ˢ Metric.ball p₀ r) ↔ q ≤ n := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let σ : E × E → E × E := fun p => (p.1 - p.2, p.2)
  have hσ : MeasurePreserving σ volume volume := measurePreserving_sub_prod volume volume
  have hσe : MeasurableEmbedding σ := by
    refine (MeasurableEquiv.measurableEmbedding
      { toFun := σ, invFun := fun p => (p.1 + p.2, p.2), left_inv := fun p => by simp [σ]
        right_inv := fun p => by simp [σ], measurable_toFun := hσ.measurable
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd })
  have hprod : ∀ {s t : ℝ}, 0 < t → (IntegrableOn (fun p : E × E => (‖p.1‖ ^ q)⁻¹)
      (Metric.ball 0 s ×ˢ Metric.ball p₀ t) ↔
        IntegrableOn (fun z : E => (‖z‖ ^ q)⁻¹) (Metric.ball 0 s)) := by
    intro s t ht
    have h0 : (volume : Measure E).restrict (Metric.ball p₀ t) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_ball_pos volume p₀ ht).ne'
    have : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball p₀ t)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_fst_iff (f := fun z : E => (‖z‖ ^ q)⁻¹) h0
  have hcomp : ∀ T : Set (E × E), IntegrableOn (fun p : E × E => (‖p.1 - p.2‖ ^ q)⁻¹) (σ ⁻¹' T) ↔
      IntegrableOn (fun p : E × E => (‖p.1‖ ^ q)⁻¹) T := fun T =>
    hσ.integrableOn_comp_preimage hσe (f := fun p : E × E => (‖p.1‖ ^ q)⁻¹)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (integrableOn_inv_norm_pow_iff (half_pos hr)).1 ((hprod (half_pos hr)).1
      ((hcomp _).1 (h.mono_set fun p hp => ?_)))
    simp only [σ, mem_preimage, mem_prod, Metric.mem_ball, dist_zero_right] at hp ⊢
    refine ⟨?_, hp.2.trans (half_lt_self hr)⟩
    calc dist p.1 p₀ ≤ dist p.1 p.2 + dist p.2 p₀ := dist_triangle _ _ _
      _ < r := by rw [dist_eq_norm p.1]; linarith [hp.1, hp.2]
  · refine ((hcomp _).2 ((hprod hr).2 ((integrableOn_inv_norm_pow_iff
      (add_pos hr hr)).2 h))).mono_set fun p hp => ?_
    simp only [σ, mem_preimage, mem_prod, Metric.mem_ball, dist_zero_right] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ p₀).trans_lt (add_lt_add hp.1 hp.2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {f : M → EuclideanSpace ℝ (Fin (n + 1))}

variable (f) in
/-- The differential of the map of configurations given by a map of points. -/
def mapPointsDeriv (x : Fin k → M) : ConfigurationVector n k 0 →L[ℝ] ConfigurationVector n k 0 :=
  (ContinuousLinearMap.pi fun v =>
    (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x v)).comp
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod 0

variable (f) in
/-- The map of configurations in the coordinates of charts. -/
def mapPoints (c : Fin k → M) (u : ConfigurationVector n k 0) : ConfigurationVector n k 0 :=
  (fun v => f (configurationBulkPoint c u v), 0)

/-- The derivative of the map of configurations in the coordinates of charts. -/
theorem hasFDerivWithinAt_mapPoints
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f)
    {c : Fin k → M} {e : Fin 0 → N} {u : ConfigurationVector n k 0}
    (hu : u ∈ configurationTarget c e) :
    HasFDerivWithinAt (mapPoints f c)
      ((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u))
      (configurationTarget c e) u := by
  let pr : Fin k → ConfigurationVector n k 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) v).comp (ContinuousLinearMap.fst ℝ _ _)
  let D : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
    (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f
        (configurationBulkPoint c u v)).comp
          (AngularForm.toCentre (𝓡∂ (n + 1)) (c v) (configurationBulkPoint c u v))
  have h : ∀ v, HasFDerivWithinAt (fun u : ConfigurationVector n k 0 =>
      f (configurationBulkPoint c u v)) ((D v).comp (pr v)) (configurationTarget c e) u := fun v =>
    HasFDerivWithinAt.comp (g := f ∘ (extChartAt (𝓡∂ (n + 1)) (c v)).symm)
      (f := pr v) (f' := pr v) u (AngularForm.hasFDerivWithinAt_comp_symm (I := 𝓡∂ (n + 1)) (c v)
        (hu.1 v) (hf.mdifferentiableAt (by simp))) (pr v).hasFDerivWithinAt
        fun x (hx : x ∈ configurationTarget c e) => extChartAt_target_subset_range (c v) (hx.1 v)
  have h' := (hasFDerivWithinAt_pi (φ := fun v (u : ConfigurationVector n k 0) =>
    f (configurationBulkPoint c u v))).2 h
  exact h'.prodMk (hasFDerivWithinAt_const (0 : Fin 0 → EuclideanSpace ℝ (Fin n)) _ _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- Distinct coordinates give distinct configurations. -/
theorem injOn_mapPoints (hinj : Function.Injective f) {c : Fin k → M} {e : Fin 0 → N} :
    InjOn (mapPoints f c) (configurationTarget c e) := fun u hu u' hu' h => by
  refine Prod.ext (funext fun v => ?_) (Subsingleton.elim _ _)
  exact (extChartAt (𝓡∂ (n + 1)) (c v)).symm.injOn (hu.1 v) (hu'.1 v)
    (hinj (congrFun (congrArg Prod.fst h) v))

/-- The change of variables to the configurations in position space. -/
theorem integrableOn_mapPoints [T2Space M] [T2Space N]
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f)
    (hinj : Function.Injective f) (c : Fin k → M) (e : Fin 0 → N)
    (g : ConfigurationVector n k 0 → ℂ) :
    IntegrableOn g (mapPoints f c '' configurationTarget c e) ↔
      IntegrableOn (fun u => g (mapPoints f c u) *
        (((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).det : ℝ))
          (configurationTarget c e) := by
  have hhaar := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := 0)
  have hS : MeasurableSet (configurationTarget (n := n) c e) := measurableSet_target
  have hd := fun u => hasFDerivWithinAt_mapPoints hf (c := c) (e := e) (u := u)
  let J : ConfigurationVector n k 0 → ℝ := fun u =>
    ((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).det
  have hJ : AEMeasurable J (volume.restrict (configurationTarget (n := n) c e)) :=
    ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
      (aemeasurable_fderivWithin volume hS hd)
  have hs : AEStronglyMeasurable (fun u => ((SignType.sign (J u) : ℝ) : ℂ))
      (volume.restrict (configurationTarget (n := n) c e)) := by
    have h1 : Measurable fun t : ℝ => ((SignType.sign t : ℝ) : ℂ) := by
      have : (fun t : ℝ => ((SignType.sign t : ℝ) : ℂ)) =
          fun t => if 0 < t then 1 else if t < 0 then -1 else 0 := by
        funext t
        rw [sign_apply]
        split_ifs <;> simp
      rw [this]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact (h1.comp_aemeasurable hJ).aestronglyMeasurable
  have hb : ∀ u, ‖((SignType.sign (J u) : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_real]
    rcases SignType.sign (J u) with _ | _ | _ <;> simp
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd (injOn_mapPoints hinj) g]
  refine ⟨fun h => (h.bdd_mul hs (.of_forall hb)).congr (.of_forall fun u => ?_),
    fun h => (h.bdd_mul hs (.of_forall hb)).congr (.of_forall fun u => ?_)⟩
  · show ((SignType.sign (J u) : ℝ) : ℂ) * (|J u| • g _) = g _ * (J u : ℂ)
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, sign_mul_abs, mul_comm]
  · show ((SignType.sign (J u) : ℝ) : ℂ) * (g _ * (J u : ℂ)) = |J u| • g _
    rw [Complex.real_smul, mul_left_comm, ← Complex.ofReal_mul, sign_mul_self, mul_comm]

variable (f) in
/-- The form `dx₀ ⋯ dxₖ₋₁` on configurations, pulled back from position space. -/
def pointsVolume (x : Fin k → M) :
    ConfigurationVector n k 0 [⋀^Fin (k * (n + 1) + 0 * n)]→ₗ[ℝ] ℝ :=
  (configurationBasis n k 0).det.compLinearMap (mapPointsDeriv f x).toLinearMap

/-- Its coefficient in the coordinates of charts. -/
theorem pointsVolume_configurationFrame (c : Fin k → M) (e : Fin 0 → N)
    (u : ConfigurationVector n k 0) :
    pointsVolume f (configurationBulkPoint c u) (configurationFrame c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u)) =
        ((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).det := by
  have hframe : (fun i => mapPointsDeriv f (configurationBulkPoint c u) (configurationFrame c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u) i)) =
        ⇑((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).toLinearMap ∘
          ⇑(configurationBasis n k 0) := funext fun i =>
    congrArg (mapPointsDeriv f (configurationBulkPoint c u))
      ((configurationFrame_eq_chartTangent c e u i).trans
        (congrArg (chartTangent c e u) (configurationBasis_apply i).symm))
  have hdet : (configurationBasis n k 0).det (fun i => mapPointsDeriv f
      (configurationBulkPoint c u) (configurationFrame c (configurationBulkPoint c u) e
        (configurationBoundaryPoint e u) i)) =
          ((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).det := by
    rw [hframe, Basis.det_comp, Basis.det_self, mul_one]
  exact hdet

/-- The coordinates of a vector at a configuration. -/
theorem configurationBasis_repr (v : ConfigurationVector n k 0) (j : Fin (k * (n + 1) + 0 * n)) :
    (configurationBasis n k 0).repr v j =
      Sum.elim (fun a => v.1 a.1 a.2) (fun b => b.1.elim0) (coordinateIndex n k 0 j) := by
  rw [configurationBasis, Basis.repr_reindex_apply, Equiv.symm_symm]
  rcases coordinateIndex n k 0 j with a | b
  · simp
  · exact b.1.elim0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form as a determinant of coordinates. -/
theorem pointsVolume_apply (x : Fin k → M)
    (w : Fin (k * (n + 1) + 0 * n) → ConfigurationVector n k 0) :
    pointsVolume f x w = Matrix.det fun i j => Sum.elim
      (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x a.1) ((w i).1 a.1)))
      (fun b => b.1.elim0) (coordinateIndex n k 0 j) := by
  show (configurationBasis n k 0).det (fun i => mapPointsDeriv f x (w i)) = _
  rw [Basis.det_apply, ← Matrix.det_transpose]
  exact congrArg Matrix.det (funext fun i => funext fun j =>
    configurationBasis_repr (mapPointsDeriv f x (w i)) j)

/-- The sign of the frame of a chart of a domain is that of its Jacobian. -/
theorem frameSign_eq_sign_det {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {x a : M}
    (hor : oM.PreservesAt (Manifold.Orientation.euclidean (n + 1)) f x)
    (ha : x ∈ (extChartAt (𝓡∂ (n + 1)) a).source) :
    Manifold.frameSign (oM.toFun x) (fun i => tangentCoordChange (𝓡∂ (n + 1)) a x x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) =
      SignType.sign ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x).comp
          (tangentCoordChange (𝓡∂ (n + 1)) a x x)).det := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let b : Basis (Fin (finrank ℝ E)) ℝ E := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  let o : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := oM.toFun x
  let T : E →L[ℝ] E := tangentCoordChange (𝓡∂ (n + 1)) a x x
  let D : E →L[ℝ] E := mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x
  obtain ⟨A₀, hA₀, hAo⟩ := hor
  let A : E ≃ₗ[ℝ] E := A₀
  have hA : ∀ v, A v = D v := hA₀
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ E)) A o = b.orientation := by
    have h1 : _root_.Orientation.reindex ℝ E (finCongr (rfl : finrank ℝ E = finrank ℝ E))
        (_root_.Orientation.map (Fin (finrank ℝ E)) A o) = _root_.Orientation.reindex ℝ E
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := hAo
    rw [finCongr_refl, _root_.Orientation.reindex_refl] at h1
    rw [Basis.orientation_reindex]
    exact h1
  have hT : T.det ≠ 0 := Manifold.det_tangentCoordChange_ne_zero' _ ha (mem_extChartAt_source x)
  have hD : D.toLinearMap = A.toLinearMap := LinearMap.ext fun v => (hA v).symm
  have hdet : LinearMap.det (D.comp T).toLinearMap ≠ 0 := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hD]
    exact mul_ne_zero (LinearEquiv.isUnit_det' _).ne_zero hT
  have h := Manifold.frameSign_comp_basis b.orientation b _ hdet
  rw [Manifold.frameSign_basis_of_eq rfl, mul_one, ← hAo'] at h
  have h2 : ⇑(D.comp T).toLinearMap ∘ ⇑b = ⇑A ∘ fun i => T (b i) :=
    funext fun i => (hA (T (b i))).symm
  rw [h2, Manifold.frameSign_map] at h
  exact Eq.trans (congrArg (Manifold.frameSign o) (funext fun i => congrArg T (by simp [b]))) h

/-- The determinant of the map of configurations is the product over the points. -/
theorem det_mapPointsDeriv (c : Fin k → M) (e : Fin 0 → N) (u : ConfigurationVector n k 0) :
    ((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).det =
      ∏ v, ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f
          (configurationBulkPoint c u v)).comp (tangentCoordChange (𝓡∂ (n + 1)) (c v)
            (configurationBulkPoint c u v) (configurationBulkPoint c u v))).det := by
  have h := LinearMap.det_prodMap
    (LinearMap.pi fun v => ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡∂ (n + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (configurationBulkPoint c u v)).comp
          (tangentCoordChange (𝓡∂ (n + 1)) (c v) (configurationBulkPoint c u v)
            (configurationBulkPoint c u v))).toLinearMap ∘ₗ LinearMap.proj v)
    (LinearMap.id : (Fin 0 → EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] _)
  rw [LinearMap.det_pi, LinearMap.det_id, mul_one] at h
  refine Eq.trans ?_ h
  exact congrArg LinearMap.det (LinearMap.ext fun w => Prod.ext rfl (Subsingleton.elim _ _))

/-- Almost all configurations in position space have distinct points. -/
theorem volume_coincident {v w : Fin k} (hvw : v ≠ w) :
    volume {z : ConfigurationVector n k 0 | z.1 v = z.1 w} = 0 := by
  have hhaar := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := 0)
  let p : Fin k → ConfigurationVector n k 0 →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) v).comp
      (LinearMap.fst ℝ _ _)
  let L := p v - p w
  have hL : {z : ConfigurationVector n k 0 | z.1 v = z.1 w} = LinearMap.ker L := by
    ext z
    simp [L, p, sub_eq_zero]
  rw [hL]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have h := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top :
    ((Pi.single v (EuclideanSpace.single 0 1), 0) : ConfigurationVector n k 0) ∈ LinearMap.ker L)
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h
  simp [L, p, Pi.single_eq_of_ne hvw.symm] at h1

/-- The coordinates of the points, without boundary points. -/
def pointsEquiv : ConfigurationVector n k 0 ≃ᵐ (Fin k → EuclideanSpace ℝ (Fin (n + 1))) where
  toFun u := u.1
  invFun z := (z, 0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk measurable_const

/-- They carry the Lebesgue measure. -/
theorem measurePreserving_pointsEquiv :
    MeasurePreserving (pointsEquiv (n := n) (k := k)) volume volume := by
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [volume_pi, Measure.pi_of_empty]; simp⟩
  exact measurePreserving_fst

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- **Points of a domain.** Let `f` embed `M` as a compact domain of `ℝ ^ (n + 1)`.  The form
`g(x₀, …, xₖ₋₁) dx₀ ⋯ dxₖ₋₁` is absolutely integrable over configurations exactly when `g` is
Lebesgue integrable over the `k`-th power of the domain. -/
theorem isConfigurationIntegrable_domain_iff
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f)
    (hinj : Function.Injective f) (g : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → ℂ) :
    IsConfigurationIntegrable oM oN (fun (x : Fin k → M) (_ : Fin 0 → N) w =>
      g (fun v => f (x v)) * ((Matrix.det fun i j => Sum.elim
        (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x a.1) ((w i).1 a.1)))
        (fun b => b.1.elim0) (coordinateIndex n k 0 j) : ℝ) : ℂ)) ↔
      IntegrableOn g (univ.pi fun _ => range f) := by
  classical
  have hform : (fun (x : Fin k → M) (_ : Fin 0 → N) w =>
      g (fun v => f (x v)) * ((Matrix.det fun i j => Sum.elim
        (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x a.1) ((w i).1 a.1)))
        (fun b => b.1.elim0) (coordinateIndex n k 0 j) : ℝ) : ℂ)) = fun x _ w =>
      (g (fun v => f (x v)) • Complex.ofRealCLM.toLinearMap.compAlternatingMap
        (pointsVolume f x)) w := by
    funext x y w
    rw [← pointsVolume_apply]
    rfl
  rw [hform, isConfigurationIntegrable_iff_coefficient oM oN fun x _ =>
    g (fun v => f (x v)) • Complex.ofRealCLM.toLinearMap.compAlternatingMap (pointsVolume f x)]
  have hD : IntegrableOn g (univ.pi fun _ => range f) ↔
      IntegrableOn (fun z : ConfigurationVector n k 0 => g z.1)
        (Prod.fst ⁻¹' univ.pi fun _ => range f) :=
    (measurePreserving_pointsEquiv.integrableOn_comp_preimage
      pointsEquiv.measurableEmbedding (f := g)).symm
  have key : ∀ (c : Fin k → M) (e : Fin 0 → N), IntegrableOn (fun u =>
      let x := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)
      let y := fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)
      (g (fun v => f (x v)) • Complex.ofRealCLM.toLinearMap.compAlternatingMap
        (pointsVolume f x)) (configurationFrame c x e y)) (configurationTarget c e) ↔
        IntegrableOn (fun z => g z.1) (mapPoints f c '' configurationTarget c e) := fun c e =>
    (integrableOn_congr_fun (fun u _ => congrArg (fun t : ℝ => g _ * (t : ℂ))
      (pointsVolume_configurationFrame c e u)) measurableSet_target).trans
        (integrableOn_mapPoints hf hinj c e fun z => g z.1).symm
  rw [hD]
  refine (forall_congr' fun c => forall_congr' (key c)).trans ⟨fun h => ?_, fun h c e => ?_⟩
  · obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover
      (fun a : M => (extChartAt (𝓡∂ (n + 1)) a).source)
      fun a _ => extChartAt_source_mem_nhds a
    refine ((integrableOn_finite_biUnion (Fintype.piFinset fun _ : Fin k => S).finite_toSet).2
      fun c _ => h c Fin.elim0).mono_set_ae ?_
    have hnull : volume (⋃ v : Fin k, ⋃ w : Fin k, ⋃ _ : v ≠ w,
        {z : ConfigurationVector n k 0 | z.1 v = z.1 w}) = 0 := by
      simp only [measure_iUnion_null_iff]
      exact fun v w hvw => volume_coincident hvw
    filter_upwards [compl_mem_ae_iff.2 hnull] with z hz hzD
    choose x hx using fun v => hzD v (mem_univ v)
    choose c hc hxc using fun v => mem_iUnion₂.1 (hS (mem_univ (x v)))
    have hxu : ∀ v, (extChartAt (𝓡∂ (n + 1)) (c v)).symm (extChartAt (𝓡∂ (n + 1)) (c v) (x v)) =
      x v := fun v => (extChartAt _ _).left_inv (hxc v)
    refine mem_iUnion₂.2 ⟨c, by simpa using hc, (fun v => extChartAt _ _ (x v), 0),
      ⟨fun v => (extChartAt _ _).map_source (hxc v), fun v => v.elim0, fun v w hvw => ?_,
        fun v => v.elim0⟩, Prod.ext (funext fun v => (congrArg f (hxu v)).trans (hx v))
          (Subsingleton.elim _ _)⟩
    by_contra hne
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hz
    refine hz v w hne ?_
    rw [mem_ofPred_eq, ← hx v, ← hx w, ← hxu v, ← hxu w]
    exact congrArg f hvw
  · refine h.mono_set ?_
    rintro _ ⟨u, -, rfl⟩ v -
    exact mem_range_self _

/-- **The value on points of a domain.** For the orientation of the domain the integral of
`g(x₀, …, xₖ₋₁) dx₀ ⋯ dxₖ₋₁` is the Lebesgue integral of `g` over the `k`-th power of the
domain. -/
theorem configurationIntegral_domain
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f)
    (hinj : Function.Injective f)
    (hor : oM.Preserves (Manifold.Orientation.euclidean (n + 1)) f)
    {g : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → ℂ}
    (hg : IntegrableOn g (univ.pi fun _ => range f)) :
    configurationIntegral oM oN (fun (x : Fin k → M) (_ : Fin 0 → N) w =>
      g (fun v => f (x v)) * ((Matrix.det fun i j => Sum.elim
        (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x a.1) ((w i).1 a.1)))
        (fun b => b.1.elim0) (coordinateIndex n k 0 j) : ℝ) : ℂ)) =
      ∫ z in univ.pi fun _ => range f, g z := by
  classical
  have hhaar := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := 0)
  set ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 with hρ
  let r : M → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun a => Function.extend f (ρ a) 0
  have hr : ∀ a x, r a (f x) = ρ a x := fun a x => hinj.extend_apply _ _ x
  let W : (Fin k → M) → (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → ℂ := fun c z =>
    ((∏ v, r (c v) (z v) : ℝ) : ℂ)
  let D : Set (Fin k → EuclideanSpace ℝ (Fin (n + 1))) := univ.pi fun _ => range f
  have hDm : MeasurableSet D :=
    MeasurableSet.univ_pi fun _ => (isCompact_range hf.continuous).measurableSet
  have hpre : ∀ h : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → ℂ,
      ∫ z in Prod.fst ⁻¹' D, h (z : ConfigurationVector n k 0).1 = ∫ z in D, h z := fun h =>
    measurePreserving_pointsEquiv.setIntegral_preimage_emb pointsEquiv.measurableEmbedding h D
  have key : ∀ (c : Fin k → M) (e : Fin 0 → N), ∫ u in configurationTarget c e,
      configurationIntegrand oM oN (fun (x : Fin k → M) (_ : Fin 0 → N) w =>
        g (fun v => f (x v)) * ((Matrix.det fun i j => Sum.elim
          (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x a.1) ((w i).1 a.1)))
          (fun b => b.1.elim0) (coordinateIndex n k 0 j) : ℝ) : ℂ)) c e u =
        ∫ z in D, W c z * g z := fun c e => by
    rw [← hpre fun z => W c z * g z]
    have hout : ∀ z : ConfigurationVector n k 0, z.1 ∈ D → (∀ v w, v ≠ w → z.1 v ≠ z.1 w) →
        z ∉ mapPoints f c '' configurationTarget c e → W c z.1 = 0 := fun z hzD hz hzI => by
      choose x hx using fun v => hzD v (mem_univ v)
      by_contra hne
      have hxc : ∀ v, x v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source := fun v => by
        have h1 := Finset.prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 hne) v (Finset.mem_univ v)
        rw [← hx v, hr] at h1
        rw [extChartAt_source]
        exact (Manifold.chartPartition (𝓡∂ (n + 1)) M).2 (c v) (subset_tsupport _ h1)
      have hxu : ∀ v, (extChartAt (𝓡∂ (n + 1)) (c v)).symm
          (extChartAt (𝓡∂ (n + 1)) (c v) (x v)) = x v := fun v =>
        (extChartAt _ _).left_inv (hxc v)
      refine hzI ⟨(fun v => extChartAt (𝓡∂ (n + 1)) (c v) (x v), 0),
        ⟨fun v => (extChartAt _ _).map_source (hxc v), fun v => v.elim0, fun v w hvw => ?_,
          fun v => v.elim0⟩, Prod.ext (funext fun v => (congrArg f (hxu v)).trans (hx v))
            (Subsingleton.elim _ _)⟩
      by_contra hvw'
      refine hz v w hvw' ?_
      rw [← hx v, ← hx w, ← hxu v, ← hxu w]
      exact congrArg f hvw
    have hnull : volume (⋃ v : Fin k, ⋃ w : Fin k, ⋃ _ : v ≠ w,
        {z : ConfigurationVector n k 0 | z.1 v = z.1 w}) = 0 := by
      simp only [measure_iUnion_null_iff]
      exact fun v w hvw => volume_coincident hvw
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := mapPoints f c '' configurationTarget c e)
      (hDm.preimage measurable_fst).nullMeasurableSet (by
        rintro _ ⟨u, -, rfl⟩ v -
        exact mem_range_self _) (by
        filter_upwards [compl_mem_ae_iff.2 hnull] with z hz hzD
        simp only [mem_compl_iff, mem_iUnion, not_exists] at hz
        rw [hout z hzD.1 (fun v w hvw => hz v w hvw) hzD.2, zero_mul]),
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_target
        (fun u hu => hasFDerivWithinAt_mapPoints hf hu) (injOn_mapPoints hinj)]
    refine setIntegral_congr_fun measurableSet_target fun u hu => ?_
    have hsign : configurationSign oM oN c (configurationBulkPoint c u) e
        (configurationBoundaryPoint e u) = SignType.sign
          ((mapPointsDeriv f (configurationBulkPoint c u)).comp (chartTangent c e u)).det := by
      rw [det_mapPointsDeriv, ← signHom_apply, map_prod, ← SignType.castHom_apply (α := ℝ),
        map_prod, configurationSign, Fin.prod_univ_zero, mul_one]
      exact Finset.prod_congr rfl fun v _ => frameSign_eq_sign_det (hor _)
        ((extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v))
    have hdet := (pointsVolume_apply (configurationBulkPoint c u) (configurationFrame c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u))).symm.trans
        (pointsVolume_configurationFrame (f := f) c e u)
    have hW : W c (mapPoints f c u).1 = ((∏ v, ρ (c v) (configurationBulkPoint c u v) : ℝ) : ℂ) :=
      congrArg (fun t : ℝ => (t : ℂ)) (Finset.prod_congr rfl fun v _ => hr (c v) _)
    refine (congrArg₂ (fun a b : ℝ => ((((∏ v, ρ (c v) (configurationBulkPoint c u v)) *
      ∏ v : Fin 0, (Manifold.chartPartition (𝓡 n) N).1 (e v) (configurationBoundaryPoint e u v)) *
        a : ℝ) : ℂ) * (g (mapPoints f c u).1 * (b : ℂ))) hsign hdet).trans ?_
    rw [hW, Fin.prod_univ_zero, mul_one, Complex.real_smul, ← sign_mul_self]
    push_cast
    ring
  have hcont : ∀ a, ContinuousOn (r a) (range f) := fun a => by
    have hemb := (hf.continuous.isClosedEmbedding hinj).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict, hemb.toHomeomorph.isQuotientMap.continuous_iff]
    exact (ρ a).contMDiff.continuous.congr fun x => (hr a x).symm
  have hSfin := ρ.locallyFinite.finite_nonempty_of_compact
  have hS : ∀ a, a ∉ hSfin.toFinset → ∀ x, ρ a x = 0 := fun a ha x => by
    by_contra h
    exact ha (hSfin.mem_toFinset.2 ⟨x, h⟩)
  have hWz : ∀ c : Fin k → M, c ∉ Fintype.piFinset (fun _ => hSfin.toFinset) →
      ∀ z ∈ D, W c z = 0 := by
    intro c hc z hz
    simp only [Fintype.mem_piFinset, not_forall] at hc
    obtain ⟨v, hv⟩ := hc
    obtain ⟨x, hx⟩ := hz v (mem_univ v)
    exact Complex.ofReal_eq_zero.2
      (Finset.prod_eq_zero (Finset.mem_univ v) (by rw [← hx, hr, hS _ hv]))
  refine (if_pos ((isConfigurationIntegrable_domain_iff oM oN hf hinj g).2 hg)).trans ?_
  simp only [key]
  rw [finsum_eq_sum_of_support_subset _
    (s := Fintype.piFinset (fun _ => hSfin.toFinset) ×ˢ Finset.univ) fun ce hce => ?_]
  · rw [Finset.sum_product]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun hDm fun z hz => ?_
      choose x hx using fun v => hz v (mem_univ v)
      have hone : ∀ v, ∑ a ∈ hSfin.toFinset, r a (z v) = 1 := fun v => by
        rw [← hx v, ← ρ.sum_eq_one (mem_univ (x v)), finsum_eq_sum_of_support_subset]
        · exact Finset.sum_congr rfl fun a _ => hr a _
        · exact fun a ha => by_contra fun h => ha (hS a h _)
      have hsum : ∑ c ∈ Fintype.piFinset (fun _ : Fin k => hSfin.toFinset), ∏ v, r (c v) (z v) =
          1 := by
        rw [← Finset.prod_univ_sum (fun _ : Fin k => hSfin.toFinset) fun v a => r a (z v)]
        exact Finset.prod_eq_one fun v _ => hone v
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
    · refine fun c _ => hg.bdd_mul (c := 1) (ContinuousOn.aestronglyMeasurable
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_finsetProd _ fun v _ =>
          (hcont (c v)).comp (continuous_apply v).continuousOn
            fun z hz => hz v (mem_univ v))) hDm) ?_
      rw [ae_restrict_iff' hDm]
      refine .of_forall fun z hz => ?_
      choose x hx using fun v => hz v (mem_univ v)
      rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun v _ => ?_
      rw [← hx v, hr, abs_of_nonneg (ρ.nonneg _ _)]
      exact ρ.le_one _ _
  · by_contra h
    refine hce ?_
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      rw [hWz ce.1 (fun h' => h (Finset.mem_coe.2 (Finset.mem_product.2
        ⟨h', Finset.mem_univ _⟩))) z hz, zero_mul]

/-- **Two points of a domain.** Let `f` embed `M` as a compact domain of `ℝ ^ (n + 1)`.  The form
`|x₀ - x₁| ^ (-q) dx₀ dx₁` is absolutely integrable exactly when it extends smoothly to the
compactification, where `x₀ = x₁ + r ω` and the form is `r ^ (n - q) dr dω dx₁`. -/
theorem isConfigurationIntegrable_inv_dist_pow_iff
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f)
    (hinj : Function.Injective f) (hint : (interior (range f)).Nonempty) :
    IsConfigurationIntegrable oM oN (fun (x : Fin 2 → M) (_ : Fin 0 → N) w =>
      (((‖f (x 0) - f (x 1)‖ ^ q)⁻¹ * Matrix.det fun i j => Sum.elim
        (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f (x a.1) ((w i).1 a.1)))
        (fun b => b.1.elim0) (coordinateIndex n 2 0 j) : ℝ) : ℂ)) ↔ q ≤ n := by
  simp only [Complex.ofReal_mul]
  refine (isConfigurationIntegrable_domain_iff oM oN hf hinj
    fun z => (((‖z 0 - z 1‖ ^ q)⁻¹ : ℝ) : ℂ)).trans ?_
  have hball : ∀ {p : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 < r →
      (IntegrableOn (fun z : Fin 2 → EuclideanSpace ℝ (Fin (n + 1)) =>
        (((‖z 0 - z 1‖ ^ q)⁻¹ : ℝ) : ℂ)) (univ.pi fun _ => Metric.ball p r) ↔ q ≤ n) := by
    intro p r hr
    have hpi : (univ.pi fun _ => Metric.ball p r : Set (Fin 2 → EuclideanSpace ℝ (Fin (n + 1)))) =
        MeasurableEquiv.finTwoArrow ⁻¹' Metric.ball p r ×ˢ Metric.ball p r := by
      ext z
      simp [Fin.forall_fin_two]
    rw [hpi, ← integrableOn_inv_dist_pow_iff hr (p₀ := p)]
    have hvol : MeasurePreserving
        (MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin (n + 1)))) volume volume :=
      measurePreserving_finTwoArrow (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    refine (hvol.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding
      (f := fun p => (((‖p.1 - p.2‖ ^ q)⁻¹ : ℝ) : ℂ))).trans ⟨fun h => ?_, fun h => h.ofReal⟩
    exact h.re.congr (.of_forall fun _ => RCLike.ofReal_re _)
  obtain ⟨p, hp⟩ := hint
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨R, hR, hsup⟩ := (isCompact_range hf.continuous).isBounded.subset_ball_lt 0 0
  exact ⟨fun h => (hball hr).1 (h.mono_set (pi_mono fun _ _ => hsub)),
    fun h => ((hball hR).2 h).mono_set (pi_mono fun _ _ => hsup)⟩

/-- **Two points of the closed ball.** -/
theorem isConfigurationIntegrable_closedBall_iff
    (oB : Manifold.Orientation (𝓡∂ (n + 1)) (Manifold.ClosedBall (n + 1))) :
    IsConfigurationIntegrable oB oN (fun (x : Fin 2 → Manifold.ClosedBall (n + 1))
        (_ : Fin 0 → N) w =>
      (((‖(x 0).val - (x 1).val‖ ^ q)⁻¹ * Matrix.det fun i j => Sum.elim
        (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Manifold.ClosedBall.val (x a.1) ((w i).1 a.1)))
        (fun b => b.1.elim0) (coordinateIndex n 2 0 j) : ℝ) : ℂ)) ↔ q ≤ n := by
  refine isConfigurationIntegrable_inv_dist_pow_iff oB oN Manifold.ClosedBall.contMDiff_val
    (fun _ _ => Manifold.ClosedBall.ext) ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 one_pos] with x hx
  exact ⟨Manifold.ClosedBall.mk x (mem_ball_zero_iff.1 hx).le, rfl⟩

/-- **The volume of the configurations in the closed ball** is a power of the volume of the ball. -/
theorem configurationIntegral_closedBall :
    configurationIntegral (Manifold.ClosedBall.orientation (n + 1)) oN
      (fun (x : Fin k → Manifold.ClosedBall (n + 1)) (_ : Fin 0 → N) w =>
        ((Matrix.det fun i j => Sum.elim
          (fun a => EuclideanSpace.proj a.2 (mfderiv (𝓡∂ (n + 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Manifold.ClosedBall.val (x a.1) ((w i).1 a.1)))
          (fun b => b.1.elim0) (coordinateIndex n k 0 j) : ℝ) : ℂ)) =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℂ) ^ k := by
  have hrange : range (Manifold.ClosedBall.val (n := n + 1)) = Metric.closedBall 0 1 :=
    Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ mem_closedBall_zero_iff.2 y.norm_val_le,
      fun hx => ⟨Manifold.ClosedBall.mk x (mem_closedBall_zero_iff.1 hx), rfl⟩⟩
  have hfin : volume (univ.pi fun _ => Metric.closedBall 0 1 :
      Set (Fin k → EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => measure_closedBall_lt_top.ne
  have h := configurationIntegral_domain (Manifold.ClosedBall.orientation (n + 1)) oN
    Manifold.ClosedBall.contMDiff_val (fun _ _ => Manifold.ClosedBall.ext)
    Manifold.ClosedBall.preserves_val (k := k) (g := 1)
    (by rw [hrange]; exact integrableOn_const hfin)
  simp only [Pi.one_apply, one_mul, hrange] at h
  rw [h, setIntegral_const, measureReal_def, volume_pi_pi]
  simp [measureReal_def]

end Domain

section Compactification

/-- **Two points.** Every form of top degree that is smooth on the two-point configuration space of
a manifold with boundary is absolutely integrable. -/
theorem isConfigurationIntegrable_twoPoints {n : ℕ} (P : PolarisedManifold n)
    {η : P.PairForm (2 * (n + 1) + 0 * n)} (hη : IsSmoothOnTwoPoints P η) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (fun (x : Fin 2 → P.M) (_ : Fin 0 → P.N) w =>
        (η (x 0, x 1) fun i => ((w i).1 0, (w i).1 1) : ℂ)) := by
  have h0 : IsSmoothOnTwoPoints P (0 : P.PairForm n) := by
    have hr (x₀ : P.M × P.M) :
        Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀ (0 : P.PairForm n) = 0 := by
      ext u v
      rfl
    refine ⟨fun x₀ => (hr x₀).symm ▸ contDiffOn_const, fun x₀ => ⟨0, contDiffOn_const,
      fun c _ _ _ => ?_⟩⟩
    rw [hr]
    rfl
  let G : GaugeData n P.M P.N :=
    { incl := P.incl, aPart := ∅, Res := Empty, deg := Empty.elim, chi := fun r => r.elim
      chiDual := fun r => r.elim, eta := 0 }
  let j : PointFactor n 2 0 P.M P.N := PointFactor.pair (Sum.inl 0) (Sum.inl 1) _ η
  have h := isConfigurationIntegrable_regular (P := P) (G := G) rfl h0 [j]
    (by simpa [j, PointFactor.IsRegular] using hη) 1
  convert h using 4 with x y w
  rw [one_mul]
  exact congrArg _ (wedgeValue_singleton_apply (j.value G x y) w).symm

/-- **Any number of points of a closed manifold.** Every form of top degree that is smooth on the
compactified configurations is absolutely integrable. -/
theorem isConfigurationIntegrable_of_isSmoothOnCompactification {n m : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] [CompactSpace N]
    (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ}
    (hγ : FieldTheoryResults.BVBFV.IsSmoothOnCompactification γ) :
    letI := FieldTheoryResults.BVBFV.emptyChartedSpace n
    haveI := FieldTheoryResults.BVBFV.emptyIsManifold n
    IsConfigurationIntegrable (FieldTheoryResults.BVBFV.emptyOrientation n) oN
      (fun (_ : Fin 0 → Empty) y w => (γ y fun i => (w i).2 : ℂ)) :=
  QuantisationTheory.BVBFV.isConfigurationIntegrable_of_isLogForm oN
    (QuantisationTheory.BVBFV.isLogForm_of_isSmoothOnCompactification hγ)

/-- **Feynman graphs.** For every gauge fixing and interaction the integrand of each graph, a wedge
product of propagators, residual representatives and boundary fields, is absolutely integrable. -/
theorem isConfigurationIntegrable_graph {n : ℕ} (P : PolarisedManifold n) {ι : Type}
    (V : Interaction n P.M ι) (gf : GaugeFixing P) (c : ResidualBases gf) {k : ℕ}
    (τ : Fin k → V.Monomial) (l : List (c.gaugeData.variables ι).Point)
    {Γ : HalfEdge V c.gaugeData τ l → HalfEdge V c.gaugeData τ l ⊕ Fin l.length}
    (hΓ : IsGraph V c.gaugeData τ l Γ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V c.gaugeData τ l Γ) :=
  feynmanStateConverges_gaugeData P V gf c k τ l Γ hΓ

end Compactification

end

end BVBFV

namespace Supplements

open BVBFV Set
open scoped Manifold ContDiff

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- **The coordinate frame** consists of the coordinate vectors of the charts: the derivative of a
map along them is its partial derivative in the chart. -/
theorem mfderiv_configurationFrame {f : M → ℝ} {c x : Fin k → M} (e y : Fin m → N) {v : Fin k}
    (hx : x v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source)
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f (x v)) (a : Fin (n + 1)) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f (x v)
        ((configurationFrame c x e y (Fin.castAdd (m * n) (finProdFinEquiv (v, a)))).1 v) =
      fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) (c v)).symm) (range (𝓡∂ (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) (c v) (x v)) (EuclideanSpace.single a 1) := by
  have hs := (extChartAt (𝓡∂ (n + 1)) (c v)).left_inv hx
  have h := AngularForm.hasFDerivWithinAt_comp_symm (I := 𝓡∂ (n + 1)) (c v)
    ((extChartAt (𝓡∂ (n + 1)) (c v)).map_source hx) (hs.symm ▸ hf)
  rw [hs] at h
  rw [h.fderivWithin ((𝓡∂ (n + 1)).uniqueDiffOn _ (mem_range_self _))]
  simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply,
    Pi.single_eq_same]
  rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
  {x : Fin k → M} {y : Fin m → N}

variable {oM oN} in
/-- **Integrable values are those of a form:** at every configuration they change their sign when
two tangent vectors are exchanged. -/
theorem isConfigurationIntegrable_swap
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) (hx : Function.Injective x)
    (hy : Function.Injective y) (hi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m)
    {i j : Fin (k * (n + 1) + m * n)} (hij : i ≠ j) :
    F x y (w ∘ Equiv.swap i j) = -F x y w := by
  obtain ⟨Ω, hΩ⟩ := hF.1 x y hx hy hi
  rw [hΩ, hΩ, Ω.map_swap w hij]

/-- **Densities are not integrated:** the absolute value of a form of positive degree is no form,
so it is not integrable. -/
theorem not_isConfigurationIntegrable_abs (hd : k * (n + 1) + m * n ≠ 0)
    {α : (Fin k → M) → (Fin m → N) →
      ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) (hα : α x y ≠ 0) :
    ¬ IsConfigurationIntegrable oM oN fun x y w => ((|α x y w| : ℝ) : ℂ) :=
  fun h => not_isConfigurationForm_abs hd hx hy hi hα h.1

/-- The integral of the absolute value of a form is zero by convention. -/
theorem configurationIntegral_abs (hd : k * (n + 1) + m * n ≠ 0)
    {α : (Fin k → M) → (Fin m → N) →
      ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) (hα : α x y ≠ 0) :
    configurationIntegral oM oN (fun x y w => ((|α x y w| : ℝ) : ℂ)) = 0 :=
  if_neg (not_isConfigurationIntegrable_abs oM oN hd hx hy hi hα)

end Supplements
