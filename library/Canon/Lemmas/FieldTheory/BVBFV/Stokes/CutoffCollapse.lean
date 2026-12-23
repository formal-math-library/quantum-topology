/-
Cutoffs of the square of the size of a cluster under contractions of the cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterWeight
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffScaling
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightLocal
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.TameFactors

/-!
# Cutoffs at contracting clusters

Near a configuration where a cluster meets, a weight of the cluster is a sum of squares of a map
vanishing where a linear projection contracting the cluster fixes the configuration.  The
differential of its cutoff at scale `ε`, on vectors contracted by `ε`, is bounded uniformly in `ε`
and has a limit.  The integral of the cutoff's differential against a product of factors is read in
straight coordinates.

* `BVBFV.clusterContraction`: the contractions of a linear projection.
* `BVBFV.cutoffDifferential`: the differential of the cutoff of a sum of squares.
* `BVBFV.exists_cutoffDifferential_contraction_bound`,
  `BVBFV.tendsto_cutoffDifferential_contraction`: its bound and limit.
* `BVBFV.exists_straightNeighbourhood`, `BVBFV.exists_chartNeighbourhood`: neighbourhoods.
* `BVBFV.covectorProduct_straight`, `BVBFV.configurationIntegral_covectorProduct_straight`: the
  integral in straight coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Contraction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S₀ : V →L[ℝ] V}

variable (S₀) in
/-- The contraction by `t` towards the image of a projection. -/
def clusterContraction (t : ℝ) : V →L[ℝ] V :=
  S₀ + t • (ContinuousLinearMap.id ℝ V - S₀)

theorem clusterContraction_apply (t : ℝ) (v : V) :
    clusterContraction S₀ t v = S₀ v + t • (v - S₀ v) := rfl

theorem apply_clusterContraction (h : ∀ v, S₀ (S₀ v) = S₀ v) (t : ℝ) (v : V) :
    S₀ (clusterContraction S₀ t v) = S₀ v := by
  simp [clusterContraction_apply, h]

theorem clusterContraction_clusterContraction (h : ∀ v, S₀ (S₀ v) = S₀ v) (a b : ℝ) (v : V) :
    clusterContraction S₀ a (clusterContraction S₀ b v) = clusterContraction S₀ (a * b) v := by
  rw [clusterContraction_apply a, apply_clusterContraction h, clusterContraction_apply,
    clusterContraction_apply]
  module

/-- A contraction has positive determinant. -/
theorem det_clusterContraction_pos (h : ∀ v, S₀ (S₀ v) = S₀ v) {t : ℝ} (ht : 0 < t) :
    0 < (clusterContraction S₀ t).det := by
  have key : ∀ a b, (clusterContraction S₀ a).det * (clusterContraction S₀ b).det =
      (clusterContraction S₀ (a * b)).det := fun a b => by
    simp only [ContinuousLinearMap.det]
    rw [← LinearMap.det_comp]
    exact congrArg LinearMap.det (LinearMap.ext (clusterContraction_clusterContraction h a b))
  have h1 : (clusterContraction S₀ 1).det = 1 := by
    rw [ContinuousLinearMap.det, show (clusterContraction S₀ 1).toLinearMap = LinearMap.id from
      LinearMap.ext fun v => by simp [clusterContraction_apply], LinearMap.det_id]
  have hne : (clusterContraction S₀ (Real.sqrt t)).det ≠ 0 := fun h0 => by
    have := key (Real.sqrt t) (Real.sqrt t)⁻¹
    rw [h0, zero_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 ht), h1] at this
    exact zero_ne_one this
  have h2 := key (Real.sqrt t) (Real.sqrt t)
  rw [Real.mul_self_sqrt ht.le] at h2
  rw [← h2]
  exact mul_self_pos.2 hne

variable {r : ℕ} {g : V → Fin r → ℝ} {B : Set V}

/-- The differential of the cutoff at scale `ε` of a sum of squares. -/
def cutoffDifferential (g : V → Fin r → ℝ) (B : Set V) (ε : ℝ) (v : V) : V →L[ℝ] ℝ :=
  deriv (faceCutoff ε) (∑ i, g v i ^ 2) • ∑ i, (2 * g v i) •
    (ContinuousLinearMap.proj i).comp (fderivWithin ℝ g B v)

theorem cutoffDifferential_apply (ε : ℝ) (v w : V) :
    cutoffDifferential g B ε v w =
      deriv (faceCutoff ε) (∑ i, g v i ^ 2) * ∑ i, 2 * g v i * fderivWithin ℝ g B v w i := by
  simp [cutoffDifferential]

theorem cutoffDifferential_eq_zero {ε : ℝ} {v : V} (h : 2 < (∑ i, g v i ^ 2) / ε ^ 2) :
    cutoffDifferential g B ε v = 0 := by
  rw [cutoffDifferential, deriv_faceCutoff, cutoffSlope_eq_zero h, zero_div, zero_smul]

/-- A derivative within a set vanishes along a segment in the set on which the map vanishes. -/
theorem fderivWithin_apply_eq_zero_of_eventually {v e : V} (hg : DifferentiableWithinAt ℝ g B v)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), v + s • e ∈ B ∧ g (v + s • e) = 0) :
    fderivWithin ℝ g B v e = 0 := by
  have hγ : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
  have hF : HasFDerivWithinAt g (fderivWithin ℝ g B v) B (v + (0 : ℝ) • e) := by
    simpa using hg.hasFDerivWithinAt
  have h1 := hF.comp_hasDerivWithinAt (0 : ℝ) hγ.hasDerivWithinAt
    (fun s (hs : s ∈ {s : ℝ | v + s • e ∈ B}) => hs)
  have h2 := h1.hasDerivAt (h.mono fun s hs => hs.1)
  exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin r → ℝ)).congr_of_eventuallyEq
    (h.mono fun s hs => hs.2))

/-- **The differential of the cutoff on contracted vectors is bounded**, uniformly in the scale. -/
theorem exists_cutoffDifferential_contraction_bound (hconv : Convex ℝ B) (hcomp : IsCompact B)
    (hint : (interior B).Nonempty) (hg : ContDiffOn ℝ 2 g B) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ ε, 0 < ε → ∀ v' : V, ‖v'‖ ≤ R → clusterContraction S₀ ε v' ∈ B → S₀ v' ∈ B →
      (∀ ξ, fderivWithin ℝ g B (S₀ v') (S₀ ξ) = 0) →
      ∀ ξ, |cutoffDifferential g B ε (clusterContraction S₀ ε v')
          (clusterContraction S₀ ε ξ)| ≤ K * ‖ξ‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_cutoffDifferential_bound r
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_fderivWithin_lipschitz hconv hcomp hint hg
  obtain ⟨G₁, hG₁⟩ := hcomp.exists_bound_of_continuousOn
    (hg.continuousOn_fderivWithin (uniqueDiffOn_convex hconv hint) one_le_two)
  set a := ‖ContinuousLinearMap.id ℝ V - S₀‖
  refine ⟨C * (Λ * (a * |R|) * ‖S₀‖ + max G₁ 0 * a), by positivity,
    fun ε hε v' hv' hv hv₀ hD ξ => ?_⟩
  rw [cutoffDifferential_apply]
  refine (hC ε hε _ _).trans ?_
  have hd : ∀ w : V, ‖w - S₀ w‖ ≤ a * ‖w‖ := fun w =>
    (ContinuousLinearMap.id ℝ V - S₀).le_opNorm w
  have hy : ‖fderivWithin ℝ g B (clusterContraction S₀ ε v') (clusterContraction S₀ ε ξ)‖ ≤
      ε * ((Λ * (a * |R|) * ‖S₀‖ + max G₁ 0 * a) * ‖ξ‖) := by
    rw [clusterContraction_apply ε ξ, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖fderivWithin ℝ g B (clusterContraction S₀ ε v') (S₀ ξ)‖ ≤
        Λ * (ε * (a * |R|)) * (‖S₀‖ * ‖ξ‖) := by
      have hL := hΛ _ hv _ hv₀ (S₀ ξ)
      rw [hD ξ, sub_zero] at hL
      refine hL.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hΛ0) (S₀.le_opNorm ξ)
        (norm_nonneg _) (by positivity))
      rw [clusterContraction_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left ((hd v').trans (mul_le_mul_of_nonneg_left
        (hv'.trans (le_abs_self R)) (norm_nonneg _))) hε.le
    have h2 : ‖ε • fderivWithin ℝ g B (clusterContraction S₀ ε v') (ξ - S₀ ξ)‖ ≤
        ε * (max G₁ 0 * (a * ‖ξ‖)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (((fderivWithin ℝ g B _).le_opNorm _).trans
        (mul_le_mul ((hG₁ _ hv).trans (le_max_left _ _)) (hd ξ) (norm_nonneg _)
          (le_max_right _ _))) hε.le
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_left hy (div_nonneg hC0 hε.le)).trans (le_of_eq ?_)
  field_simp

/-- Along a contraction a map vanishing at the limit grows at the rate of its derivative. -/
theorem tendsto_contraction_smul {v' : V} (hg : DifferentiableWithinAt ℝ g B (S₀ v'))
    (h0 : g (S₀ v') = 0)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), clusterContraction S₀ ε v' ∈ B) :
    Tendsto (fun ε => ε⁻¹ • g (clusterContraction S₀ ε v')) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ g B (S₀ v') (v' - S₀ v'))) := by
  set s : Set ℝ := {ε | clusterContraction S₀ ε v' ∈ B}
  have hγ : HasDerivAt (fun ε : ℝ => clusterContraction S₀ ε v') (v' - S₀ v') 0 := by
    simpa [clusterContraction_apply] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (v' - S₀ v')).const_add (S₀ v')
  have hF : HasFDerivWithinAt g (fderivWithin ℝ g B (S₀ v')) B
      (clusterContraction S₀ (0 : ℝ) v') := by
    simpa [clusterContraction_apply] using hg.hasFDerivWithinAt
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1
    (hF.comp_hasDerivWithinAt (0 : ℝ) hγ.hasDerivWithinAt (fun ε (hε : ε ∈ s) => hε))
  have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[s \ {0}] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [hB, self_mem_nhdsWithin] with ε h (hε : 0 < ε) using ⟨h, hε.ne'⟩
  refine (h1.mono_left h2).congr fun ε => ?_
  simp [slope_def_module, Function.comp_apply, clusterContraction_apply, h0]

/-- **The limit of the differential of the cutoff on a contracted vector** in the kernel of the
projection. -/
theorem tendsto_cutoffDifferential_contraction (hconv : Convex ℝ B) (hint : (interior B).Nonempty)
    (hg : ContDiffOn ℝ 2 g B) {v' ξ : V} (hv₀ : S₀ v' ∈ B) (h0 : g (S₀ v') = 0) (hξ : S₀ ξ = 0)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), clusterContraction S₀ ε v' ∈ B) :
    Tendsto (fun ε => cutoffDifferential g B ε (clusterContraction S₀ ε v')
        (clusterContraction S₀ ε ξ))
      (𝓝[>] 0) (𝓝 (cutoffSlope (∑ i, fderivWithin ℝ g B (S₀ v') (v' - S₀ v') i ^ 2) *
        ∑ i, 2 * fderivWithin ℝ g B (S₀ v') (v' - S₀ v') i *
          fderivWithin ℝ g B (S₀ v') ξ i)) := by
  simp only [cutoffDifferential_apply]
  refine tendsto_cutoffDifferential self_mem_nhdsWithin
    (tendsto_contraction_smul ((hg.differentiableOn two_ne_zero) _ hv₀) h0 hB) ?_
  have hlim : Tendsto (fun ε => clusterContraction S₀ ε v') (𝓝[>] (0 : ℝ)) (𝓝[B] S₀ v') := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hB⟩
    exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) _
      (by simp)).mono_left nhdsWithin_le_nhds
  refine (((hg.continuousOn_fderivWithin (uniqueDiffOn_convex hconv hint) one_le_two).clm_apply
    (continuousOn_const (c := ξ))) _ hv₀).tendsto.comp hlim |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp [clusterContraction_apply ε ξ, hξ, smul_smul, inv_mul_cancel₀ hε.ne']

end Contraction

section Straight

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

theorem isClosed_configurationHalfSpace : IsClosed (configurationHalfSpace n k m) := by
  simp only [configurationHalfSpace, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
      ((continuous_apply i).comp continuous_fst)))

theorem isCompact_halfBall (b : ConfigurationVector n k m) (δ : ℝ) :
    IsCompact (closedBall b δ ∩ configurationHalfSpace n k m) :=
  (isCompact_closedBall b δ).inter_right isClosed_configurationHalfSpace

theorem convex_halfBall (b : ConfigurationVector n k m) (δ : ℝ) :
    Convex ℝ (closedBall b δ ∩ configurationHalfSpace n k m) :=
  (convex_closedBall b δ).inter fun u hu v hv s t hs ht _ i => by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hu i)) (mul_nonneg ht (hv i))

/-- A configuration near a point of the half space with positive heights is inside. -/
theorem halfBall_mem_nhds {b v : ConfigurationVector n k m} {δ : ℝ} (hv : v ∈ ball b δ)
    (hpos : ∀ i, 0 < v.1 i 0) : closedBall b δ ∩ configurationHalfSpace n k m ∈ 𝓝 v := by
  refine inter_mem (mem_of_superset (isOpen_ball.mem_nhds hv) ball_subset_closedBall) ?_
  filter_upwards [eventually_all.2 fun i : Fin k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
      ((continuous_apply i).comp continuous_fst)).tendsto v).eventually_const_lt (hpos i)]
    with u hu i using (hu i).le

theorem nonempty_interior_halfBall {b : ConfigurationVector n k m}
    (hb : b ∈ configurationHalfSpace n k m) {δ : ℝ} (hδ : 0 < δ) :
    (interior (closedBall b δ ∩ configurationHalfSpace n k m)).Nonempty := by
  set c : ConfigurationVector n k m := (fun _ => EuclideanSpace.single 0 1, 0)
  refine ⟨b + (δ / (2 * (‖c‖ + 1))) • c,
    mem_interior_iff_mem_nhds.2 (halfBall_mem_nhds ?_ fun i => ?_)⟩
  · rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc δ / (2 * (‖c‖ + 1)) * ‖c‖ < δ / (2 * (‖c‖ + 1)) * (2 * (‖c‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg c]) (by positivity)
      _ = δ := by field_simp
  · simpa [c] using add_pos_of_nonneg_of_pos (hb i) (by positivity : 0 < δ / (2 * (‖c‖ + 1)))

theorem straightRegion_subset_halfSpace :
    straightRegion P x₀ y₀ ⊆ configurationHalfSpace n k m := fun v hv i => by
  have h : v.1 i ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range _ (hv.1 i)
  rwa [range_modelWithCornersEuclideanHalfSpace] at h

variable (x₀ y₀) in
/-- **A neighbourhood in straight coordinates** on which the sign is constant, the charts of the
boundary are defined and points of different centres differ. -/
theorem exists_straightNeighbourhood {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ ∧
      ∀ v ∈ closedBall (straightBase P x₀ y₀) δ₁ ∩ configurationHalfSpace n k m,
        v ∈ straightRegion P x₀ y₀ ∧
        straightSign P x₀ y₀ v = straightSign P x₀ y₀ (straightBase P x₀ y₀) ∧
        (∀ b, straightBoundary P y₀ v b ∈ (extChartAt (𝓡 n) (y₀ b)).source) ∧
        IsApart P x₀ y₀ v := by
  obtain ⟨δ₀, hδ₀, hreg, -⟩ := exists_straightBall x₀ y₀ (fun _ => univ) fun _ => univ_mem
  set base := straightBase P x₀ y₀
  have hbase := straightBase_mem_region P x₀ y₀
  have hle : 𝓝[configurationHalfSpace n k m] base ≤ 𝓝[straightRegion P x₀ y₀] base := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [inter_mem (nhdsWithin_le_nhds (closedBall_mem_nhds base hδ₀))
      self_mem_nhdsWithin] with v hv using hreg hv
  have hsrc : ∀ b, ∀ᶠ v in 𝓝[configurationHalfSpace n k m] base,
      straightBoundary P y₀ v b ∈ (extChartAt (𝓡 n) (y₀ b)).source := fun b => by
    refine (((contMDiffAt_boundaryParam (hbase.2 b)).continuousAt.tendsto.comp
      (((continuous_apply b).comp continuous_snd).tendsto base)).mono_left
        nhdsWithin_le_nhds).eventually ((isOpen_extChartAt_source (y₀ b)).eventually_mem ?_)
    show straightBoundary P y₀ base b ∈ _
    rw [straightBoundary_straightBase]
    exact mem_extChartAt_source _
  have hpt : ∀ p, Tendsto (fun v => configurationPoint P.incl (straightBulk P x₀ v)
      (straightBoundary P y₀ v) p) (𝓝[straightRegion P x₀ y₀] base)
      (𝓝 (straightCentre P x₀ y₀ p)) := fun p => by
    have h' := (continuousOn_straightPoint p base hbase).tendsto
    rwa [straightBulk_straightBase, straightBoundary_straightBase] at h'
  have hsep : ∀ q : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m),
      ∀ᶠ v in 𝓝[configurationHalfSpace n k m] base,
      straightCentre P x₀ y₀ q.1 ≠ straightCentre P x₀ y₀ q.2 →
        configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) q.1 ≠
          configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) q.2 :=
    fun q => eventually_imp_distrib_left.2 fun h =>
      (((hpt q.1).prodMk_nhds (hpt q.2)).mono_left hle).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((((eventually_straightSign_eq hbase).filter_mono hle).and
      (eventually_all.2 hsrc)).and (eventually_all.2 hsep))
  refine ⟨min δ (min δ₀ (ε / 2)), by positivity, min_le_left _ _, fun v hv => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball ⟨mem_ball.2 ((mem_closedBall.1 hv.1).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε)))), hv.2⟩
  exact ⟨hreg ⟨closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hv.1,
    hv.2⟩, h1, h2, fun p p' => h3 (p, p')⟩

variable (x₀ y₀) in
/-- **A neighbourhood of configurations** in the charts, with straight coordinates near those of
the base. -/
theorem exists_chartNeighbourhood {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set ((Fin k → P.M) × (Fin m → P.N)), IsOpen U ∧ (x₀, y₀) ∈ U ∧
      (∀ x y, (x, y) ∈ U → IsInCharts (n := n) x₀ y₀ x y ∧
        ∀ b, P.incl (y b) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) ∧
      ∀ v ∈ straightRegion P x₀ y₀, (straightBulk P x₀ v, straightBoundary P y₀ v) ∈ U →
        v ∈ ball (straightBase P x₀ y₀) δ := by
  set O : Set ((Fin k → P.M) × (Fin m → P.N)) :=
    (univ.pi fun i => (extChartAt (𝓡∂ (n + 1)) (x₀ i)).source) ×ˢ univ.pi fun b =>
      (extChartAt (𝓡 n) (y₀ b)).source ∩
        P.incl ⁻¹' (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source
  have hO : IsOpen O := (isOpen_set_pi finite_univ fun i _ => isOpen_extChartAt_source _).prod
    (isOpen_set_pi finite_univ fun b _ => (isOpen_extChartAt_source _).inter
      ((isOpen_extChartAt_source _).preimage P.smooth_incl.continuous))
  let ψ : (Fin k → P.M) × (Fin m → P.N) → ConfigurationVector n k m := fun z =>
    (fun i => extChartAt (𝓡∂ (n + 1)) (x₀ i) (z.1 i), fun b => boundaryCoord P (y₀ b) (z.2 b))
  have hψ : ContinuousOn ψ O := by
    refine (continuousOn_pi.2 fun i => ?_).prodMk (continuousOn_pi.2 fun b => ?_)
    · exact (continuousOn_extChartAt (x₀ i)).comp
        ((continuous_apply i).comp continuous_fst).continuousOn fun z hz => hz.1 i trivial
    · exact fun z hz => ((contMDiffAt_boundaryCoord (hz.2 b trivial).2).continuousAt.comp
        (f := fun z : (Fin k → P.M) × (Fin m → P.N) => z.2 b)
        ((continuous_apply b).comp continuous_snd).continuousAt).continuousWithinAt
  refine ⟨O ∩ ψ ⁻¹' ball (straightBase P x₀ y₀) δ, hψ.isOpen_inter_preimage hO isOpen_ball,
    ⟨⟨fun i _ => mem_extChartAt_source _, fun b _ =>
      ⟨mem_extChartAt_source _, mem_extChartAt_source _⟩⟩, mem_ball_self hδ⟩,
    fun x y h => ⟨⟨fun i => h.1.1 i trivial, fun b => (h.1.2 b trivial).1⟩,
      fun b => (h.1.2 b trivial).2⟩, fun v hv h => ?_⟩
  have e : ψ (straightBulk P x₀ v, straightBoundary P y₀ v) = v :=
    Prod.ext (funext fun i => (extChartAt (𝓡∂ (n + 1)) (x₀ i)).right_inv (hv.1 i))
      (funext fun b => boundaryCoord_boundaryParam (hv.2 b))
  exact e ▸ h.2

variable {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}

/-- **The cutoff's differential times the factors in straight coordinates**, where the weight is a
sum of squares. -/
theorem covectorProduct_straight (hincl : G.incl = P.incl) {Q : PointFunction k m P.M P.N}
    (hQ : Q.IsSmooth (n := n)) {r : ℕ} {g : ConfigurationVector n k m → Fin r → ℝ}
    {B : Set (ConfigurationVector n k m)} (hg : ContDiffOn ℝ 2 g B)
    (hQg : ∀ u ∈ B,
      Q.eval P.incl (straightBulk P x₀ u) (straightBoundary P y₀ u) = ∑ i, g u i ^ 2)
    {v : ConfigurationVector n k m} (hv : v ∈ straightRegion P x₀ y₀) (hpos : ∀ i, 0 < v.1 i 0)
    (hB : B ∈ 𝓝 v) (ε : ℝ) (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) :
    covectorProduct G S (Q.comp (faceCutoff ε)) (straightBulk P x₀ v) (straightBoundary P y₀ v)
        (⇑(straightTangent P x₀ y₀ v) ∘ w) =
      (wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
        (0 : Fin 1) (cutoffDifferential g B ε v)⟩ :: straightList x₀ y₀ G S v) w : ℂ) := by
  obtain ⟨L, hL, hLw⟩ :=
    hasFDerivAt_eval_straight hincl (hQ.comp (contDiff_faceCutoff ε)) hv hpos
  have hgv : HasFDerivAt g (fderivWithin ℝ g B v) v :=
    ((hg.differentiableOn two_ne_zero) v (mem_of_mem_nhds hB)).hasFDerivWithinAt.hasFDerivAt hB
  have hgi : ∀ i, HasFDerivAt (fun u => g u i ^ 2)
      ((2 * g v i) • (ContinuousLinearMap.proj i).comp (fderivWithin ℝ g B v)) v := fun i => by
    simpa [pow_one] using
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).hasFDerivAt.comp v
        hgv).pow 2)
  have hF : HasFDerivAt (fun u => (Q.comp (faceCutoff ε)).eval G.incl (straightBulk P x₀ u)
      (straightBoundary P y₀ u)) (cutoffDifferential g B ε v) v := by
    refine (((hasDerivAt_faceCutoff ε _).congr_deriv (deriv_faceCutoff ε _).symm).comp_hasFDerivAt v
      (HasFDerivAt.fun_sum fun i _ => hgi i)).congr_of_eventuallyEq ?_
    filter_upwards [hB] with u hu
    simp only [PointFunction.eval_comp, hincl, hQg u hu, Function.comp_apply]
  simp only [covectorProduct]
  rw [wedgeValue_cons_straight hincl S hv _ hLw w, hL.unique hF]

/-- **The integral of a weighted differential times the factors in straight coordinates.** -/
theorem configurationIntegral_covectorProduct_straight (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    {φ : PointFunction k m P.M P.N} (hφ : φ.IsSmooth (n := n))
    {f : (Fin k → P.M) × (Fin m → P.N) → ℝ} (hf : Continuous f)
    (hsupp : ∀ x y, f (x, y) ≠ 0 → IsInCharts (n := n) x₀ y₀ x y ∧
      ∀ b, P.incl (y b) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) :
    let h := fun v => straightSign P x₀ y₀ v *
      (f (straightBulk P x₀ v, straightBoundary P y₀ v) *
        wedgeValue (⟨1, φ.covector G (straightBulk P x₀ v) (straightBoundary P y₀ v)⟩ ::
            valueList G S (straightBulk P x₀ v) (straightBoundary P y₀ v))
          (⇑(straightTangent P x₀ y₀ v) ∘ ⇑(configurationBasis n k m)))
    IntegrableOn h (straightInterior P x₀ y₀) ∧
      configurationIntegral P.orientation P.boundaryOrientation
          (fun x y w => (f (x, y) : ℂ) * covectorProduct G S φ x y w) =
        ((∫ v in straightInterior P x₀ y₀, h v : ℝ) : ℂ) := by
  intro h
  set F := fun x y w => (f (x, y) : ℂ) * covectorProduct G S φ x y w
  have hint : IsConfigurationIntegrable P.orientation P.boundaryOrientation F :=
    IsConfigurationIntegrable.mul_continuous (by
      simpa using PointFunction.isConfigurationIntegrable_covector hincl heta hφ S hS 1) hf
  have hF : IsTopForm (n := n) F := fun x y => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
      (⟨1, φ.covector G x y⟩ :: valueList G S x y) (k * (n + 1) + m * n)
    exact ⟨(f (x, y) : ℂ) • Complex.ofRealLI.toLinearMap.compAlternatingMap Ω,
      fun w => by simp [F, covectorProduct, hΩ]⟩
  have hs : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F x y w = 0 := fun x y hxy w => by
    simp [F, by_contra fun h0 => hxy (hsupp x y h0)]
  have hc : straightCoefficient P x₀ y₀ F = fun v => ((h v : ℝ) : ℂ) := funext fun v => by
    simp [straightCoefficient, F, h, covectorProduct]
  have hst := ae_straightTarget_eq_straightInterior (P := P) (x₀ := x₀) (y₀ := y₀)
  have h1 := (isConfigurationIntegrable_iff_straight hF hs).1 hint
  rw [hc, integrableOn_congr_set_ae hst] at h1
  have h2 : IntegrableOn (fun v => h v) (straightInterior P x₀ y₀) := by
    simpa [IntegrableOn] using Integrable.re h1
  refine ⟨h2, ?_⟩
  rw [configurationIntegral_eq_straight hF hs hint, hc, setIntegral_congr_set hst,
    integral_complex_ofReal]

end Straight

end BVBFV
