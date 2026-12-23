/-
Smooth weights vanishing to second order exactly where a cluster meets.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterBlowup
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterLocus
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weights of clusters

Cutting configurations off near the locus of a cluster needs a smooth nonnegative function of the
points which vanishes exactly on the locus and is comparable with the square of the size of the
cluster.  It is a sum of squares: of the differences, at the points of the cluster and at its
first point, of finitely many functions which are coordinates near every point of the manifold,
and, for a cluster at the boundary, of a function measuring the distance to the boundary.

* `BVBFV.exists_boundaryClusterWeight`, `BVBFV.exists_interiorClusterWeight`: the weights.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} (P : PolarisedManifold n)

/-- Finitely many smooth functions separate the points and near every point bound the distances
in the chart there; a smooth nonnegative function vanishes exactly on the boundary and near it
bounds the height. -/
theorem exists_chartFunctions :
    ∃ (A : Type) (_ : Fintype A) (e : A → P.M → ℝ) (τ : P.M → ℝ),
      (∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (e a)) ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ τ ∧
      (∀ x x', (∀ a, e a x = e a x') → x = x') ∧
      (∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x)) ∧
      ∀ X : P.M, ∃ C : ℝ, 0 ≤ C ∧
        ∃ U ∈ 𝓝[range (𝓡∂ (n + 1))] extChartAt (𝓡∂ (n + 1)) X X,
          U ⊆ (extChartAt (𝓡∂ (n + 1)) X).target ∧
          (∀ z ∈ U, ∀ z' ∈ U, ‖z - z'‖ ≤ C * ‖fun a =>
            e a ((extChartAt (𝓡∂ (n + 1)) X).symm z) -
              e a ((extChartAt (𝓡∂ (n + 1)) X).symm z')‖) ∧
          ((𝓡∂ (n + 1)).IsBoundaryPoint X →
            ∀ z ∈ U, z 0 ≤ C * τ ((extChartAt (𝓡∂ (n + 1)) X).symm z)) := by
  obtain ⟨ι, f, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡∂ (n + 1))
    (isClosed_univ : IsClosed (univ : Set P.M)) fun _ _ => univ_mem
  have := f.fintype
  let φ : ι → P.M → EuclideanSpace ℝ (Fin (n + 1)) := fun i x =>
    f i x • extChartAt (𝓡∂ (n + 1)) (f.c i) x
  have hφ : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (φ i) :=
    fun i => (f i).contMDiff_smul contMDiffOn_extChartAt
  have hφl : ∀ i l, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ fun x => φ i x l := fun i l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contMDiff.comp (hφ i)
  have hφa : ∀ i l x, φ i x l = f i x * extChartAt (𝓡∂ (n + 1)) (f.c i) x l :=
    fun i l x => rfl
  have hnonneg : ∀ i x, 0 ≤ φ i x 0 := fun i x => by
    have h : extChartAt (𝓡∂ (n + 1)) (f.c i) x ∈ range (𝓡∂ (n + 1)) := mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact (hφa i 0 x).symm ▸ mul_nonneg (f i).nonneg h
  let τ : P.M → ℝ := fun x => ∑ i, φ i x 0
  have hτ : ∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x) := fun x => by
    refine ⟨Finset.sum_nonneg fun i _ => hnonneg i x, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i x]
    refine ⟨fun h => ?_, fun h i _ => ?_⟩
    · have h0 := h (f.ind x (mem_univ x)) (Finset.mem_univ _)
      exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (f.mem_chartAt_ind_source x (mem_univ x))).2
          (by rwa [hφa, f.apply_ind x (mem_univ x), one_mul] at h0)
    · rw [hφa]
      by_cases hi : f i x = 0
      · rw [hi, zero_mul]
      · rw [(Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
          ((f i).support_subset_source hi)).1 h, mul_zero]
  refine ⟨ι × Option (Fin (n + 1)), inferInstance,
    fun a x => a.2.elim (f a.1 x) fun l => φ a.1 x l, τ, ?_,
    contMDiff_finsetSum fun i _ => hφl i 0, fun x x' h => ?_, hτ, fun X => ?_⟩
  · rintro ⟨i, _ | l⟩
    · exact (f i).contMDiff
    · exact hφl i l
  · set i := f.ind x (mem_univ x)
    have h1 : f i x' = 1 := (h (i, none)).symm.trans (f.apply_ind x (mem_univ x))
    refine (extChartAt (𝓡∂ (n + 1)) (f.c i)).injOn (f.mem_extChartAt_ind_source x (mem_univ x))
      (f.mem_extChartAt_source_of_eq_one h1) ?_
    ext l
    have h2 := h (i, some l)
    simp only [Option.elim_some, φ] at h2
    rwa [h1, f.apply_ind x (mem_univ x), one_smul, one_smul] at h2
  set i := f.ind X (mem_univ X)
  set ψ := extChartAt (𝓡∂ (n + 1)) X
  set χ := extChartAt (𝓡∂ (n + 1)) (f.c i)
  have hXs : X ∈ χ.source := f.mem_extChartAt_ind_source X (mem_univ X)
  obtain ⟨K, t, ht, hK⟩ := (contDiffWithinAt_ext_coord_change (I := 𝓡∂ (n + 1)) (n := 1) X (f.c i)
    (y := χ X) (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨χ.map_source hXs, by
        rw [mem_preimage, χ.left_inv hXs]; exact mem_extChartAt_source _⟩)
    ).exists_lipschitzOnWith (𝓡∂ (n + 1)).convex_range
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_norm_le_coordinateNorm (n := n)
  have hV : t ∩ (χ.target ∩ χ.symm ⁻¹' ψ.source) ∈ 𝓝[range (𝓡∂ (n + 1))] χ X :=
    inter_mem ht (inter_mem (extChartAt_target_mem_nhdsWithin' hXs)
      (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm'' (χ.map_source hXs)).preimage_mem_nhds
        (by rw [χ.left_inv hXs]; exact extChartAt_source_mem_nhds X))))
  set V := t ∩ (χ.target ∩ χ.symm ⁻¹' ψ.source)
  let π : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w => horizontalLift n (horizontalPart w)
  have hπ : (𝓡∂ (n + 1)).IsBoundaryPoint X → Tendsto π (𝓝[range (𝓡∂ (n + 1))] χ X)
      (𝓝[range (𝓡∂ (n + 1))] χ X) := fun hX => by
    have h0 : χ X 0 = 0 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (f.mem_chartAt_ind_source X (mem_univ X))).1 hX
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun w => ?_⟩
    · have h : Continuous π := by
        simpa [π, Function.comp_def] using
          (horizontalLift n).continuous.comp (horizontalProj n).continuous
      simpa [π, horizontalLift_horizontalPart h0] using
        (h.tendsto (χ X)).mono_left nhdsWithin_le_nhds
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact (horizontalLift_apply_zero _).symm.le
  have hQ : ∀ᶠ p in 𝓝 X, p ∈ χ.source ∧ f i p = 1 ∧ χ p ∈ V ∧
      ((𝓡∂ (n + 1)).IsBoundaryPoint X → π (χ p) ∈ V) := by
    have h : Tendsto χ (𝓝 X) (𝓝[range (𝓡∂ (n + 1))] χ X) :=
      tendsto_nhdsWithin_iff.2
        ⟨continuousAt_extChartAt' hXs, Eventually.of_forall fun p => mem_range_self _⟩
    refine Eventually.and (extChartAt_source_mem_nhds' hXs) ?_
    refine (f.eventuallyEq_one X (mem_univ X)).and ((h.eventually hV).and ?_)
    exact eventually_imp_distrib_left.2 fun hX => ((hπ hX).comp h).eventually hV
  refine ⟨K * C₀, mul_nonneg K.coe_nonneg (zero_le_one.trans hC₀1), _,
    inter_mem (extChartAt_target_mem_nhdsWithin X) (nhdsWithin_le_nhds
      ((continuousAt_extChartAt_symm'' (ψ.map_source (mem_extChartAt_source X))).preimage_mem_nhds
        (by rw [ψ.left_inv (mem_extChartAt_source X)]; exact hQ))),
    inter_subset_left, fun z hz z' hz' => ?_, fun hX z hz => ?_⟩
  · obtain ⟨hps, hp1, hpV, -⟩ := hz.2
    obtain ⟨hps', hp1', hpV', -⟩ := hz'.2
    have hlip := hK.norm_sub_le hpV.1 hpV'.1
    simp only [Function.comp_apply] at hlip
    rw [χ.left_inv hps, χ.left_inv hps', ψ.right_inv hz.1, ψ.right_inv hz'.1] at hlip
    refine hlip.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC₀ _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_) (zero_le_one.trans hC₀1)))
        K.coe_nonneg
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ (i, some l))
    change ‖χ (ψ.symm z) l - χ (ψ.symm z') l‖ = ‖φ i (ψ.symm z) l - φ i (ψ.symm z') l‖
    rw [hφa, hφa, hp1, hp1', one_mul, one_mul]
  · obtain ⟨hps, hp1, hpV, hpV0⟩ := hz.2
    have hπV := hpV0 hX
    set p := ψ.symm z
    have h0 : ψ (χ.symm (π (χ p))) 0 = 0 := by
      refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := X)
        (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact hπV.2.2)).1 ?_
      refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := f.c i)
        (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact χ.map_target hπV.2.1)).2 ?_
      rw [χ.right_inv hπV.2.1]
      exact horizontalLift_apply_zero _
    have hlip := hK.norm_sub_le hpV.1 hπV.1
    simp only [Function.comp_apply] at hlip
    rw [χ.left_inv hps, ψ.right_inv hz.1] at hlip
    have hd : χ p - π (χ p) = EuclideanSpace.single 0 (χ p 0) := by
      ext l
      refine Fin.cases ?_ (fun l => ?_) l <;> simp [π, horizontalPart, Fin.succ_ne_zero]
    rw [hd, PiLp.norm_single, Real.norm_eq_abs] at hlip
    have hval : χ p 0 = φ i p 0 := by rw [hφa, hp1, one_mul]
    have hge : 0 ≤ χ p 0 := hval.symm ▸ hnonneg i p
    have hle : χ p 0 ≤ τ p := hval.trans_le
      (Finset.single_le_sum (fun j _ => hnonneg j p) (Finset.mem_univ i))
    calc z 0 ≤ |(z - ψ (χ.symm (π (χ p)))) 0| := by
          rw [PiLp.sub_apply, h0, sub_zero]; exact le_abs_self _
      _ ≤ ‖z - ψ (χ.symm (π (χ p)))‖ := (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (z - ψ (χ.symm (π (χ p)))) 0)
      _ ≤ K * |χ p 0| := hlip
      _ ≤ K * C₀ * τ p := by
          rw [abs_of_nonneg hge, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (hle.trans (le_mul_of_one_le_left (hge.trans hle) hC₀1)) K.coe_nonneg

variable {P}

/-- The differences of two families of arguments at a configuration. -/
def argumentGap {r : ℕ} (a b : Fin r → PointArgument k m P.M P.N) (x : Fin k → P.M)
    (y : Fin m → P.N) : Fin r → ℝ :=
  fun i => (a i).eval P.incl x y - (b i).eval P.incl x y

/-- The sum of the squared differences of two families of smooth arguments is a smooth
function. -/
theorem exists_squareSum {r : ℕ} (a b : Fin r → PointArgument k m P.M P.N)
    (ha : ∀ i, (a i).IsSmooth (n := n)) (hb : ∀ i, (b i).IsSmooth (n := n)) :
    ∃ Q : PointFunction k m P.M P.N, Q.IsSmooth (n := n) ∧
      ∀ x y, Q.eval P.incl x y = ∑ i, argumentGap a b x y i ^ 2 := by
  refine ⟨⟨r + r, Fin.append a b, fun v => ∑ i, (v (Fin.castAdd r i) - v (Fin.natAdd r i)) ^ 2⟩,
    ⟨fun i => ?_, ?_⟩, fun x y => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using ha i
    · simpa only [Fin.append_right] using hb i
  · show ContDiff ℝ ∞ fun v : Fin (r + r) → ℝ =>
      ∑ i : Fin r, (v (Fin.castAdd r i) - v (Fin.natAdd r i)) ^ 2
    exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ (Fin.castAdd r i)).sub
      (contDiff_apply ℝ ℝ (Fin.natAdd r i))).pow 2
  · simp only [PointFunction.eval, PointFunction.values, argumentGap, Fin.append_left,
      Fin.append_right]

variable {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

theorem contDiffOn_argumentGap {r : ℕ} {p p' : Fin r → Fin k ⊕ Fin m}
    {h h' : Fin r → P.M → ℝ} (hh : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (h i))
    (hh' : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (h' i)) :
    ContDiffOn ℝ 2 (fun v => argumentGap (fun i => .point (p i) (h i))
        (fun i => .point (p' i) (h' i)) (straightBulk P x₀ v) (straightBoundary P y₀ v))
      (straightRegion P x₀ y₀) := by
  have key : ∀ (q : Fin k ⊕ Fin m) (f : P.M → ℝ), ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ 2 (fun v => f (configurationPoint P.incl (straightBulk P x₀ v)
        (straightBoundary P y₀ v) q)) (straightRegion P x₀ y₀) := fun q f hf => by
    have h1 : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ q)).symm)
        (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ q)).target :=
      contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
    exact ((h1.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top)).comp
      (configurationPosition q).contDiff.contDiffOn
        fun v hv => configurationPosition_mem_target hv q).congr fun v hv =>
          congrArg f (straightPoint_eq hv q)
  exact contDiffOn_pi.2 fun i => (key _ _ (hh i)).sub (key _ _ (hh' i))

variable (x₀ y₀) in
/-- Near a base configuration in the half spaces the positions are where prescribed. -/
theorem exists_straightBall (U : Fin k ⊕ Fin m → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hU : ∀ p, U p ∈ 𝓝[range (𝓡∂ (n + 1))]
      extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p) (straightCentre P x₀ y₀ p)) :
    ∃ δ, 0 < δ ∧
      closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m ⊆
        straightRegion P x₀ y₀ ∧
      ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m, ∀ p,
        configurationPosition p v ∈ U p := by
  have hev : ∀ᶠ v in 𝓝[configurationHalfSpace n k m] straightBase P x₀ y₀,
      ∀ p, configurationPosition p v ∈
        U p ∩ (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p)).target := by
    refine eventually_all.2 fun p => ?_
    have hbase : configurationPosition p (straightBase P x₀ y₀) =
        extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p) (straightCentre P x₀ y₀ p) := by
      rcases p with i | b
      · rfl
      · exact (extChartAt_incl (mem_extChartAt_source _)).symm
    have ht : Tendsto (configurationPosition p)
        (𝓝[configurationHalfSpace n k m] straightBase P x₀ y₀)
        (𝓝[range (𝓡∂ (n + 1))] configurationPosition p (straightBase P x₀ y₀)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨((configurationPosition p).continuous.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [range_modelWithCornersEuclideanHalfSpace]
      rcases p with i | b
      · exact hv i
      · exact (horizontalLift_apply_zero _).symm.le
    rw [hbase] at ht
    exact ht.eventually (inter_mem (hU p) (extChartAt_target_mem_nhdsWithin _))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hsub : closedBall (straightBase P x₀ y₀) (ε / 2) ∩ configurationHalfSpace n k m ⊆
      ball (straightBase P x₀ y₀) ε ∩ configurationHalfSpace n k m :=
    inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hε))
  exact ⟨ε / 2, half_pos hε, fun v hv => ⟨fun i => (hball (hsub hv) (Sum.inl i)).2,
    fun b => (hball (hsub hv) (Sum.inr b)).2⟩, fun v hv p => (hball (hsub hv) p).1⟩

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

variable (P) in
/-- **The weight of a cluster at the boundary.**  A smooth nonnegative function of configurations
vanishes exactly on the locus of the cluster and near it is a sum of squares of functions
comparable with the relative positions. -/
theorem exists_boundaryClusterWeight :
    ∃ Q : PointFunction k m P.M P.N, Q.IsSmooth (n := n) ∧
      (∀ x y, 0 ≤ Q.eval P.incl x y) ∧
      (∀ x y, Q.eval P.incl x y = 0 ↔ (x, y) ∈ boundaryLocus P σ π) ∧
      ∀ x₀ y₀, (x₀, y₀) ∈ boundaryLocus P σ π →
        ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
          ∃ (r : ℕ) (g : ConfigurationVector n k m → Fin r → ℝ),
          closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m ⊆
            straightRegion P x₀ y₀ ∧
          ContDiffOn ℝ 2 g
            (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m) ∧
          ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
            Q.eval P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) = ∑ i, g v i ^ 2 ∧
            ((boundaryModelCoordinates σ π v).2 = 0 → g v = 0) ∧
            c * ‖(boundaryModelCoordinates σ π v).2‖ ≤ ‖g v‖ := by
  obtain ⟨A, _, e, τ, he, hτs, hinj, hτ, hloc⟩ := exists_chartFunctions P
  let q : Fin (k' + 1) ⊕ Fin m' → Fin k ⊕ Fin m := Sum.map (σ ∘ Sum.inl) (π ∘ Sum.inl)
  let q₀ : Fin k ⊕ Fin m := Sum.inl (σ (Sum.inl 0))
  let E := (Fintype.equivFin (((Fin (k' + 1) ⊕ Fin m') × A) ⊕ Unit)).symm
  let p : Fin _ → Fin k ⊕ Fin m := fun i => Sum.elim (fun j => q j.1) (fun _ => q₀) (E i)
  let h₁ : Fin _ → P.M → ℝ := fun i => Sum.elim (fun j => e j.2) (fun _ => τ) (E i)
  let h₂ : Fin _ → P.M → ℝ := fun i => Sum.elim (fun j => e j.2) (fun _ _ => 0) (E i)
  have hh₁ : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (h₁ i) := fun i => by
    rcases hi : E i with j | j <;> simp only [h₁, hi, Sum.elim_inl, Sum.elim_inr]
    · exact he j.2
    · exact hτs
  have hh₂ : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (h₂ i) := fun i => by
    rcases hi : E i with j | j <;> simp only [h₂, hi, Sum.elim_inl, Sum.elim_inr]
    · exact he j.2
    · exact contMDiff_const
  let G := argumentGap (P := P) (fun i => .point (p i) (h₁ i)) fun i => .point q₀ (h₂ i)
  obtain ⟨Q, hQ, hQe⟩ := exists_squareSum (P := P) (k := k) (m := m)
    (fun i => .point (p i) (h₁ i)) (fun i => .point q₀ (h₂ i)) hh₁ hh₂
  have hGl : ∀ x y c l, G x y (E.symm (Sum.inl (c, l))) =
      e l (configurationPoint P.incl x y (q c)) - e l (x (σ (Sum.inl 0))) := fun x y c l => by
    simp [G, argumentGap, PointArgument.eval, p, h₁, h₂, q₀, configurationPoint]
  have hGr : ∀ x y, G x y (E.symm (Sum.inr ())) = τ (x (σ (Sum.inl 0))) := fun x y => by
    simp [G, argumentGap, PointArgument.eval, p, h₁, h₂, q₀, configurationPoint]
  have hG : ∀ x y, G x y = 0 ↔ (∀ c, configurationPoint P.incl x y (q c) = x (σ (Sum.inl 0))) ∧
      (𝓡∂ (n + 1)).IsBoundaryPoint (x (σ (Sum.inl 0))) := fun x y => by
    rw [funext_iff, E.symm.surjective.forall, Sum.forall, Prod.forall]
    simp only [hGl, Pi.zero_apply, sub_eq_zero]
    refine and_congr (forall_congr' fun c => ⟨hinj _ _, fun h l => congrArg (e l) h⟩) ?_
    exact ⟨fun h => (hτ _).2.1 ((hGr x y).symm.trans (h ())),
      fun h _ => (hGr x y).trans ((hτ _).2.2 h)⟩
  refine ⟨Q, hQ, fun x y => by rw [hQe]; exact Finset.sum_nonneg fun i _ => sq_nonneg _,
    fun x y => ?_, fun x₀ y₀ h₀ => ?_⟩
  · rw [hQe, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]
    refine (funext_iff.symm.trans (hG x y)).trans ?_
    rw [Sum.forall]
    exact and_comm
  set X := x₀ (σ (Sum.inl 0))
  have hcentre : ∀ c, straightCentre P x₀ y₀ (q c) = X := fun c => c.rec h₀.2.1 h₀.2.2
  obtain ⟨C, hC, U, hU, hUt, hlip, hht⟩ := hloc X
  obtain ⟨δ, hδ, hreg, hpos⟩ := exists_straightBall x₀ y₀
    (fun p => {z | straightCentre P x₀ y₀ p = X → z ∈ U})
    fun p => eventually_imp_distrib_left.2 fun h => h.symm ▸ hU
  set D := (2 + ‖horizontalProj n‖) * C + 1
  have hD : 0 < D := by positivity
  refine ⟨δ, D⁻¹, hδ, inv_pos.2 hD, _,
    fun v => G (straightBulk P x₀ v) (straightBoundary P y₀ v), hreg,
    (contDiffOn_argumentGap hh₁ hh₂).mono hreg, fun v hv => ?_⟩
  set x := v.1 (σ (Sum.inl 0))
  have hpt₀ : straightBulk P x₀ v (σ (Sum.inl 0)) = (extChartAt (𝓡∂ (n + 1)) X).symm x :=
    straightPoint_eq (hreg hv) (Sum.inl (σ (Sum.inl 0)))
  have hpt : ∀ c, configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v)
      (q c) = (extChartAt (𝓡∂ (n + 1)) X).symm (configurationPosition (q c) v) :=
    fun c => by rw [← hcentre c]; exact straightPoint_eq (hreg hv) _
  have hx : x ∈ U := hpos v hv q₀ rfl
  refine ⟨hQe _ _, fun hz => ?_, ?_⟩
  · have hx0 : x 0 = 0 := by
      simpa [boundaryModelCoordinates, configurationPosition_inl] using congrArg Prod.fst hz
    have hxx : horizontalLift n (horizontalPart x) = x := horizontalLift_horizontalPart hx0
    refine (hG _ _).2 ⟨fun c => ?_, ?_⟩
    · rw [hpt, hpt₀]
      congr 1
      rcases c with i | c
      · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
        · rfl
        · simpa [boundaryModelCoordinates, configurationPosition_inl, hxx, sub_eq_zero, q, x]
            using congrFun (congrArg (fun s => s.2.1) hz) i
      · have h : v.2 (π (Sum.inl c)) = horizontalPart x := by
          simpa [boundaryModelCoordinates, configurationPosition_inl, sub_eq_zero, x]
            using congrFun (congrArg (fun s => s.2.2) hz) c
        exact (congrArg (horizontalLift n) h).trans hxx
    · rw [hpt₀]
      refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := X)
        (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
            exact (extChartAt _ X).map_target (hUt hx))).2 ?_
      rw [(extChartAt _ X).right_inv (hUt hx)]
      exact hx0
  · set g := G (straightBulk P x₀ v) (straightBoundary P y₀ v) with hg
    have hd : ∀ c, ‖configurationPosition (q c) v - x‖ ≤ C * ‖g‖ := fun c => by
      refine (hlip _ (hpos v hv _ (hcentre c)) x hx).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_) hC)
      rw [← hpt, ← hpt₀, ← hGl, ← hg]
      exact norm_le_pi_norm g _
    have hh : |x 0| ≤ C * ‖g‖ := by
      rw [abs_of_nonneg (hv.2 _)]
      refine (hht h₀.1 x hx).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [← hpt₀, ← hGr _ (straightBoundary P y₀ v), ← hg]
      exact (Real.le_norm_self _).trans (norm_le_pi_norm g _)
    have h1 : 0 ≤ C * ‖g‖ := mul_nonneg hC (norm_nonneg _)
    have h2 : 0 ≤ ‖horizontalProj n‖ * (C * ‖g‖) := mul_nonneg (norm_nonneg _) h1
    refine (inv_mul_le_iff₀ hD).2 (le_trans ?_
      (show (2 + ‖horizontalProj n‖) * (C * ‖g‖) ≤ D * ‖g‖ by
        simp only [D]; nlinarith [norm_nonneg g]))
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2
      ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩⟩
    · simp only [boundaryModelCoordinates, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, configurationPosition_inl]
      change |x 0| ≤ _
      linarith
    · rw [show (boundaryModelCoordinates σ π v).2.2.1 i =
          (configurationPosition (q (Sum.inl i.succ)) v - x) +
            (x - horizontalLift n (horizontalPart x)) by
        simp [boundaryModelCoordinates, configurationPosition_inl, q, x]]
      have hfoot : x - horizontalLift n (horizontalPart x) = EuclideanSpace.single 0 (x 0) := by
        ext l
        refine Fin.cases ?_ (fun l => ?_) l <;> simp [horizontalPart, Fin.succ_ne_zero]
      refine (norm_add_le _ _).trans ?_
      rw [hfoot, PiLp.norm_single, Real.norm_eq_abs]
      linarith [hd (Sum.inl i.succ)]
    · rw [show (boundaryModelCoordinates σ π v).2.2.2 c =
          horizontalProj n (configurationPosition (q (Sum.inr c)) v - x) by
        simp [boundaryModelCoordinates, configurationPosition_inl, configurationPosition_inr,
          q, x, map_sub]]
      have h := ((horizontalProj n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hd (Sum.inr c)) (norm_nonneg _))
      linarith

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

variable (P) in
/-- **The weight of a cluster in the interior.**  A smooth nonnegative function of configurations
vanishes exactly where the points of the cluster agree and near there is a sum of squares of
functions comparable with the relative positions. -/
theorem exists_interiorClusterWeight :
    ∃ Q : PointFunction k m P.M P.N, Q.IsSmooth (n := n) ∧
      (∀ x y, 0 ≤ Q.eval P.incl x y) ∧
      (∀ x y, Q.eval P.incl x y = 0 ↔ (x, y) ∈ interiorLocus P σ) ∧
      ∀ x₀ y₀, (x₀, y₀) ∈ interiorLocus (m := m) P σ →
        ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
          ∃ (r : ℕ) (g : ConfigurationVector n k m → Fin r → ℝ),
          closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m ⊆
            straightRegion P x₀ y₀ ∧
          ContDiffOn ℝ 2 g
            (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m) ∧
          ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
            Q.eval P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) = ∑ i, g v i ^ 2 ∧
            ((interiorModelCoordinates σ v).2 = 0 → g v = 0) ∧
            c * ‖(interiorModelCoordinates σ v).2‖ ≤ ‖g v‖ := by
  obtain ⟨A, _, e, τ, he, hτs, hinj, hτ, hloc⟩ := exists_chartFunctions P
  let q : Fin (j + 2) → Fin k ⊕ Fin m := fun i => Sum.inl (σ (Sum.inl i))
  let E := (Fintype.equivFin (Fin (j + 1) × A)).symm
  let G := argumentGap (P := P) (fun i => .point (q (E i).1.succ) (e (E i).2))
    fun i => .point (q 0) (e (E i).2)
  obtain ⟨Q, hQ, hQe⟩ := exists_squareSum (P := P) (k := k) (m := m)
    (fun i => .point (q (E i).1.succ) (e (E i).2)) (fun i => .point (q 0) (e (E i).2))
    (fun _ => he _) (fun _ => he _)
  have hGe : ∀ x y i l, G x y (E.symm (i, l)) =
      e l (x (σ (Sum.inl i.succ))) - e l (x (σ (Sum.inl 0))) := fun x y i l => by
    simp [G, argumentGap, PointArgument.eval, q, configurationPoint]
  have hG : ∀ x y, G x y = 0 ↔ ∀ i, x (σ (Sum.inl i)) = x (σ (Sum.inl 0)) := fun x y => by
    rw [funext_iff, E.symm.surjective.forall, Prod.forall]
    simp only [hGe, Pi.zero_apply, sub_eq_zero]
    exact ⟨fun h i => Fin.cases rfl (fun i => hinj _ _ (h i)) i,
      fun h i l => congrArg (e l) (h i.succ)⟩
  refine ⟨Q, hQ, fun x y => by rw [hQe]; exact Finset.sum_nonneg fun i _ => sq_nonneg _,
    fun x y => ?_, fun x₀ y₀ h₀ => ?_⟩
  · rw [hQe, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]
    exact funext_iff.symm.trans (hG x y)
  set X := x₀ (σ (Sum.inl 0))
  obtain ⟨C, hC, U, hU, -, hlip, -⟩ := hloc X
  obtain ⟨δ, hδ, hreg, hpos⟩ := exists_straightBall x₀ y₀
    (fun p => {z | straightCentre P x₀ y₀ p = X → z ∈ U})
    fun p => eventually_imp_distrib_left.2 fun h => h.symm ▸ hU
  have hC1 : 0 < C + 1 := by positivity
  refine ⟨δ, (C + 1)⁻¹, hδ, inv_pos.2 hC1, _,
    fun v => G (straightBulk P x₀ v) (straightBoundary P y₀ v), hreg,
    (contDiffOn_argumentGap (fun _ => he _) fun _ => he _).mono hreg, fun v hv => ?_⟩
  have hpt : ∀ i, straightBulk P x₀ v (σ (Sum.inl i)) =
      (extChartAt (𝓡∂ (n + 1)) X).symm (v.1 (σ (Sum.inl i))) := fun i => by
    refine (straightPoint_eq (hreg hv) (Sum.inl (σ (Sum.inl i)))).trans ?_
    rw [show straightCentre P x₀ y₀ (Sum.inl (σ (Sum.inl i))) = X from h₀ i]
    rfl
  refine ⟨hQe _ _, fun hz => (hG _ _).2 fun i => ?_, ?_⟩
  · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · rfl
    · rw [hpt, hpt, sub_eq_zero.1 (show v.1 (σ (Sum.inl i.succ)) - v.1 (σ (Sum.inl 0)) = 0 by
        simpa [interiorModelCoordinates, configurationPosition_inl] using congrFun hz i)]
  · set g := G (straightBulk P x₀ v) (straightBoundary P y₀ v) with hg
    refine (inv_mul_le_iff₀ hC1).2 ((le_trans ?_
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (norm_nonneg g))))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg g))).2 fun i => ?_
    simp only [interiorModelCoordinates, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, sub_apply, configurationPosition_inl]
    refine (hlip _ (hpos v hv (q i.succ) (h₀ i.succ)) _ (hpos v hv (q 0) rfl)).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_) hC)
    simp only [q, configurationPosition_inl]
    rw [← hpt, ← hpt, ← hGe _ (straightBoundary P y₀ v), ← hg]
    exact norm_le_pi_norm g _

end Interior

end BVBFV
