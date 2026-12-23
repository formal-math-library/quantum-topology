/-
Factors in straight coordinates on velocities respecting the scales.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightBound
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Factors on tame velocities in straight coordinates

In straight coordinates the configurations of distinct points off the boundary form an open set,
and on a compact set of coordinates, on which points of different centres differ, products of
regular factors are bounded at such configurations on the velocities which respect the scales of
the clustering by centres.

* `BVBFV.isOpen_straightInterior`: these configurations form an open set.
* `BVBFV.exists_compact_straightRegion`: a compact neighbourhood in the half spaces.
* `BVBFV.exists_straightWedge_bound`: the bound.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

variable (P x₀ y₀) in
/-- The coordinates in the charts are the trace of an open set on the half spaces. -/
theorem exists_isOpen_straightRegion :
    ∃ U : Set (ConfigurationVector n k m), IsOpen U ∧
      straightRegion P x₀ y₀ = U ∩ configurationHalfSpace n k m := by
  refine ⟨(⋂ i : Fin k, (fun v : ConfigurationVector n k m => v.1 i) ⁻¹'
      ((𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) (x₀ i)).target)) ∩
    ⋂ b : Fin m, (fun v : ConfigurationVector n k m => v.2 b) ⁻¹' boundaryCoordRange P (y₀ b),
    (isOpen_iInter_of_finite fun i => (((chartAt (EuclideanHalfSpace (n + 1)) (x₀ i)).open_target
      ).preimage (𝓡∂ (n + 1)).continuous_symm).preimage
        ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_iInter_of_finite fun b => (isOpen_boundaryCoordRange P (y₀ b)).preimage
        ((continuous_apply b).comp continuous_snd)), ?_⟩
  ext v
  simp only [straightRegion, configurationHalfSpace, extChartAt_target,
    range_modelWithCornersEuclideanHalfSpace, mem_inter_iff, mem_iInter, mem_preimage,
    mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨fun i => (h.1 i).1, h.2⟩, fun i => (h.1 i).2⟩,
    fun h => ⟨fun i => ⟨h.1.1 i, h.2 i⟩, h.1.2⟩⟩

/-- A point depends continuously on the straight coordinates. -/
theorem continuousOn_straightPoint (p : Fin k ⊕ Fin m) :
    ContinuousOn (fun v => configurationPoint P.incl (straightBulk P x₀ v)
      (straightBoundary P y₀ v) p) (straightRegion P x₀ y₀) :=
  ((continuousOn_extChartAt_symm (straightCentre P x₀ y₀ p)).comp
    (configurationPosition p).continuous.continuousOn
      fun _ hv => configurationPosition_mem_target hv p).congr fun _ hv => straightPoint_eq hv p

/-- The configurations of distinct points off the boundary form an open set. -/
theorem isOpen_straightInterior : IsOpen (straightInterior P x₀ y₀) := by
  obtain ⟨U, hU, heq⟩ := exists_isOpen_straightRegion P x₀ y₀
  set A := U ∩ {v : ConfigurationVector n k m | ∀ i, 0 < v.1 i 0}
  have hA : IsOpen A := by
    refine hU.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
        ((continuous_apply i).comp continuous_fst))
  have hAR : A ⊆ straightRegion P x₀ y₀ := fun v hv => by
    rw [heq]
    exact ⟨hv.1, fun i => (hv.2 i).le⟩
  have hbulk : ∀ i, ContinuousOn (fun v => straightBulk P x₀ v i) A := fun i =>
    (continuousOn_straightPoint (x₀ := x₀) (y₀ := y₀) (Sum.inl i)).mono hAR
  have hbdry : ∀ b, ContinuousOn (fun v => straightBoundary P y₀ v b) A := fun b v hv =>
    (ContinuousAt.comp (f := fun v : ConfigurationVector n k m => v.2 b)
      (contMDiffAt_boundaryParam ((hAR hv).2 b)).continuousAt
      ((continuous_apply b).comp continuous_snd).continuousAt).continuousWithinAt
  have h : straightInterior P x₀ y₀ =
      (⋂ b, A ∩ (fun v => straightBoundary P y₀ v b) ⁻¹' (extChartAt (𝓡 n) (y₀ b)).source) ∩
      (⋂ (p : Fin k × Fin k), A ∩ {v | p.1 ≠ p.2 → straightBulk P x₀ v p.1 ≠
        straightBulk P x₀ v p.2}) ∩
      (⋂ (p : Fin m × Fin m), A ∩ {v | p.1 ≠ p.2 → straightBoundary P y₀ v p.1 ≠
        straightBoundary P y₀ v p.2}) ∩ A := by
    ext v
    constructor
    · intro hv
      have hvA : v ∈ A := ⟨(heq ▸ hv.1.1).1, hv.2⟩
      exact ⟨⟨⟨mem_iInter.2 fun b => ⟨hvA, hv.1.2.1 b⟩,
        mem_iInter.2 fun p => ⟨hvA, fun hne => hv.1.2.2.1.ne hne⟩⟩,
        mem_iInter.2 fun p => ⟨hvA, fun hne => hv.1.2.2.2.ne hne⟩⟩, hvA⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨hAR h4, fun b => (mem_iInter.1 h1 b).2,
        fun i i' e => by_contra fun hne => (mem_iInter.1 h2 (i, i')).2 hne e,
        fun b b' e => by_contra fun hne => (mem_iInter.1 h3 (b, b')).2 hne e⟩, h4.2⟩
  rw [h]
  refine (((isOpen_iInter_of_finite fun b => (hbdry b).isOpen_inter_preimage hA
    (isOpen_extChartAt_source (y₀ b))).inter (isOpen_iInter_of_finite fun p => ?_)).inter
      (isOpen_iInter_of_finite fun p => ?_)).inter hA
  · by_cases hp : p.1 = p.2
    · simpa [hp] using hA
    · convert ((hbulk p.1).prodMk (hbulk p.2)).isOpen_inter_preimage hA
        isClosed_diagonal.isOpen_compl using 2
      ext v
      simp [hp]
  · by_cases hp : p.1 = p.2
    · simpa [hp] using hA
    · convert ((hbdry p.1).prodMk (hbdry p.2)).isOpen_inter_preimage hA
        isClosed_diagonal.isOpen_compl using 2
      ext v
      simp [hp]

/-- Configurations of distinct points off the boundary are separated for the clustering by
centres. -/
theorem isSeparated_of_mem_straightInterior {v : ConfigurationVector n k m}
    (hv : v ∈ straightInterior P x₀ y₀) : IsSeparated (straightCentre P x₀ y₀) v := by
  refine ⟨hv.2, fun p q hpq hne he => (injective_configurationPoint hv).ne hne ?_⟩
  rw [straightPoint_eq hv.1.1, straightPoint_eq hv.1.1, hpq, he]

variable (P x₀ y₀) in
/-- The points of different centres differ. -/
def IsApart (v : ConfigurationVector n k m) : Prop :=
  ∀ p q, straightCentre P x₀ y₀ p ≠ straightCentre P x₀ y₀ q →
    configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p ≠
      configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) q

/-- A compact set of coordinates with points of different centres apart has a compact neighbourhood
in the half spaces with this property. -/
theorem exists_compact_straightRegion {K₀ : Set (ConfigurationVector n k m)} (hK₀ : IsCompact K₀)
    (hreg : K₀ ⊆ straightRegion P x₀ y₀) (hap : ∀ v ∈ K₀, IsApart P x₀ y₀ v) :
    ∃ K, IsCompact K ∧ K ⊆ straightRegion P x₀ y₀ ∧ (∀ v ∈ K, IsApart P x₀ y₀ v) ∧
      ∀ v ∈ K₀, ∀ᶠ w in 𝓝[configurationHalfSpace n k m] v, w ∈ K := by
  classical
  obtain ⟨U, hU, heq⟩ := exists_isOpen_straightRegion P x₀ y₀
  have hV : ∀ p q : Fin k ⊕ Fin m, ∃ V : Set (ConfigurationVector n k m), IsOpen V ∧
      ∀ v ∈ straightRegion P x₀ y₀, v ∈ V ↔ (straightCentre P x₀ y₀ p ≠ straightCentre P x₀ y₀ q →
        configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p ≠
          configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) q) := by
    intro p q
    by_cases hc : straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q
    · exact ⟨univ, isOpen_univ, fun v _ => by simp [hc]⟩
    · obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1
        ((continuousOn_straightPoint (x₀ := x₀) (y₀ := y₀) p).prodMk
          (continuousOn_straightPoint (x₀ := x₀) (y₀ := y₀) q)) _
          isClosed_diagonal.isOpen_compl
      refine ⟨V, hV, fun v hv => ?_⟩
      have h := Set.ext_iff.1 hVeq v
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_diagonal_iff, hv, and_true] at h
      rw [← h]
      exact ⟨fun h' _ => h', fun h' => h' hc⟩
  choose V hVopen hVmem using hV
  set W := U ∩ ⋂ p, ⋂ q, V p q
  have hW : IsOpen W :=
    hU.inter (isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => hVopen p q)
  have hK₀W : K₀ ⊆ W := fun v hv => ⟨(heq ▸ hreg hv : v ∈ U ∩ _).1,
    mem_iInter₂.2 fun p q => (hVmem p q v (hreg hv)).2 (hap v hv p q)⟩
  obtain ⟨δ, hδ, hsub⟩ := hK₀.exists_cthickening_subset_open hW hK₀W
  have hH : IsClosed (configurationHalfSpace n k m) := by
    simp only [configurationHalfSpace, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
        ((continuous_apply i).comp continuous_fst))
  refine ⟨Metric.cthickening δ K₀ ∩ configurationHalfSpace n k m,
    hK₀.cthickening.inter_right hH, fun v hv => heq ▸ ⟨(hsub hv.1).1, hv.2⟩,
    fun v hv p q => ?_, fun v hv => ?_⟩
  · exact (hVmem p q v (heq ▸ ⟨(hsub hv.1).1, hv.2⟩)).1 (mem_iInter₂.1 (hsub hv.1).2 p q)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ K₀ hv))] with w h1 h2
    exact ⟨Metric.thickening_subset_cthickening δ K₀ h2, h1⟩

/-- **Products of regular factors are bounded on tame velocities.** -/
theorem exists_straightWedge_bound {G : GaugeData n P.M P.N}
    (heta : IsSmoothOnTwoPoints P G.eta) {K : Set (ConfigurationVector n k m)} (hK : IsCompact K)
    (hreg : K ⊆ straightRegion P x₀ y₀) (hap : ∀ v ∈ K, IsApart P x₀ y₀ v)
    {S : List (PointFactor n k m P.M P.N)} (hS : ∀ j ∈ S, j.IsRegular) (C : ℝ) (N : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K, v ∈ straightInterior P x₀ y₀ →
      ∀ x : Fin N → ConfigurationVector n k m,
        (∀ i, IsClusterTame (straightCentre P x₀ y₀) C v (x i)) →
          |wedgeValue (S.map fun j => (⟨j.degree, straightValue P x₀ y₀ G v j⟩ :
            HomForm (ConfigurationVector n k m))) x| ≤ R := by
  obtain ⟨R, hR0, hR⟩ := exists_straightValue_uniform_bound (G := G) hK hreg hap heta C S hS
  obtain ⟨R', hR'0, hR'⟩ := exists_wedgeValue_bound (V := ConfigurationVector n k m) S
    (fun j => j.degree) R hR0 N
  exact ⟨R', hR'0, fun v hv hint x hx => hR' {y | IsClusterTame (straightCentre P x₀ y₀) C v y}
    (fun j => straightValue P x₀ y₀ G v j) (fun j hj u hu => hR j hj v ⟨hv, hint⟩ u hu) x hx⟩

end BVBFV
