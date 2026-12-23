/-
Integrability of the densities of the faces of clusters.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.RelativeDomain
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceBound
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.TameFactors

/-!
# Integrability on the faces of clusters

The density of a face is integrable over all relative positions and over every compact set of
outer configurations, off their singular configurations, whose collapsed configurations lie in
the charts with points of different centres apart.  The outer configurations may approach the
boundary, each other and the point of collapse.

* `BVBFV.integrableOn_boundaryDensity`, `BVBFV.integrableOn_interiorDensity`: the integrability.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
  {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}

/-- A family of configurations is eventually in a neighbourhood in the half spaces of its limit
once it is eventually in them. -/
theorem eventually_mem_of_compact {K : Set (ConfigurationVector n k m)}
    {γ : ℝ → ConfigurationVector n k m} (hγ : Continuous γ)
    (h : ∀ᶠ w in 𝓝[configurationHalfSpace n k m] γ 0, w ∈ K)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ straightInterior P x₀ y₀) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ K :=
  (tendsto_nhdsWithin_iff.2 ⟨(hγ.tendsto 0).mono_left nhdsWithin_le_nhds,
    hmem.mono fun t ht =>
      (show γ t ∈ configurationHalfSpace n k m from fun i => (ht.2 i).le)⟩).eventually h

section Boundary

variable {k' kOut m' mOut : ℕ} {σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k}
  {π : Fin m' ⊕ Fin mOut ≃ Fin m} {p₀ : P.N}

/-- The derivative of the blown-up coordinates along outer configuration and relative
positions. -/
theorem fderiv_boundaryBlowup_zero (t : ℝ)
    (z v : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') :
    fderiv ℝ (boundaryBlowup σ π) (t, z) (0, v) = boundaryModelMap σ π t (v.1, (0, v.2)) := by
  have h1 := ((contDiff_boundaryBlowup (r := 1) σ π).differentiable one_ne_zero
    (t, z)).hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have h2 : HasFDerivAt (fun w => boundaryBlowup σ π (t, w))
      ((boundaryModelMap σ π t).comp ((ContinuousLinearMap.fst ℝ _ _).prod
        ((0 : _ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ _ _)))) z :=
    (boundaryModelMap σ π t).hasFDerivAt.comp z
      (hasFDerivAt_fst.prodMk ((hasFDerivAt_const (1 : ℝ) z).prodMk hasFDerivAt_snd))
  exact DFunLike.congr_fun (h1.unique h2) v

/-- **The density of a face at the boundary is integrable.** -/
theorem integrableOn_boundaryDensity (heta : IsSmoothOnTwoPoints P G.eta)
    (hbase : (x₀, y₀) ∈ boundaryLocus P σ π) (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))
    (hS : ∀ j ∈ S, j.IsRegular) {B : Set (ConfigurationVector n kOut (mOut + 1))}
    (hB : IsCompact B)
    (hcol : ∀ b ∈ B, boundaryModelMap σ π 0 (b, 0) ∈ straightRegion P x₀ y₀ ∧
      IsApart P x₀ y₀ (boundaryModelMap σ π 0 (b, 0))) :
    IntegrableOn (boundaryDensity σ π P x₀ y₀ G S)
      ((B ∩ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀)) ×ˢ
        relativeDomain m') (volume.prod volume) := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := kOut) (m := mOut + 1)
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m')
  set cl := straightCentre P x₀ y₀
  let e := ((configurationBasis n kOut (mOut + 1)).prod
    (configurationBasis n k' m')).reindex finSumFinEquiv
  obtain ⟨C, g, hg, hbound⟩ := exists_boundaryFace_bound cl σ π e
  have hK₀ : IsCompact ((fun b => boundaryModelMap σ π 0 (b, 0)) '' B) :=
    hB.image ((boundaryModelMap σ π 0).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨K, hK, hKreg, hKap, hKnhds⟩ := exists_compact_straightRegion hK₀
    (by rintro _ ⟨b, hb, rfl⟩; exact (hcol b hb).1) (by rintro _ ⟨b, hb, rfl⟩; exact (hcol b hb).2)
  obtain ⟨R, hR0, hR⟩ := exists_straightWedge_bound (G := G) heta hK hKreg hKap hS C
    ((kOut * (n + 1) + (mOut + 1) * n) + (k' * (n + 1) + m' * n))
  obtain ⟨hcont, hlim⟩ := exists_boundaryDensity_limit (G := G) heta hbase hp₀ hS
  set Z := (B ∩ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀)) ×ˢ
    relativeDomain (n := n) (k' := k') m'
  have hzero : ∀ z : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m',
      boundaryBlowup σ π (0, z) = boundaryModelMap σ π 0 (z.1, 0) := fun z => by
    rw [boundaryBlowup, boundaryModelMap_eq_add, zero_smul, add_zero]
  have hZ : ∀ z ∈ Z, ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ := fun z hz =>
    ⟨le_rfl, hz.2, hz.1.2, (hzero z).symm ▸ (hcol _ hz.1.1).1, fun h => absurd h (lt_irrefl _)⟩
  have hmeas : MeasurableSet Z :=
    (hB.isClosed.measurableSet.inter isOpen_straightInterior.measurableSet).prod
      isOpen_relativeDomain.measurableSet
  refine Integrable.mono' (((hg B hB.isBounded).mono_set
    (prod_mono inter_subset_left (subset_univ _))).const_mul R)
    ((hcont.mono hZ).aestronglyMeasurable hmeas) ?_
  filter_upwards [ae_restrict_mem hmeas] with z hz
  rw [Real.norm_eq_abs]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryBlowup σ π (t, z) ∈ straightInterior P x₀ y₀ := by
    filter_upwards [eventually_mem_boundaryBlowupRegion hbase hp₀ (hZ z hz),
      self_mem_nhdsWithin] with t h1 h2 using h1.2.2.2.2 h2
  have hevK := eventually_mem_of_compact
    (γ := fun t => boundaryBlowup σ π (t, z))
    ((contDiff_boundaryBlowup (r := 1) σ π).continuous.comp
      (continuous_id.prodMk continuous_const))
    (by rw [hzero]; exact hKnhds _ ⟨_, hz.1.1, rfl⟩) hev
  choose Ω hΩ using fun t => exists_alternatingMap_eq_wedgeValue (S.map fun j =>
    (⟨j.degree, straightValue P x₀ y₀ G (boundaryBlowup σ π (t, z)) j⟩ :
      HomForm (ConfigurationVector n k m)))
    ((kOut * (n + 1) + (mOut + 1) * n) + (k' * (n + 1) + m' * n))
  refine hbound z.1 z.2 ?_ (fun p hp q hq hpq h => ?_) Ω R _ ?_ ?_
  · obtain ⟨t, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, h2, isSeparated_of_mem_straightInterior h1⟩
  · refine configurationPoint_boundaryBlowup_ne hbase hp₀ (hZ z hz)
      (p := q) (p' := p) (fun h' => hq (h' ▸ hp)) (fun a b hab => hq ⟨a, hab.1⟩) ?_
    rw [straightPoint_eq (hZ z hz).2.2.2.1, straightPoint_eq (hZ z hz).2.2.2.1,
      show straightCentre P x₀ y₀ q = straightCentre P x₀ y₀ p from hpq.symm]
    exact congrArg _ h
  · filter_upwards [hev, hevK] with t h1 h2 x hx
    rw [hΩ]
    exact hR _ h2 h1 x hx
  · refine (hlim z (hZ z hz)).congr fun t => ?_
    rw [hΩ]
    refine congrArg _ (funext fun i => ?_)
    rw [← fderiv_boundaryBlowup_zero t z]
    refine congrArg (fderiv ℝ (boundaryBlowup σ π) (t, z)) ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
      simp [boundaryDensityFrame, e, Basis.prod_apply]

end Boundary

section Interior

variable {j kOut : ℕ} {σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k} {z₀ : P.M}

/-- The derivative of the blown-up coordinates at fixed scale. -/
theorem fderiv_interiorBlowup_zero (t : ℝ) (z v : InteriorModel n j kOut m) :
    fderiv ℝ (interiorBlowup σ) (t, z) (0, v) = interiorModelMap σ t v := by
  have h1 := ((contDiff_interiorBlowup (r := 1) σ).differentiable one_ne_zero
    (t, z)).hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have h2 : HasFDerivAt (fun w => interiorBlowup σ (t, w)) (interiorModelMap σ t) z :=
    (interiorModelMap σ t).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique h2) v

/-- The relative positions of distinct points on a slice form an open set. -/
theorem isOpen_interiorSliceDomain (ε : ℝ) :
    IsOpen {u : ConfigurationVector n j 1 | Function.Injective (interiorRelative ε u)} := by
  have hc : Continuous fun u : ConfigurationVector n j 1 => interiorRelative ε u := by
    have h : Continuous fun u : ConfigurationVector n j 1 => interiorSliceCone ε ((1 : ℝ), u) :=
      (interiorSliceCone ε).continuous.comp (continuous_const.prodMk continuous_id)
    refine continuous_pi fun i => ?_
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · simp only [interiorRelative, Fin.cons_zero]
      exact continuous_const
    · refine ((continuous_apply i).comp h).congr fun u => ?_
      simp [interiorSliceCone_apply, interiorSlice, Fin.tail]
  have h : {u : ConfigurationVector n j 1 | Function.Injective (interiorRelative ε u)} =
      ⋂ p : Fin (j + 2) × Fin (j + 2),
        {u | p.1 ≠ p.2 → interiorRelative ε u p.1 ≠ interiorRelative ε u p.2} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h p hp => h.ne hp, fun h a b e => by_contra fun hne => h (a, b) hne e⟩
  rw [h]
  refine isOpen_iInter_of_finite fun p => ?_
  by_cases hp : p.1 = p.2
  · simp [hp]
  · simpa [hp] using isOpen_ne_fun ((continuous_apply p.1).comp hc)
      ((continuous_apply p.2).comp hc)

/-- **The density of a face in the interior is integrable.** -/
theorem integrableOn_interiorDensity (heta : IsSmoothOnTwoPoints P G.eta)
    (hbase : (x₀, y₀) ∈ interiorLocus P σ) (hz₀ : z₀ = x₀ (σ (Sum.inl 0)))
    (hS : ∀ i ∈ S, i.IsRegular) {B : Set (ConfigurationVector n (kOut + 1) m)}
    (hB : IsCompact B)
    (hcol : ∀ b ∈ B, interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y₀ ∧
      IsApart P x₀ y₀ (interiorModelMap σ 0 (b, 0))) (ε : ℝ) :
    IntegrableOn (interiorDensity σ P x₀ y₀ G S ε)
      ((B ∩ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀) ×ˢ
        {u | Function.Injective (interiorRelative ε u)}) (volume.prod volume) := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := kOut + 1) (m := m)
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  set cl := straightCentre P x₀ y₀
  let e := ((configurationBasis n (kOut + 1) m).prod
    (configurationBasis n j 1)).reindex finSumFinEquiv
  obtain ⟨C, g, hg, hbound⟩ := exists_interiorFace_bound cl σ ε e
  have hK₀ : IsCompact ((fun b => interiorModelMap σ 0 (b, 0)) '' B) :=
    hB.image ((interiorModelMap σ 0).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨K, hK, hKreg, hKap, hKnhds⟩ := exists_compact_straightRegion hK₀
    (by rintro _ ⟨b, hb, rfl⟩; exact (hcol b hb).1) (by rintro _ ⟨b, hb, rfl⟩; exact (hcol b hb).2)
  obtain ⟨R, hR0, hR⟩ := exists_straightWedge_bound (G := G) heta hK hKreg hKap hS C
    (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))
  obtain ⟨hcont, hlim⟩ := exists_interiorDensity_limit (G := G) heta hbase hz₀ hS ε
  set Z := (B ∩ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀) ×ˢ
    {u : ConfigurationVector n j 1 | Function.Injective (interiorRelative ε u)}
  have hzero : ∀ z : InteriorModel n j kOut m,
      interiorBlowup σ (0, z) = interiorModelMap σ 0 (z.1, 0) := fun z => by
    rw [interiorBlowup, ← Prod.mk.eta (p := z), interiorModelMap_eq_add, zero_smul, add_zero]
  have hZ : ∀ z ∈ Z, ((0 : ℝ), z.1, interiorSlice ε z.2) ∈
      interiorBlowupRegion σ P x₀ y₀ z₀ := fun z hz => by
    refine ⟨le_rfl, ?_, hz.1.2, (hzero _).symm ▸ (hcol _ hz.1.1).1,
      fun h => absurd h (lt_irrefl _)⟩
    show Function.Injective (Fin.cons 0 (interiorSlice ε z.2) : Fin (j + 2) → _)
    rw [show (Fin.cons 0 (interiorSlice ε z.2) : Fin (j + 2) → _) = interiorRelative ε z.2 from ?_]
    · exact hz.2
    funext i
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]
  have hmeas : MeasurableSet Z :=
    (hB.isClosed.measurableSet.inter isOpen_straightInterior.measurableSet).prod
      (isOpen_interiorSliceDomain ε).measurableSet
  refine Integrable.mono' (((hg B hB.isBounded).mono_set
    (prod_mono inter_subset_left (subset_univ _))).const_mul R)
    ((hcont.mono hZ).aestronglyMeasurable hmeas) ?_
  filter_upwards [ae_restrict_mem hmeas] with z hz
  rw [Real.norm_eq_abs]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      interiorBlowup σ (t, z.1, interiorSlice ε z.2) ∈ straightInterior P x₀ y₀ := by
    filter_upwards [eventually_mem_interiorBlowupRegion hbase hz₀ (hZ z hz),
      self_mem_nhdsWithin] with t h1 h2 using h1.2.2.2.2 h2
  have hevK := eventually_mem_of_compact
    (γ := fun t => interiorBlowup σ (t, z.1, interiorSlice ε z.2))
    ((contDiff_interiorBlowup (r := 1) σ).continuous.comp
      (continuous_id.prodMk continuous_const))
    (by rw [hzero]; exact hKnhds _ ⟨_, hz.1.1, rfl⟩) hev
  choose Ω hΩ using fun t => exists_alternatingMap_eq_wedgeValue (S.map fun i =>
    (⟨i.degree, straightValue P x₀ y₀ G (interiorBlowup σ (t, z.1, interiorSlice ε z.2)) i⟩ :
      HomForm (ConfigurationVector n k m)))
    (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))
  refine hbound z.1 z.2 (hz.1.2.2 0) ?_ (fun p hp q hq hpq h => ?_) Ω R _ ?_ ?_
  · obtain ⟨t, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, h2, isSeparated_of_mem_straightInterior h1⟩
  · refine configurationPoint_interiorBlowup_ne hbase hz₀ (hZ z hz)
      (p := q) (p' := p) (fun h' => hq (h' ▸ hp)) (fun a b hab => hq ⟨a, hab.1⟩) ?_
    rw [straightPoint_eq (hZ z hz).2.2.2.1, straightPoint_eq (hZ z hz).2.2.2.1,
      show straightCentre P x₀ y₀ q = straightCentre P x₀ y₀ p from hpq.symm]
    exact congrArg _ h
  · filter_upwards [hev, hevK] with t h1 h2 x hx
    rw [hΩ]
    exact hR _ h2 h1 x hx
  · refine (hlim z (hZ z hz)).congr fun t => ?_
    rw [hΩ]
    refine congrArg _ (funext fun i => ?_)
    rw [← fderiv_interiorBlowup_zero t (z.1, interiorSlice ε z.2)]
    refine congrArg (fderiv ℝ (interiorBlowup σ) (t, z.1, interiorSlice ε z.2)) ?_
    have h0 : interiorSlice (n := n) (j := j) 0 0 = 0 := by
      have h := map_zero (interiorSliceCone (n := n) (j := j) 0)
      rwa [← Prod.mk_zero_zero, interiorSliceCone_apply, zero_mul] at h
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
      simp [interiorDensityFrame, e, Basis.prod_apply, h0]

end Interior

end BVBFV
