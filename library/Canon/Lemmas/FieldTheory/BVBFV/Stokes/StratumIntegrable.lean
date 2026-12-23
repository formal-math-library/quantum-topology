/-
The faces of all strata are integrable.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceChart
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaceChart
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightLocal

/-!
# The faces of strata are integrable

Near every outer configuration, distinct points or not, the configuration collapsed to it is a
base of straight coordinates at which the face of the cluster is a multiple of the determinant by
the integral of its density over the relative positions.  The densities are integrable, so the
faces are absolutely integrable.

* `BVBFV.isConfigurationIntegrable_boundaryClusterFace`,
  `BVBFV.isConfigurationIntegrable_interiorClusterFace`: the faces of one cluster.
* `BVBFV.isStratumFaceIntegrable`: the faces of all strata.
-/

open Function MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)}

/-- The points at the base of straight coordinates are apart as their centres are. -/
private theorem isApart_straightBase (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) :
    IsApart P x₀ y₀ (straightBase P x₀ y₀) := fun p q h => by
  rwa [straightBulk_straightBase, straightBoundary_straightBase]

/-- A linear map of the coordinates keeps compact neighbourhoods in the half spaces. -/
private theorem exists_collapseNeighbourhood {k₁ m₁ : ℕ} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
    {x' : Fin k₁ → P.M} {y' : Fin m₁ → P.N}
    (L : ConfigurationVector n k₁ m₁ →L[ℝ] ConfigurationVector n k m)
    (hL : MapsTo L (configurationHalfSpace n k₁ m₁) (configurationHalfSpace n k m))
    (hbase : L (straightBase P x' y') = straightBase P x₀ y₀) :
    ∃ B, IsCompact B ∧ B ∈ 𝓝[configurationHalfSpace n k₁ m₁] straightBase P x' y' ∧
      ∀ b ∈ B, L b ∈ straightRegion P x₀ y₀ ∧ IsApart P x₀ y₀ (L b) := by
  obtain ⟨K, hK, hreg, hap, hnhds⟩ := exists_compact_straightRegion (P := P)
    (x₀ := x₀) (y₀ := y₀) isCompact_singleton
    (singleton_subset_iff.2 (straightBase_mem_region P x₀ y₀))
    fun v hv => hv ▸ isApart_straightBase x₀ y₀
  refine ⟨Metric.closedBall (straightBase P x' y') 1 ∩ L ⁻¹' K,
    (isCompact_closedBall _ _).inter_right (hK.isClosed.preimage L.continuous),
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ one_pos)) ?_,
    fun b hb => ⟨hreg hb.2, hap _ hb.2⟩⟩
  refine (tendsto_nhdsWithin_iff.2 ⟨(L.continuous.tendsto' _ _ hbase).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hL⟩).eventually (hnhds _ rfl)

/-- A continuous sign in front of the integrals over the fibres of an integrable density. -/
private theorem integrableOn_fibreIntegral {k₁ m₁ : ℕ} {U : Type*} [MeasureSpace U]
    [SFinite (volume : Measure U)] {A : Set (ConfigurationVector n k₁ m₁)} {Z : Set U}
    {ρ : ConfigurationVector n k₁ m₁ × U → ℝ} (hA : MeasurableSet A)
    (hρ : IntegrableOn ρ (A ×ˢ Z) (volume.prod volume)) {s : ConfigurationVector n k₁ m₁ → ℝ}
    (hs : ContinuousOn s A) (hs1 : ∀ v, |s v| ≤ 1) :
    IntegrableOn (fun v => s v * ∫ u in Z, ρ (v, u)) A := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k₁) (m := m₁)
  rw [IntegrableOn, ← Measure.prod_restrict] at hρ
  exact hρ.integral_prod_left.bdd_mul (c := 1) (hs.aestronglyMeasurable hA)
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hs1 v)

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- **The face of a cluster at the boundary is absolutely integrable.** -/
theorem isConfigurationIntegrable_boundaryClusterFace (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x' y' w =>
      (boundaryClusterFace G σ π P.boundaryOrientation (valueList G S) x' y' w : ℂ) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m')
  refine isConfigurationIntegrable_of_straight fun x' y' => ?_
  set z := boundaryCollapse P σ π x' y' with hz
  have hx : outerBulk P z.1 σ = x' := funext fun i => by simp [hz, boundaryCollapse]
  have hy : outerBoundary π P z.2 (y' 0) = y' := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [hz, boundaryCollapse, Fin.tail]
  have hp₀ : P.incl (y' 0) = z.1 (σ (Sum.inl 0)) := by simp [hz, boundaryCollapse]
  have hlocus : z ∈ boundaryLocus P σ π :=
    ⟨hp₀ ▸ isBoundaryPoint_incl P _, fun i => by simp [hz, boundaryCollapse],
      fun b => by simp [hz, boundaryCollapse]⟩
  let M₀ : ConfigurationVector n kOut (mOut + 1) →L[ℝ] ConfigurationVector n k m :=
    (boundaryModelMap σ π 0).comp (ContinuousLinearMap.inl ℝ _ _)
  have hM₀ : ∀ b, M₀ b = boundaryModelMap σ π 0 (b, 0) := fun b => rfl
  have hbase : M₀ (straightBase P x' y') = straightBase P z.1 z.2 := by
    rw [hM₀]
    refine Prod.ext (funext fun v => ?_) (funext fun c => ?_)
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · simpa [boundaryModelMap_fst_inl, straightBase, hz, boundaryCollapse] using
          (extChartAt_incl (P := P) (y₀ := y' 0) (mem_extChartAt_source _)).symm
      · simp [boundaryModelMap_fst_inr, straightBase, hz, boundaryCollapse]
    · obtain ⟨i | i, rfl⟩ := π.surjective c
      · simp [boundaryModelMap_snd_inl, straightBase, hz, boundaryCollapse]
      · simp [boundaryModelMap_snd_inr, straightBase, hz, boundaryCollapse, Fin.tail]
  obtain ⟨B, hB, hBnhds, hcol⟩ := exists_collapseNeighbourhood (P := P)
    (x₀ := z.1) (y₀ := z.2) M₀ (fun b hb v => by
      rw [hM₀]
      obtain ⟨i | i, rfl⟩ := σ.surjective v
      · simp [boundaryModelMap_fst_inl, horizontalLift_apply_zero]
      · simpa [boundaryModelMap_fst_inr] using hb i) hbase
  have hint := integrableOn_boundaryDensity (x₀ := z.1) (y₀ := z.2) (σ := σ) (π := π) (G := G)
    (S := S) heta hlocus hp₀ hS hB hcol
  rw [hx, hy] at hint
  have hden : IntegrableOn (fun b => -straightSign P z.1 z.2 (M₀ b) *
      (((sortingSign (boundaryClusterOrder (n := n) σ π) : ℤˣ) : ℤ) : ℝ) *
        ∫ u in relativeDomain m', boundaryDensity σ π P z.1 z.2 G S (b, u))
      (B ∩ straightInterior P x' y') :=
    ((integrableOn_fibreIntegral
      (hB.isClosed.measurableSet.inter isOpen_straightInterior.measurableSet) hint
      (s := fun b => straightSign P z.1 z.2 (M₀ b))
      (continuousOn_straightSign.comp M₀.continuous.continuousOn fun b hb => (hcol b hb.1).1)
      fun b => (abs_straightSign _).le).const_mul
        (-(((sortingSign (boundaryClusterOrder (n := n) σ π) : ℤˣ) : ℤ) : ℝ))).congr
          (Eventually.of_forall fun b => by ring)
  refine ⟨B, _, hBnhds, hden.ofReal (𝕜 := ℂ), fun b hb w => ?_⟩
  have h := fun hb => boundaryClusterFace_straight (x₀ := z.1) (y₀ := z.2) (σ := σ) (π := π)
    hincl hlocus hp₀ (G := G) (b := b) heta hS hb w
  rw [hx, hy, boundaryBlowup, boundaryModelMap_eq_add, zero_smul, add_zero] at h
  rw [← Complex.ofReal_mul]
  erw [h hb.2]
  rw [hM₀, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
  exact congrArg _ (by ring)

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- **The face of a cluster in the interior is absolutely integrable.** -/
theorem isConfigurationIntegrable_interiorClusterFace (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ f ∈ S, f.IsRegular) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x' y w =>
      (interiorClusterFace σ P.orientation (valueList G S) x' y w : ℂ) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  refine isConfigurationIntegrable_of_straight fun x' y => ?_
  set z := interiorCollapse P σ x' y with hz
  have hx : (Fin.cons (x' 0) (outerBulk P z.1 σ) : Fin (kOut + 1) → P.M) = x' := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [hz, interiorCollapse, Fin.tail]
  have hz₀ : x' 0 = z.1 (σ (Sum.inl 0)) := by simp [hz, interiorCollapse]
  have hy : z.2 = y := rfl
  have hlocus : z ∈ interiorLocus P σ := fun i => by simp [hz, interiorCollapse]
  let M₀ : ConfigurationVector n (kOut + 1) m →L[ℝ] ConfigurationVector n k m :=
    (interiorModelMap σ 0).comp (ContinuousLinearMap.inl ℝ _ _)
  have hM₀ : ∀ b, M₀ b = interiorModelMap σ 0 (b, 0) := fun b => rfl
  have hbase : M₀ (straightBase P x' y) = straightBase P z.1 z.2 := by
    rw [hM₀]
    refine Prod.ext (funext fun v => ?_) rfl
    obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp [interiorModelMap_fst_inl, straightBase, hz, interiorCollapse]
    · simp [interiorModelMap_fst_inr, straightBase, hz, interiorCollapse, Fin.tail]
  obtain ⟨B, hB, hBnhds, hcol⟩ := exists_collapseNeighbourhood (P := P)
    (x₀ := z.1) (y₀ := z.2) M₀ (fun b hb v => by
      rw [hM₀]
      obtain ⟨i | i, rfl⟩ := σ.surjective v
      · simpa [interiorModelMap_fst_inl] using hb 0
      · simpa [interiorModelMap_fst_inr] using hb i.succ) hbase
  have hint : ∀ ε : ℝ, IntegrableOn (interiorDensity σ P z.1 z.2 G S ε)
      ((B ∩ straightInterior P x' y) ×ˢ interiorDomain ε) (volume.prod volume) := fun ε => by
    have h := integrableOn_interiorDensity (x₀ := z.1) (y₀ := z.2) (σ := σ) (G := G) (S := S)
      heta hlocus hz₀ hS hB hcol ε
    rw [hx, hy] at h
    exact h
  have hpart := fun ε => integrableOn_fibreIntegral
    (hB.isClosed.measurableSet.inter isOpen_straightInterior.measurableSet) (hint ε)
    (s := fun b => straightSign P z.1 z.2 (M₀ b))
    (continuousOn_straightSign.comp M₀.continuous.continuousOn fun b hb => (hcol b hb.1).1)
    fun b => (abs_straightSign _).le
  have hden : IntegrableOn (fun b => -straightSign P z.1 z.2 (M₀ b) *
      ((-1) ^ (n * m) *
        (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ)) *
        ((∫ u in interiorDomain 1, interiorDensity σ P z.1 z.2 G S 1 (b, u)) -
          ∫ u in interiorDomain (-1), interiorDensity σ P z.1 z.2 G S (-1) (b, u)))
      (B ∩ straightInterior P x' y) :=
    (((hpart 1).sub (hpart (-1))).const_mul
      (-((-1) ^ (n * m) *
        (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ)))).congr
          (Eventually.of_forall fun b => by simp only [Pi.sub_apply]; ring)
  refine ⟨B, _, hBnhds, hden.ofReal (𝕜 := ℂ), fun b hb' w => ?_⟩
  have h := fun hb => interiorClusterFace_straight (x₀ := z.1) (y₀ := z.2) (σ := σ) (G := G)
    (S := S) hincl heta hlocus hz₀ hS (b := b) hb (hcol b hb'.1).1 w
  rw [hx, hy] at h
  rw [← Complex.ofReal_mul]
  erw [h hb'.2]
  rw [hM₀, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, hy]
  exact congrArg _ (by ring)

end Interior

/-- **The faces of all strata are absolutely integrable.** -/
theorem isStratumFaceIntegrable (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ f ∈ S, f.IsRegular) :
    ∀ T : Stratum k m, IsStratumFaceIntegrable G S T
  | Sum.inl T => isConfigurationIntegrable_boundaryClusterFace T.bulk T.side hincl heta hS
  | Sum.inr T => isConfigurationIntegrable_interiorClusterFace T.points hincl heta hS

end BVBFV
