/-
The contraction of a cluster at the boundary in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterExtension
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffCollapse
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ModelDeterminant
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ScaledDomination

/-!
# Contracting a cluster at the boundary

Contracting the cluster by `t` is the contraction of a projection.  It sends scale, outer
configuration and slice to the blown-up coordinates with the scale multiplied by `t`, keeps the
coordinates of a configuration of the locus, and, on configurations of distinct points near the
locus, the outer configuration and relative positions are in their domains.

* `BVBFV.boundaryScaling_eq_contraction`: the contraction.
* `BVBFV.mem_straightInterior_of_boundaryBlowup`: outer and relative domains.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The model map is that at scale one on scaled relative positions. -/
theorem boundaryModelMap_eq_one (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) :
    boundaryModelMap σ π t z = boundaryModelMap σ π 1 (z.1, t • z.2) := by
  rw [boundaryModelMap_smul, one_mul]

/-- The coordinates of a contracted configuration. -/
theorem boundaryModelCoordinates_scaling (t : ℝ) (v : ConfigurationVector n k m) :
    boundaryModelCoordinates σ π (boundaryScaling σ π t v) =
      ((boundaryModelCoordinates σ π v).1, t • (boundaryModelCoordinates σ π v).2) := by
  rw [boundaryScaling, ContinuousLinearMap.comp_apply, boundaryModelMap_eq_one,
    boundaryModelCoordinates_modelMap]

theorem boundaryScaling_zero_idem (v : ConfigurationVector n k m) :
    boundaryScaling σ π 0 (boundaryScaling σ π 0 v) = boundaryScaling σ π 0 v := by
  refine (LeftInverse.injective (boundaryModelMap_coordinates σ π)) ?_
  simp only [boundaryModelCoordinates_scaling, zero_smul]

/-- Contracting the cluster is the contraction of a projection. -/
theorem boundaryScaling_eq_contraction (t : ℝ) :
    boundaryScaling (n := n) σ π t = clusterContraction (boundaryScaling σ π 0) t := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_rhs => rw [clusterContraction_apply, ← boundaryModelMap_coordinates σ π v]
  set z := boundaryModelCoordinates σ π v with hz
  simp only [boundaryScaling, ContinuousLinearMap.comp_apply, boundaryModelCoordinates_modelMap,
    ← hz]
  obtain ⟨b, s⟩ := z
  conv_rhs => rw [boundaryModelMap_eq_one σ π 0, zero_smul]
  rw [boundaryModelMap_eq_one, ← map_sub, ← map_smul, ← map_add]
  congr 1
  simp

/-- A configuration with vanishing relative positions is fixed. -/
theorem boundaryScaling_eq_self {v : ConfigurationVector n k m}
    (h : (boundaryModelCoordinates σ π v).2 = 0) (t : ℝ) : boundaryScaling σ π t v = v := by
  rw [boundaryScaling, ContinuousLinearMap.comp_apply, boundaryModelMap_eq_one, h, smul_zero, ← h,
    Prod.mk.eta, boundaryModelMap_coordinates]

/-- Contracting a configuration given by scale, outer configuration and slice. -/
theorem boundaryScaling_polarMap (ε : ℝ) (z : PolarModel n kOut (mOut + 1) k' m') :
    boundaryScaling σ π ε (boundaryPolarMap σ π (polarScale z)) =
      boundaryBlowup σ π (ε * z.1, z.2) := by
  rw [boundaryPolarMap_polarScale, boundaryScaling, ContinuousLinearMap.comp_apply,
    boundaryModelCoordinates_modelMap, boundaryModelMap_smul]
  rfl

/-- The coordinates are reached from those with a positive scale exactly when the first point is
off the boundary. -/
theorem mem_image_boundaryPolarMap {v : ConfigurationVector n k m}
    (h : 0 < v.1 (σ (Sum.inl 0)) 0) :
    v ∈ (fun z => boundaryPolarMap σ π (polarScale z)) '' {z | 0 < z.1} := by
  set z := boundaryModelCoordinates σ π v with hz
  have hz0 : z.2.1 = v.1 (σ (Sum.inl 0)) 0 := by
    simp [z, boundaryModelCoordinates, configurationPosition_inl]
  refine ⟨(z.2.1, (z.1, z.2.1⁻¹ • z.2.2)), hz0.symm ▸ h, ?_⟩
  show boundaryPolarMap σ π (polarScale _) = v
  rw [boundaryPolarMap_apply, polarScale]
  simp only [smul_smul, mul_inv_cancel₀ (hz0.symm ▸ h.ne' : z.2.1 ≠ 0), one_smul]
  rw [hz, boundaryModelMap_coordinates]

variable {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N} {p₀ : P.N}

/-- In the locus the base is fixed by the contractions. -/
theorem boundaryModelCoordinates_straightBase (hbase : (x₀, y₀) ∈ boundaryLocus P σ π) :
    (boundaryModelCoordinates σ π (straightBase P x₀ y₀)).2 = 0 := by
  obtain ⟨hb, hx, hy⟩ := hbase
  dsimp only at hb hx hy
  set X := x₀ (σ (Sum.inl 0))
  have h0 : extChartAt (𝓡∂ (n + 1)) X X 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source _ X)).1 hb
  have hl := horizontalLift_horizontalPart h0
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun b => ?_))
  · simpa [boundaryModelCoordinates, configurationPosition_inl, straightBase] using h0
  · have e : extChartAt (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl i.succ))) (x₀ (σ (Sum.inl i.succ))) -
        horizontalLift n (horizontalPart (extChartAt (𝓡∂ (n + 1)) X X)) = 0 := by
      rw [hx i.succ, hl]
      exact sub_self _
    simpa [boundaryModelCoordinates, straightBase, configurationPosition_inl] using e
  · simp [boundaryModelCoordinates, configurationPosition_inl, straightBase, boundaryCoord,
      hy b, X]

theorem boundaryScaling_straightBase (hbase : (x₀, y₀) ∈ boundaryLocus P σ π) (t : ℝ) :
    boundaryScaling σ π t (straightBase P x₀ y₀) = straightBase P x₀ y₀ :=
  boundaryScaling_eq_self σ π (boundaryModelCoordinates_straightBase σ π hbase) t

/-- Contracting keeps the closed half space. -/
theorem boundaryScaling_mem_halfSpace {v : ConfigurationVector n k m}
    (hv : v ∈ configurationHalfSpace n k m) {t : ℝ} (ht : 0 ≤ t) :
    boundaryScaling σ π t v ∈ configurationHalfSpace n k m := fun i => by
  have e : ∀ p, configurationPosition p (boundaryModelMap σ π 1 (boundaryModelCoordinates σ π v)) =
      configurationPosition p v := fun p => by rw [boundaryModelMap_coordinates]
  show 0 ≤ configurationPosition (Sum.inl i) (boundaryScaling σ π t v) 0
  rw [boundaryScaling, ContinuousLinearMap.comp_apply]
  by_cases hp : Sum.inl i ∈ boundaryClusterSet σ π
  · rw [configurationPosition_boundaryModelMap_of_mem σ π hp, e]
    simpa [configurationPosition_inl] using mul_nonneg ht (hv i)
  · rw [configurationPosition_boundaryModelMap_of_notMem σ π hp, e]
    exact hv i

/-- The outer points of a configuration with the cluster at its point of collapse. -/
theorem straightPoints_boundaryBlowup_zero (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {b : ConfigurationVector n kOut (mOut + 1)}
    (hb : b ∈ straightRegion P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀))
    (u : ConfigurationVector n k' m') :
    boundaryBlowup σ π (0, b, u) ∈ straightRegion P x₀ y₀ ∧
      (straightBulk P x₀ (boundaryBlowup σ π (0, b, u)),
          straightBoundary P y₀ (boundaryBlowup σ π (0, b, u))) =
        boundaryCollapse P σ π (straightBulk P (outerBulk P x₀ σ) b)
          (straightBoundary P (outerBoundary π P y₀ p₀) b) := by
  have h0 : b.2 0 ∈ boundaryCoordRange P p₀ := hb.2 0
  have hy : ∀ i, y₀ (π (Sum.inl i)) = p₀ := fun i =>
    P.isBoundary.2.1.injective ((hbase.2.2 i).trans hp₀.symm)
  have hx : ∀ i, x₀ (σ (Sum.inl i)) = P.incl p₀ := fun i => (hbase.2.1 i).trans hp₀.symm
  have hreg : boundaryBlowup σ π (0, b, u) ∈ straightRegion P x₀ y₀ := by
    refine ⟨fun v => ?_, fun c => ?_⟩
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · simp only [boundaryBlowup, boundaryModelMap_fst_inl, zero_smul, add_zero, hx i]
        exact h0
      · simp only [boundaryBlowup, boundaryModelMap_fst_inr]
        exact hb.1 i
    · obtain ⟨i | i, rfl⟩ := π.surjective c
      · simp only [boundaryBlowup, boundaryModelMap_snd_inl, zero_smul, add_zero, hy i]
        exact h0
      · simp only [boundaryBlowup, boundaryModelMap_snd_inr]
        exact hb.2 i.succ
  refine ⟨hreg, Prod.ext (funext fun v => ?_) (funext fun c => ?_)⟩
  · obtain ⟨i | i, rfl⟩ := σ.surjective v <;>
      simp only [boundaryCollapse, straightBulk, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr, configurationBulkPoint, boundaryBlowup]
    · rw [boundaryModelMap_fst_inl, zero_smul, add_zero, hx i]
      exact (incl_boundaryParam h0).symm
    · rw [boundaryModelMap_fst_inr]
  · obtain ⟨i | i, rfl⟩ := π.surjective c <;>
      simp only [boundaryCollapse, straightBoundary, comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr, boundaryBlowup, Fin.tail, Fin.cons_zero, Fin.cons_succ]
    · rw [boundaryModelMap_snd_inl, zero_smul, add_zero, hy i]
    · rw [boundaryModelMap_snd_inr]

/-- **Near the locus the outer configuration and relative positions of a configuration of distinct
points are in their domains.** -/
theorem mem_straightInterior_of_boundaryBlowup (hgen : (x₀, y₀) ∈ boundaryGenericLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {t : ℝ} (ht : 0 < t)
    {b : ConfigurationVector n kOut (mOut + 1)} {u : ConfigurationVector n k' m'}
    (hv : boundaryBlowup σ π (t, b, u) ∈ straightInterior P x₀ y₀)
    (hv₀ : boundaryBlowup σ π (0, b, u) ∈ straightRegion P x₀ y₀)
    (hsrc : boundaryParam P p₀ (b.2 0) ∈ (extChartAt (𝓡 n) p₀).source)
    (hsep : IsApart P x₀ y₀ (boundaryBlowup σ π (0, b, u))) :
    b ∈ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) ∧
      u ∈ relativeDomain m' := by
  have hx0 : x₀ (σ (Sum.inl 0)) = P.incl p₀ := hp₀.symm
  have hinj : ∀ p q : Fin k ⊕ Fin m, straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q →
      configurationPosition p (boundaryBlowup σ π (t, b, u)) =
        configurationPosition q (boundaryBlowup σ π (t, b, u)) → p = q := fun p q hc he => by
    apply injective_configurationPoint hv
    rw [straightPoint_eq hv.1.1, straightPoint_eq hv.1.1, hc, he]
  have hrel : ∀ a c : FacePoint k' m', pointPosition a u = pointPosition c u → a = c :=
    fun a c he => by
      have h := hinj _ _ ((straightCentre_boundaryClusterIndex hgen.1 hp₀ a).trans
        (straightCentre_boundaryClusterIndex hgen.1 hp₀ c).symm) (by
          simp [configurationPosition_boundaryBlowup, masterPoint, he])
      exact Sum.map_injective.2 ⟨σ.injective.comp Sum.inl_injective,
        π.injective.comp Sum.inl_injective⟩ h
  have h0 : b.2 0 ∈ boundaryCoordRange P p₀ := by
    have h := hv₀.1 (σ (Sum.inl 0))
    simp only [boundaryBlowup, boundaryModelMap_fst_inl, zero_smul, add_zero, hx0] at h
    exact h
  have hout : ∀ i, b.1 i = (boundaryBlowup σ π (t, b, u)).1 (σ (Sum.inr i)) := fun i => by
    simp [boundaryBlowup, boundaryModelMap_fst_inr]
  have houtb : ∀ i, b.2 i.succ = (boundaryBlowup σ π (t, b, u)).2 (π (Sum.inr i)) := fun i => by
    simp [boundaryBlowup, boundaryModelMap_snd_inr]
  refine ⟨⟨⟨⟨fun i => ?_, fun c => ?_⟩, fun c => ?_, ?_, ?_⟩, fun i => ?_⟩, fun v => ?_, ?_, ?_⟩
  · rw [hout]
    exact hv.1.1.1 _
  · refine Fin.cases ?_ (fun i => ?_) c
    · exact h0
    · simp only [outerBoundary, Fin.cons_succ, houtb]
      exact hv.1.1.2 _
  · refine Fin.cases ?_ (fun i => ?_) c
    · exact hsrc
    · simp only [straightBoundary, outerBoundary, Fin.cons_succ, houtb]
      exact hv.1.2.1 _
  · intro i j he
    simp only [straightBulk, configurationBulkPoint, hout] at he
    exact Sum.inr_injective (σ.injective (hv.1.2.2.1 he))
  · -- the point of collapse differs from the other boundary points
    have hne : ∀ i : Fin mOut, straightBoundary P (outerBoundary π P y₀ p₀) b i.succ ≠
        straightBoundary P (outerBoundary π P y₀ p₀) b 0 := fun i he => by
      refine hsep (Sum.inr (π (Sum.inr i))) (Sum.inl (σ (Sum.inl 0))) (hgen.2.2 i) ?_
      rw [straightPoint_eq hv₀, straightPoint_eq hv₀]
      simp only [configurationPosition_inr, configurationPosition_inl, boundaryBlowup,
        boundaryModelMap_snd_inr, boundaryModelMap_fst_inl, zero_smul, add_zero]
      have h1 := congrArg P.incl he
      simp only [straightBoundary, outerBoundary, Fin.cons_zero, Fin.cons_succ] at h1
      rw [incl_boundaryParam (by rw [houtb]; exact hv.1.1.2 _), incl_boundaryParam h0] at h1
      show _ = (extChartAt (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl 0)))).symm _
      rw [hx0]
      exact h1
    intro c c' he
    induction c using Fin.cases with
    | zero =>
      induction c' using Fin.cases with
      | zero => rfl
      | succ j => exact absurd he.symm (hne j)
    | succ i =>
      induction c' using Fin.cases with
      | zero => exact absurd he (hne i)
      | succ j =>
        simp only [straightBoundary, outerBoundary, Fin.cons_succ, houtb] at he
        exact congrArg Fin.succ (Sum.inr_injective (π.injective (hv.1.2.2.2 he)))
  · rw [hout]
    exact hv.2 _
  · have h := hv.2 (σ (Sum.inl v.succ))
    simp only [boundaryBlowup, boundaryModelMap_fst_inl, boundaryModelBulk_boundarySlice,
      boundaryRelative, Fin.cons_succ] at h
    simpa [ht] using h
  · exact fun a c he => Sum.inl_injective (hrel (Sum.inl a) (Sum.inl c) he)
  · exact fun a c he => Sum.inr_injective
      (hrel (Sum.inr a) (Sum.inr c) (congrArg (horizontalLift n) he))

end BVBFV
