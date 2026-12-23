/-
The contraction of a cluster in the interior in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffCollapse
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaceLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFibreIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorModelDeterminant

/-!
# Contracting a cluster in the interior

Contracting the cluster by `t` towards its first point is the contraction of a projection.  The
coordinates with scale on the slice `ε` fill the configurations whose second point of the cluster
is on the side `ε` of the first, and on them the contraction multiplies the scale of the blown-up
coordinates by `t`.  On configurations of distinct points near the locus the outer configuration
and the relative positions are in their domains.

* `BVBFV.interiorScaling_eq_contraction`: the contraction.
* `BVBFV.image_interiorPolarMap`: the half covered by a slice.
* `BVBFV.mem_straightInterior_of_interiorBlowup`: outer and relative domains.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The coordinates of a contracted configuration. -/
theorem interiorModelCoordinates_scaling (t : ℝ) (v : ConfigurationVector n k m) :
    interiorModelCoordinates σ (interiorScaling σ t v) =
      ((interiorModelCoordinates σ v).1, t • (interiorModelCoordinates σ v).2) := by
  rw [interiorScaling, ContinuousLinearMap.comp_apply,
    ← Prod.mk.eta (p := interiorModelCoordinates σ v),
    ← interiorModelMap_one_smul, interiorModelCoordinates_modelMap]

theorem interiorScaling_zero_idem (v : ConfigurationVector n k m) :
    interiorScaling σ 0 (interiorScaling σ 0 v) = interiorScaling σ 0 v := by
  refine (LeftInverse.injective (interiorModelMap_coordinates σ)) ?_
  simp only [interiorModelCoordinates_scaling, zero_smul]

/-- Contracting the cluster is the contraction of a projection. -/
theorem interiorScaling_eq_contraction (t : ℝ) :
    interiorScaling (n := n) (m := m) σ t = clusterContraction (interiorScaling σ 0) t := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_rhs => rw [clusterContraction_apply, ← interiorModelMap_coordinates σ v]
  set z := interiorModelCoordinates σ v with hz
  simp only [interiorScaling, ContinuousLinearMap.comp_apply, interiorModelCoordinates_modelMap,
    ← hz]
  obtain ⟨b, s⟩ := z
  conv_rhs => rw [← interiorModelMap_one_smul σ 0, zero_smul]
  rw [← interiorModelMap_one_smul, ← map_sub, ← map_smul, ← map_add]
  congr 1
  simp

/-- A configuration with vanishing relative positions is fixed. -/
theorem interiorScaling_eq_self {v : ConfigurationVector n k m}
    (h : (interiorModelCoordinates σ v).2 = 0) (t : ℝ) : interiorScaling σ t v = v := by
  rw [interiorScaling, ContinuousLinearMap.comp_apply,
    ← Prod.mk.eta (p := interiorModelCoordinates σ v), ← interiorModelMap_one_smul, h, smul_zero,
    ← h, Prod.mk.eta, interiorModelMap_coordinates]

/-- The values of a slice. -/
theorem interiorSlice_values (ε : ℝ) (u : ConfigurationVector n j 1) :
    interiorSlice ε u 0 0 = ε ∧ horizontalProj n (interiorSlice ε u 0) = u.2 0 ∧
      ∀ i : Fin j, interiorSlice ε u i.succ = u.1 i := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp [interiorSlice, interiorRelative, Fin.tail]
  · ext l
    simp [interiorSlice, interiorRelative, Fin.tail, horizontalProj_eq_horizontalPart,
      horizontalPart]
  · simp [interiorSlice, interiorRelative, Fin.tail]

/-- The relative positions on a slice are those of the origin and the slice. -/
theorem interiorRelative_eq_cons (ε : ℝ) (u : ConfigurationVector n j 1) :
    interiorRelative ε u = Fin.cons 0 (interiorSlice ε u) := by
  funext i
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]

/-- The origin of the slice at height zero. -/
theorem interiorSlice_zero : interiorSlice (n := n) (j := j) 0 0 = 0 := by
  have h := map_zero (interiorSliceCone (n := n) (j := j) 0)
  rwa [← Prod.mk_zero_zero, interiorSliceCone_apply, zero_mul] at h

/-- Contracting a configuration given by scale, outer configuration and slice. -/
theorem interiorScaling_polarMap (t ε : ℝ) (z : PolarModel n (kOut + 1) m j 1) :
    interiorScaling σ t (interiorPolarMap σ ε (polarScale z)) =
      interiorBlowup σ (t * z.1, z.2.1, interiorSlice ε z.2.2) := by
  rw [interiorPolarMap_polarScale, interiorScaling_interiorModelMap, mul_one, interiorModelMap_smul]
  rfl

/-- **The half covered by a slice.** The coordinates with a positive scale on the slice `ε` reach
the configurations with the second point of the cluster on that side of the first. -/
theorem image_interiorPolarMap {ε : ℝ} (hε : ε * ε = 1) :
    (fun z : PolarModel n (kOut + 1) m j 1 => interiorPolarMap σ ε (polarScale z)) ''
        {z | 0 < z.1} =
      {v | 0 < ε * (interiorModelCoordinates σ v).2 0 0} := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    show 0 < ε * (interiorModelCoordinates σ (interiorPolarMap σ ε (polarScale z))).2 0 0
    rw [interiorPolarMap_polarScale, interiorModelCoordinates_modelMap]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, (interiorSlice_values ε z.2.2).1]
    rw [mul_left_comm, hε, mul_one]
    exact hz
  · intro hv
    set s := (interiorModelCoordinates σ v).2
    set r := ε * s 0 0 with hr
    have hr0 : r ≠ 0 := ne_of_gt hv
    refine ⟨(r, (interiorModelCoordinates σ v).1,
      (fun i => r⁻¹ • s i.succ, fun _ => r⁻¹ • horizontalProj n (s 0))), hv, ?_⟩
    show interiorPolarMap σ ε (polarScale _) = v
    rw [interiorPolarMap_polarScale]
    conv_rhs => rw [← interiorModelMap_coordinates σ v]
    refine congrArg (interiorModelMap σ 1) (Prod.ext rfl (funext fun i => ?_))
    obtain ⟨h0, h1, h2⟩ := interiorSlice_values (n := n) (j := j) ε
      (fun i => r⁻¹ • s i.succ, fun _ => r⁻¹ • horizontalProj n (s 0))
    simp only [Pi.smul_apply]
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · rw [PiLp.smul_apply, smul_eq_mul, h0, hr, mul_comm (ε * s 0 0), ← mul_assoc, hε, one_mul]
      · have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x l) h1
        simp only [horizontalProj_eq_horizontalPart, horizontalPart, PiLp.smul_apply,
          smul_eq_mul] at h ⊢
        rw [h, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    · rw [h2]
      exact smul_inv_smul₀ hr0 _

/-- The vectors of scale, outer configuration and slice in blown-up coordinates at scale `t`. -/
def interiorSliceFrame (t : ℝ) :
    PolarModel n (kOut + 1) m j 1 →L[ℝ] ℝ × InteriorModel n j kOut m :=
  (t • ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((interiorSliceCone 0).comp ((0 : _ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))

theorem interiorSliceFrame_apply (t : ℝ) (x : PolarModel n (kOut + 1) m j 1) :
    interiorSliceFrame t x = (t * x.1, x.2.1, interiorSlice 0 x.2.2) := by
  simp [interiorSliceFrame, interiorSliceCone_apply]

theorem continuous_interiorSliceFrame :
    Continuous (interiorSliceFrame (n := n) (m := m) (j := j) (kOut := kOut)) :=
  continuous_clm_apply.2 fun x => by simp only [interiorSliceFrame_apply]; fun_prop

/-- The differential of the contracted coordinates with scale, in blown-up coordinates. -/
theorem interiorScaling_polarDeriv (t ε : ℝ) (z x : PolarModel n (kOut + 1) m j 1) :
    interiorScaling σ t (interiorPolarMap σ ε (polarScaleDeriv z x)) =
      fderiv ℝ (interiorBlowup σ) (t * z.1, z.2.1, interiorSlice ε z.2.2)
        (interiorSliceFrame t x) := by
  obtain ⟨a, ξb, ξu⟩ := x
  obtain ⟨r, b, u⟩ := z
  have hd : polarScaleDeriv (n := n) (kB := kOut + 1) (mB := m) (kU := j) (mU := 1)
      (r, b, u) (a, ξb, ξu) = (a, ξb, a • u + r • ξu) := by
    simp [polarScaleDeriv]
  have hcone : interiorSlice (ε * a) (a • u + r • ξu) =
      a • interiorSlice ε u + r • interiorSlice 0 ξu := by
    have e : ((a, a • u + r • ξu) : ℝ × ConfigurationVector n j 1) =
        a • (1, u) + r • (0, ξu) := by simp
    rw [← interiorSliceCone_apply, e, map_add, map_smul, map_smul, interiorSliceCone_apply,
      interiorSliceCone_apply, mul_one, mul_zero]
  rw [hd, interiorPolarMap_apply, interiorScaling_interiorModelMap, mul_one, hcone,
    interiorSliceFrame_apply,
    fderiv_interiorBlowup_apply, ← interiorModelMap_one_smul σ t, smul_add, smul_smul,
    smul_smul]
  exact congrArg (fun x => interiorModelMap σ 1 (ξb, x)) (add_comm _ _)

variable {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

/-- In the locus the base is fixed by the contractions. -/
theorem interiorModelCoordinates_straightBase (hbase : (x₀, y₀) ∈ interiorLocus P σ) :
    (interiorModelCoordinates σ (straightBase P x₀ y₀)).2 = 0 := by
  refine funext fun i => ?_
  have e : extChartAt (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl i.succ))) (x₀ (σ (Sum.inl i.succ))) =
      extChartAt (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl 0))) (x₀ (σ (Sum.inl 0))) :=
    congrArg (fun x : P.M => extChartAt (𝓡∂ (n + 1)) x x) (hbase i.succ)
  simpa [interiorModelCoordinates, straightBase, configurationPosition_inl, sub_eq_zero] using e

theorem interiorScaling_straightBase (hbase : (x₀, y₀) ∈ interiorLocus P σ) (t : ℝ) :
    interiorScaling σ t (straightBase P x₀ y₀) = straightBase P x₀ y₀ :=
  interiorScaling_eq_self σ (interiorModelCoordinates_straightBase σ hbase) t

/-- The cluster of a generic configuration is at positive height. -/
theorem straightBase_height_pos (hgen : (x₀, y₀) ∈ interiorGenericLocus P σ) :
    0 < (straightBase P x₀ y₀).1 (σ (Sum.inl 0)) 0 := by
  have h0 := extChartAt_target_subset_range _
    ((straightBase_mem_region P x₀ y₀).1 (σ (Sum.inl 0)))
  rw [range_modelWithCornersEuclideanHalfSpace] at h0
  refine lt_of_le_of_ne h0 fun he => ?_
  exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp hgen.2.1
    ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ _)).2
      he.symm)

/-- The points of a configuration with the cluster at its first point are the collapse of the
outer points. -/
theorem straightPoints_interiorBlowup_zero (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (b : ConfigurationVector n (kOut + 1) m)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    (straightBulk P x₀ (interiorBlowup σ (0, b, s)),
        straightBoundary P y₀ (interiorBlowup σ (0, b, s))) =
      interiorCollapse P σ
        (straightBulk P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) b)
        (straightBoundary P y₀ b) := by
  refine Prod.ext (funext fun v => ?_) rfl
  obtain ⟨i | i, rfl⟩ := σ.surjective v <;>
    simp only [interiorCollapse, straightBulk, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, configurationBulkPoint, interiorBlowup, Fin.tail, Fin.cons_zero, Fin.cons_succ]
  · have e : x₀ (σ (Sum.inl i)) = x₀ (σ (Sum.inl 0)) := hbase i
    rw [interiorModelMap_fst_inl, zero_smul, add_zero, e]
  · rw [interiorModelMap_fst_inr]

/-- **Near the locus the outer configuration and relative positions of a configuration of distinct
points are in their domains.** -/
theorem mem_straightInterior_of_interiorBlowup (hgen : (x₀, y₀) ∈ interiorGenericLocus P σ)
    {t : ℝ} {b : ConfigurationVector n (kOut + 1) m}
    {s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : interiorBlowup σ (t, b, s) ∈ straightInterior P x₀ y₀)
    (hv₀ : interiorBlowup σ (0, b, s) ∈ straightRegion P x₀ y₀)
    (hsrc : ∀ l, straightBoundary P y₀ b l ∈ (extChartAt (𝓡 n) (y₀ l)).source)
    (hsep : IsApart P x₀ y₀ (interiorBlowup σ (0, b, s))) :
    b ∈ straightInterior P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) y₀ ∧
      Injective (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) := by
  set v₀ := interiorBlowup σ (0, b, s)
  set w := interiorBlowup σ (t, b, s)
  have h00 : v₀.1 (σ (Sum.inl 0)) = b.1 0 := by
    simp [v₀, interiorBlowup, interiorModelMap_fst_inl]
  have hw0 : w.1 (σ (Sum.inl 0)) = b.1 0 := by
    simp [w, interiorBlowup, interiorModelMap_fst_inl, interiorModelBulk]
  have h0r : ∀ i, v₀.1 (σ (Sum.inr i)) = b.1 i.succ := fun i => by
    simp [v₀, interiorBlowup, interiorModelMap_fst_inr]
  have hwr : ∀ i, w.1 (σ (Sum.inr i)) = b.1 i.succ := fun i => by
    simp [w, interiorBlowup, interiorModelMap_fst_inr]
  have hne : ∀ i, straightBulk P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) b 0 ≠
      straightBulk P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) b (Fin.succ i) :=
    fun i he => by
      refine hsep (Sum.inl (σ (Sum.inl 0))) (Sum.inl (σ (Sum.inr i)))
        (fun hc => hgen.2.2 i hc.symm) ?_
      show straightBulk P x₀ v₀ _ = straightBulk P x₀ v₀ _
      simpa [straightBulk, configurationBulkPoint, h00, h0r] using he
  refine ⟨⟨⟨⟨fun i => ?_, fun l => hv₀.2 l⟩, hsrc, fun i i' he => ?_, hv.1.2.2.2⟩,
    fun i => ?_⟩, ?_⟩
  · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · simp only [Fin.cons_zero]; rw [← h00]; exact hv₀.1 _
    · simp only [Fin.cons_succ]; rw [← h0r]; exact hv₀.1 _
  · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;>
      obtain rfl | ⟨i', rfl⟩ := i'.eq_zero_or_eq_succ
    · rfl
    · exact absurd he (hne i')
    · exact absurd he.symm (hne i)
    · have h' : straightBulk P x₀ w (σ (Sum.inr i)) = straightBulk P x₀ w (σ (Sum.inr i')) := by
        simpa [straightBulk, configurationBulkPoint, hwr] using he
      exact congrArg Fin.succ (Sum.inr_injective (σ.injective (hv.1.2.2.1 h')))
  · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · rw [← hw0]; exact hv.2 _
    · rw [← hwr]; exact hv.2 _
  · intro a a' he
    refine Sum.inl_injective (σ.injective (hv.1.2.2.1 ?_))
    show straightBulk P x₀ w (σ (Sum.inl a)) = straightBulk P x₀ w (σ (Sum.inl a'))
    simp only [straightBulk, configurationBulkPoint, w, interiorBlowup, interiorModelMap_fst_inl,
      interiorModelBulk_apply, he]
    have e : x₀ (σ (Sum.inl a)) = x₀ (σ (Sum.inl a')) := (hgen.1 a).trans (hgen.1 a').symm
    rw [e]

end BVBFV
