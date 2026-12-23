/-
The pointwise limit of the cutoff integrand at a cluster in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.MovingForms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorScalingGeometry
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.RadialWedge

/-!
# The contracted cutoff integrand at scale zero

Near a configuration at which a cluster of bulk points meets alone off the boundary a weight is a
sum of squares of a map which bounds the size of the cluster.  In coordinates contracted by the
scale of the cutoff, at scale `r` times a point of the slice `ε` of relative positions, the
coefficient of the cutoff's differential against the factors tends to the derivative of the cutoff
along the ray times the density of the face, and to zero off the face.

* `BVBFV.IsInteriorClusterChart`: the local data.
* `BVBFV.scaledInteriorCutoff`: the contracted coefficient.
* `BVBFV.interiorFaceDomain`, `BVBFV.interiorFaceWeight`: the face and its weighted density.
* `BVBFV.tendsto_scaledInteriorCutoff`, `BVBFV.tendsto_scaledInteriorCutoff_zero`: the limits.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ}

/-- The coordinates within `δ` of a base in the half spaces. -/
abbrev straightHalfBall (P : PolarisedManifold n) (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) (δ : ℝ) :
    Set (ConfigurationVector n k m) :=
  closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m

variable (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k) (P : PolarisedManifold n)
  (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) (G : GaugeData n P.M P.N)
  (S : List (PointFactor n k m P.M P.N)) (f : (Fin k → P.M) × (Fin m → P.N) → ℝ) {r : ℕ}
  (g : ConfigurationVector n k m → Fin r → ℝ)

/-- Local data at a configuration whose cluster meets alone off the boundary: on the half ball of
radius `δ` the sign is constant, points of different centres are apart, and a map vanishes at
collapsed configurations and bounds the relative positions by `c`. -/
structure IsInteriorClusterChart (δ c : ℝ) : Prop where
  generic : (x₀, y₀) ∈ interiorGenericLocus P σ
  pos : 0 < δ
  const_pos : 0 < c
  height : 2 * δ ≤ (straightBase P x₀ y₀).1 (σ (Sum.inl 0)) 0
  subset : straightHalfBall P x₀ y₀ δ ⊆ straightRegion P x₀ y₀
  apart : ∀ v ∈ straightHalfBall P x₀ y₀ δ, IsApart P x₀ y₀ v
  source : ∀ v ∈ straightHalfBall P x₀ y₀ δ, ∀ b,
    straightBoundary P y₀ v b ∈ (extChartAt (𝓡 n) (y₀ b)).source
  smooth : ContDiffOn ℝ 2 g (straightHalfBall P x₀ y₀ δ)
  zero : ∀ v ∈ straightHalfBall P x₀ y₀ δ, (interiorModelCoordinates σ v).2 = 0 → g v = 0
  lower : ∀ v ∈ straightHalfBall P x₀ y₀ δ, c * ‖(interiorModelCoordinates σ v).2‖ ≤ ‖g v‖

/-- The weighted differential of the cutoff of a sum of squares times the factors, in straight
coordinates. -/
def cutoffCoefficient (δ ε : ℝ) (v : ConfigurationVector n k m)
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) : ℝ :=
  f (straightBulk P x₀ v, straightBoundary P y₀ v) *
    wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
      (0 : Fin 1) (cutoffDifferential g (straightHalfBall P x₀ y₀ δ) ε v)⟩ ::
        straightList x₀ y₀ G S v) w

/-- The coefficient at scale `ε` in coordinates contracted by `ε`. -/
def scaledInteriorCutoff (δ ε : ℝ) : ConfigurationVector n k m → ℝ :=
  (interiorScaling σ ε ⁻¹' straightInterior P x₀ y₀).indicator fun v =>
    cutoffCoefficient P x₀ y₀ G S f g δ ε (interiorScaling σ ε v)
      (⇑(interiorScaling σ ε) ∘ ⇑(configurationBasis n k m))

/-- The face of the cluster near the base on the slice `ε`. -/
def interiorFaceDomain (δ ε : ℝ) :
    Set (ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) :=
  {z | interiorModelMap σ 0 (z.1, 0) ∈ ball (straightBase P x₀ y₀) δ ∧
    z.1 ∈ straightInterior P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) y₀ ∧
    Injective (interiorRelative ε z.2)}

/-- The density of the face with the weight, on the face. -/
def interiorFaceWeight (δ ε : ℝ) :
    ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1 → ℝ :=
  (interiorFaceDomain σ P x₀ y₀ δ ε).indicator fun z =>
    f (straightBulk P x₀ (interiorModelMap σ 0 (z.1, 0)),
        straightBoundary P y₀ (interiorModelMap σ 0 (z.1, 0))) *
      interiorDensity σ P x₀ y₀ G S ε z

/-- The square of the velocity of the map along the slice. -/
def interiorSlopeRate (δ ε : ℝ)
    (z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) : ℝ :=
  ∑ i, fderivWithin ℝ g (straightHalfBall P x₀ y₀ δ) (interiorModelMap σ 0 (z.1, 0))
    (interiorModelMap σ 1 (0, interiorSlice ε z.2)) i ^ 2

/-- The sign of the coordinates with scale on the slice `ε`. -/
def interiorPolarSign (n m : ℕ) (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k) (ε : ℝ) : ℝ :=
  ε * ((-1) ^ (n * m) * signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ)))

variable {σ P x₀ y₀ G S f g} {δ c : ℝ}

theorem interiorPolarSign_mul_self {ε : ℝ} (hε : |ε| = 1) :
    interiorPolarSign n m σ ε * interiorPolarSign n m σ ε = 1 := by
  rw [← abs_mul_abs_self]
  simp only [interiorPolarSign, abs_interiorPolarSign σ hε, one_mul]

/-- Collapsed configurations do not see the relative positions. -/
theorem interiorModelMap_zero (b : ConfigurationVector n (kOut + 1) m)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorModelMap σ 0 (b, s) = interiorModelMap σ 0 (b, 0) := by
  rw [interiorModelMap_eq_add, zero_smul, add_zero]

/-- The collapse of a configuration off the boundary is off the boundary. -/
theorem interiorModelMap_zero_pos {t : ℝ} {b : ConfigurationVector n (kOut + 1) m}
    {s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ i, 0 < (interiorModelMap σ t (b, s)).1 i 0) (i : Fin k) :
    0 < (interiorModelMap σ 0 (b, 0)).1 i 0 := by
  obtain ⟨a | a, rfl⟩ := σ.surjective i
  · have h' := h (σ (Sum.inl 0))
    rw [interiorModelMap_fst_inl] at h'
    simpa [interiorModelMap_fst_inl, interiorModelBulk] using h'
  · simpa [interiorModelMap_fst_inr] using h (σ (Sum.inr a))

/-- The collapse of an outer configuration off the boundary is off the boundary. -/
theorem interiorModelMap_zero_pos_of_outer {b : ConfigurationVector n (kOut + 1) m}
    (h : ∀ i, 0 < b.1 i 0) (i : Fin k) : 0 < (interiorModelMap σ 0 (b, 0)).1 i 0 := by
  obtain ⟨a | a, rfl⟩ := σ.surjective i
  · simp [interiorModelMap_fst_inl, h 0]
  · simp [interiorModelMap_fst_inr, h a.succ]

/-- Coordinates in the open ball with positive heights are in the half ball. -/
theorem mem_straightHalfBall {v : ConfigurationVector n k m}
    (hv : v ∈ ball (straightBase P x₀ y₀) δ) (hpos : ∀ i, 0 < v.1 i 0) :
    v ∈ straightHalfBall P x₀ y₀ δ :=
  mem_of_mem_nhds (halfBall_mem_nhds hv hpos)

namespace IsInteriorClusterChart

variable (hC : IsInteriorClusterChart σ P x₀ y₀ g δ c)

include hC

theorem interior_nonempty : (interior (straightHalfBall P x₀ y₀ δ)).Nonempty :=
  nonempty_interior_halfBall (straightRegion_subset_halfSpace (straightBase_mem_region P x₀ y₀))
    hC.pos

/-- At a collapsed configuration the derivative vanishes on collapsed velocities. -/
theorem fderivWithin_collapsed {v : ConfigurationVector n k m}
    (hv : interiorScaling σ 0 v ∈ ball (straightBase P x₀ y₀) δ)
    (hpos : ∀ i, 0 < (interiorScaling σ 0 v).1 i 0) (ξ : ConfigurationVector n k m) :
    fderivWithin ℝ g (straightHalfBall P x₀ y₀ δ) (interiorScaling σ 0 v)
      (interiorScaling σ 0 ξ) = 0 := by
  set v₀ := interiorScaling σ 0 v
  refine fderivWithin_apply_eq_zero_of_eventually
    (hC.smooth.differentiableOn two_ne_zero _ (mem_straightHalfBall hv hpos)) ?_
  have ht : Tendsto (fun s : ℝ => v₀ + s • interiorScaling σ 0 ξ) (𝓝 0) (𝓝 v₀) :=
    Continuous.tendsto' (by fun_prop) 0 v₀ (by rw [zero_smul, add_zero])
  filter_upwards [ht (halfBall_mem_nhds hv hpos)] with s hs
  refine ⟨hs, hC.zero _ hs ?_⟩
  simp [v₀, map_add, map_smul, interiorModelCoordinates_scaling]

/-- The map vanishes at collapsed configurations. -/
theorem map_collapsed_eq_zero {b : ConfigurationVector n (kOut + 1) m}
    (h : interiorModelMap σ 0 (b, 0) ∈ straightHalfBall P x₀ y₀ δ) :
    g (interiorModelMap σ 0 (b, 0)) = 0 :=
  hC.zero _ h (by
    rw [← interiorModelMap_one_smul, interiorModelCoordinates_modelMap]
    exact zero_smul _ _)

/-- A point of the face is in the region blown up. -/
theorem mem_blowupRegion {ε : ℝ}
    {z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1}
    (hz : z ∈ interiorFaceDomain σ P x₀ y₀ δ ε) :
    ((0 : ℝ), z.1, interiorSlice ε z.2) ∈
      interiorBlowupRegion σ P x₀ y₀ (x₀ (σ (Sum.inl 0))) := by
  refine ⟨le_rfl, ?_, hz.2.1, ?_, fun h => absurd h (lt_irrefl _)⟩
  · show Injective (Fin.cons 0 (interiorSlice ε z.2) : Fin (j + 2) → _)
    rw [← interiorRelative_eq_cons]
    exact hz.2.2
  · rw [interiorBlowup, interiorModelMap_zero]
    exact hC.subset (mem_straightHalfBall hz.1 (interiorModelMap_zero_pos_of_outer hz.2.1.2))

/-- The rate along a slice is positive on the face. -/
theorem slopeRate_pos {ε : ℝ} (hε : ε ≠ 0)
    {z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1}
    (hz : z ∈ interiorFaceDomain σ P x₀ y₀ δ ε) :
    0 < interiorSlopeRate σ P x₀ y₀ g δ ε z := by
  set s := interiorSlice ε z.2
  set v₀ := interiorModelMap (n := n) (m := m) σ 0 (z.1, 0)
  set d := interiorModelMap (n := n) (m := m) σ 1 (0, s)
  set v := interiorModelMap (n := n) (m := m) σ 1 (z.1, s)
  have hs : s ≠ 0 := fun h => hε <| by
    rw [← (interiorSlice_values ε z.2).1, show interiorSlice ε z.2 = 0 from h]
    rfl
  have hB : straightHalfBall P x₀ y₀ δ ∈ 𝓝 v₀ :=
    halfBall_mem_nhds hz.1 (interiorModelMap_zero_pos_of_outer hz.2.1.2)
  have hS₀ : interiorScaling σ 0 v = v₀ := by
    rw [interiorScaling_interiorModelMap, mul_one, interiorModelMap_zero]
  have hsub : v - interiorScaling σ 0 v = d := by
    rw [hS₀]
    simp only [v, v₀, d]
    rw [interiorModelMap_eq_add σ 1, one_smul, add_sub_cancel_left]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      clusterContraction (interiorScaling σ 0) t v ∈ straightHalfBall P x₀ y₀ δ := by
    refine ((Continuous.tendsto' ?_ 0 v₀ ?_).mono_left nhdsWithin_le_nhds).eventually hB
    · simp only [clusterContraction_apply]; fun_prop
    · rw [clusterContraction_apply, zero_smul, add_zero, hS₀]
  have hlim := (tendsto_contraction_smul
    (hC.smooth.differentiableOn two_ne_zero _ (hS₀.symm ▸ mem_of_mem_nhds hB))
    (hS₀.symm ▸ hC.map_collapsed_eq_zero (mem_of_mem_nhds hB)) hev).norm
  rw [hsub, hS₀] at hlim
  have hlow : c * ‖s‖ ≤ ‖fderivWithin ℝ g (straightHalfBall P x₀ y₀ δ) v₀ d‖ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have h1 := hC.lower _ ht
    rw [← interiorScaling_eq_contraction, interiorModelCoordinates_scaling,
      interiorModelCoordinates_modelMap, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0), le_inv_mul_iff₀ ht0,
      ← interiorScaling_eq_contraction]
    linarith [h1]
  have hne : fderivWithin ℝ g (straightHalfBall P x₀ y₀ δ) v₀ d ≠ 0 := fun h => by
    rw [h, norm_zero] at hlow
    exact (mul_pos hC.const_pos (norm_pos_iff.2 hs)).not_ge hlow
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, pow_two_pos_of_ne_zero hi⟩

end IsInteriorClusterChart

variable (σ) in
/-- The standard basis of scale, outer configuration and slice, numbered as the coordinates of
configurations. -/
def interiorPolarBasis :
    Basis (Fin (k * (n + 1) + m * n)) ℝ (PolarModel n (kOut + 1) m j 1) :=
  (polarBasis n (kOut + 1) m j 1).reindex (finCongr (interiorPolar_card σ).symm)

/-- The place of the scale in that basis. -/
def interiorScalePlace (n m : ℕ) (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k) :
    Fin (k * (n + 1) + m * n) :=
  (finCongr (interiorPolar_card σ).symm) (polarIndex _ _ (Sum.inl ()))

theorem interiorPolarBasis_scalePlace :
    interiorPolarBasis (n := n) (m := m) σ (interiorScalePlace n m σ) = (1, 0) := by
  simp [interiorScalePlace, interiorPolarBasis, polarBasis, Basis.prod_apply]

/-- The scale against the limits of the factors gives the density of the face. -/
theorem wedgeValue_coord_eq_interiorDensity
    (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ i ∈ S, i.IsRegular)
    (hbase : (x₀, y₀) ∈ interiorLocus P σ) {ε : ℝ}
    {z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1}
    (hR0 : ((0 : ℝ), z.1, interiorSlice ε z.2) ∈
      interiorBlowupRegion σ P x₀ y₀ (x₀ (σ (Sum.inl 0))))
    {Φ : ∀ i : PointFactor n k m P.M P.N, ℝ × InteriorModel n j kOut m →
      (ℝ × InteriorModel n j kOut m) [⋀^Fin i.degree]→L[ℝ] ℝ}
    (hΦc : ∀ i ∈ S, ContinuousOn (Φ i)
      (interiorBlowupRegion σ P x₀ y₀ (x₀ (σ (Sum.inl 0)))))
    (hΦeq : ∀ i ∈ S, ∀ x ∈ interiorBlowupRegion σ P x₀ y₀ (x₀ (σ (Sum.inl 0))), 0 < x.1 →
      Φ i x = (straightValue P x₀ y₀ G (interiorBlowup σ x) i).compContinuousLinearMap
        (fderiv ℝ (interiorBlowup σ) x)) :
    wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        ((interiorPolarBasis σ).coord (interiorScalePlace n m σ)))⟩ :: S.map fun i =>
        (⟨i.degree, (Φ i (0, z.1, interiorSlice ε z.2)).compContinuousLinearMap
          (interiorSliceFrame 0)⟩ : HomForm (PolarModel n (kOut + 1) m j 1)))
      (interiorPolarBasis (n := n) (m := m) σ) = interiorDensity σ P x₀ y₀ G S ε z := by
  set B := interiorPolarBasis (n := n) (m := m) σ
  set i₀ := interiorScalePlace n m σ with hi₀
  set z₁ : InteriorModel n j kOut m := (z.1, interiorSlice ε z.2)
  have h := interiorPolar_card (n := n) (m := m) σ
  have hd : degreeSum (S.map fun i => (⟨i.degree,
      (Φ i (0, z₁)).compContinuousLinearMap (interiorSliceFrame 0)⟩ :
        HomForm (PolarModel n (kOut + 1) m j 1))) =
        ((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n) := by
    rw [degreeSum_map]
    omega
  have hcard : 1 + (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n)) =
      k * (n + 1) + m * n := by
    omega
  rw [wedgeValue_congr_cast _ hcard ⇑B]
  set w := ⇑B ∘ Fin.cast hcard with hw
  have hw0 : w 0 = B i₀ := by
    refine congrArg B (Fin.ext ?_)
    simp [i₀, interiorScalePlace, polarIndex, finSuccEquiv]
  rw [wedgeValue_cons_of_kills _ _ hd w ?_ fun i hi => ?_]
  · obtain ⟨-, hl⟩ := exists_interiorDensity_limit (G := G) heta hbase rfl hS ε
    refine tendsto_nhds_unique ?_ (hl z hR0)
    have hframe : (⇑(interiorSliceFrame 0) ∘ fun i => w (Fin.natAdd 1 i)) =
        interiorDensityFrame (n := n) (j := j) (kOut := kOut) (m := m) := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · have he : (Fin.cast h (Fin.cast hcard (Fin.natAdd 1 (Fin.castAdd _ l)))) =
            Fin.castAdd _ l.succ := Fin.ext (by simp [add_comm])
        simp only [Function.comp_apply, hw, B, interiorPolarBasis, Basis.reindex_apply,
          coe_polarBasis, finCongr_symm, finCongr_apply, he, Fin.append_left, Fin.cons_succ,
          interiorSliceFrame_apply]
        simp [interiorDensityFrame, interiorSlice_zero]
      · have he : (Fin.cast h (Fin.cast hcard (Fin.natAdd 1 (Fin.natAdd _ l)))) =
            Fin.natAdd _ l := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, hw, B, interiorPolarBasis, Basis.reindex_apply,
          coe_polarBasis, finCongr_symm, finCongr_apply, he, Fin.append_right,
          interiorSliceFrame_apply]
        simp [interiorDensityFrame]
    have hrw : wedgeValue (S.map fun i => (⟨i.degree,
        (Φ i (0, z₁)).compContinuousLinearMap (interiorSliceFrame 0)⟩ :
          HomForm (PolarModel n (kOut + 1) m j 1))) (fun i => w (Fin.natAdd 1 i)) =
        wedgeValue (S.map fun i => (⟨i.degree, Φ i (0, z₁)⟩ :
          HomForm (ℝ × InteriorModel n j kOut m))) interiorDensityFrame := by
      rw [← hframe, ← wedgeValue_map_comp, List.map_map]
      rfl
    have hcont : Tendsto (fun τ => wedgeValue (S.map fun i => (⟨i.degree, Φ i (τ, z₁)⟩ :
        HomForm (ℝ × InteriorModel n j kOut m))) interiorDensityFrame) (𝓝[>] 0)
        (𝓝 (wedgeValue (S.map fun i => (⟨i.degree, Φ i (0, z₁)⟩ :
          HomForm (ℝ × InteriorModel n j kOut m))) interiorDensityFrame)) :=
      ((continuousOn_wedgeValue S PointFactor.degree (fun x i => Φ i x) hΦc
        (fun _ => interiorDensityFrame) continuousOn_const) _ hR0).tendsto.comp
          (tendsto_nhdsWithin_iff.2
            ⟨((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).mono_left
              nhdsWithin_le_nhds, eventually_mem_interiorBlowupRegion hbase rfl hR0⟩)
    rw [hrw]
    refine hcont.congr' ?_
    filter_upwards [eventually_mem_interiorBlowupRegion hbase rfl hR0, self_mem_nhdsWithin]
      with τ hτR (hτ0 : 0 < τ)
    rw [← wedgeValue_map_comp, List.map_map]
    refine congrArg (fun l => wedgeValue l interiorDensityFrame)
      (List.map_congr_left fun i hi => ?_)
    show (⟨i.degree, Φ i (τ, z₁)⟩ : HomForm (ℝ × InteriorModel n j kOut m)) = ⟨i.degree, _⟩
    rw [hΦeq i hi _ hτR hτ0]
  · rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      LinearMap.coe_toContinuousLinearMap', hw0, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same]
  · rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, hw, Function.comp_apply,
      Basis.repr_self, Finsupp.single_apply, if_neg]
    intro he
    refine hi (Fin.ext ?_)
    have := congrArg Fin.val he
    simpa [hi₀, interiorScalePlace, polarIndex, finSuccEquiv] using this

/-- The straight points depend continuously on the coordinates. -/
theorem continuousOn_straightPoints :
    ContinuousOn (fun v => (straightBulk P x₀ v, straightBoundary P y₀ v))
      (straightRegion P x₀ y₀) := by
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun i => continuousOn_straightPoint (Sum.inl i))
    (continuousOn_pi.2 fun b v hv => ?_)
  exact (ContinuousAt.comp (x := v) (f := fun v : ConfigurationVector n k m => v.2 b)
    (contMDiffAt_boundaryParam (hv.2 b)).continuousAt
    ((continuous_apply b).comp continuous_snd).continuousAt).continuousWithinAt

/-- **The limit on the face.** -/
theorem tendsto_scaledInteriorCutoff (hC : IsInteriorClusterChart σ P x₀ y₀ g δ c)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ i ∈ S, i.IsRegular)
    (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n) (hf : Continuous f)
    {ε : ℝ} (hε : |ε| = 1) {z : PolarModel n (kOut + 1) m j 1} (hz0 : 0 < z.1)
    (hz : z.2 ∈ interiorFaceDomain σ P x₀ y₀ δ ε) :
    Tendsto (fun t => z.1 ^ (j * (n + 1) + 1 * n) *
        scaledInteriorCutoff σ P x₀ y₀ G S f g δ t (interiorPolarMap σ ε (polarScale z)))
      (𝓝[>] 0) (𝓝 (interiorPolarSign n m σ ε *
        (cutoffSlope (z.1 ^ 2 * interiorSlopeRate σ P x₀ y₀ g δ ε z.2) *
          (2 * z.1 * interiorSlopeRate σ P x₀ y₀ g δ ε z.2) *
            interiorFaceWeight σ P x₀ y₀ G S f δ ε z.2))) := by
  classical
  set B := straightHalfBall P x₀ y₀ δ
  set v := interiorPolarMap σ ε (polarScale z) with hv
  set z₁ : InteriorModel n j kOut m := (z.2.1, interiorSlice ε z.2.2) with hz₁
  set v₀ := interiorModelMap σ 0 (z.2.1, 0) with hv₀
  set γ := fun t : ℝ => interiorBlowup σ (t * z.1, z₁)
  set d := interiorModelMap (n := n) (m := m) σ 1 (0, interiorSlice ε z.2.2)
  have hpt : ∀ t, interiorScaling σ t v = γ t := fun t => interiorScaling_polarMap σ t ε z
  have hS₀ : interiorScaling σ 0 v = v₀ := by
    rw [hpt]
    simp only [γ, zero_mul, interiorBlowup, hz₁]
    exact interiorModelMap_zero _ _
  have hsub : v - interiorScaling σ 0 v = z.1 • d := by
    rw [hS₀, hv, interiorPolarMap_polarScale,
      interiorModelMap_one_smul σ z.1 z.2.1 (interiorSlice ε z.2.2),
      interiorModelMap_eq_add σ z.1, add_sub_cancel_left]
  have hB : B ∈ 𝓝 v₀ := halfBall_mem_nhds hz.1 (interiorModelMap_zero_pos_of_outer hz.2.1.2)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 v₀) :=
    (((contDiff_interiorBlowup (r := 1) σ).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).tendsto' 0 v₀
        ((hpt 0).symm.trans hS₀)).mono_left nhdsWithin_le_nhds
  have hR0 := hC.mem_blowupRegion hz
  have hτ : Tendsto (fun t : ℝ => t * z.1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul z.1)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht => mul_pos (mem_Ioi.1 ht) hz0⟩
  have hevR : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (t * z.1, z₁) ∈ interiorBlowupRegion σ P x₀ y₀ (x₀ (σ (Sum.inl 0))) :=
    hτ.eventually (eventually_mem_interiorBlowupRegion hC.generic.1 rfl hR0)
  have hevI : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ straightInterior P x₀ y₀ := by
    filter_upwards [hevR, self_mem_nhdsWithin] with t h (ht : 0 < t)
    exact h.2.2.2.2 (mul_pos ht hz0)
  have hevB : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ B := hγ.eventually hB
  choose! Φ hΦc hΦeq using fun i (hi : i ∈ S) => exists_interiorExtension (G := G) heta
    hC.generic.1 (rfl : x₀ (σ (Sum.inl 0)) = _) (hS i hi)
  let Cm : ℝ → PolarModel n (kOut + 1) m j 1 →L[ℝ] ConfigurationVector n k m := fun t =>
    (fderiv ℝ (interiorBlowup σ) (t * z.1, z₁)).comp (interiorSliceFrame t)
  have ha : ∀ i ∈ S, Tendsto (fun t =>
      (straightValue P x₀ y₀ G (γ t) i).compContinuousLinearMap (Cm t)) (𝓝[>] 0)
      (𝓝 ((Φ i (0, z₁)).compContinuousLinearMap (interiorSliceFrame 0))) := by
    intro i hi
    have hT : Tendsto (interiorSliceFrame (n := n) (j := j) (kOut := kOut) (m := m)) (𝓝[>] 0)
        (𝓝 (interiorSliceFrame 0)) :=
      (continuous_interiorSliceFrame.tendsto 0).mono_left nhdsWithin_le_nhds
    have hΦT : Tendsto (fun τ : ℝ => Φ i (τ, z₁)) (𝓝[>] 0) (𝓝 (Φ i (0, z₁))) :=
      ((hΦc i hi) _ hR0).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).mono_left
          nhdsWithin_le_nhds, eventually_mem_interiorBlowupRegion hC.generic.1 rfl hR0⟩)
    refine Tendsto.congr' ?_ (tendsto_compContinuousLinearMap (hΦT.comp hτ) hT)
    filter_upwards [hevR, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simp only [Function.comp_apply, Cm, γ]
    rw [hΦeq i hi _ ht (mul_pos ht0 hz0)]
    rfl
  let β : ℝ → PolarModel n (kOut + 1) m j 1 →L[ℝ] ℝ := fun t =>
    (cutoffDifferential g B t (γ t)).comp (Cm t)
  have hCm : ∀ t x, Cm t x = interiorScaling σ t (interiorPolarMap σ ε (polarScaleDeriv z x)) :=
    fun t x => (interiorScaling_polarDeriv σ t ε z x).symm
  obtain ⟨K, hK0, hK⟩ := exists_cutoffDifferential_contraction_bound
    (S₀ := interiorScaling (n := n) (m := m) σ 0) (convex_halfBall _ _) (isCompact_halfBall _ _)
    hC.interior_nonempty hC.smooth ‖v‖
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, |β t (interiorPolarBasis σ i)| ≤
      ∑ i, K * ‖interiorPolarMap σ ε (polarScaleDeriv z (interiorPolarBasis σ i))‖ := by
    filter_upwards [hevB, self_mem_nhdsWithin] with t ht (ht0 : 0 < t) i
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg hK0 (norm_nonneg _))
      (Finset.mem_univ i))
    simp only [β, ContinuousLinearMap.comp_apply, hCm]
    rw [← hpt] at ht ⊢
    rw [interiorScaling_eq_contraction σ t] at ht ⊢
    exact hK t ht0 v le_rfl ht (hS₀.symm ▸ mem_of_mem_nhds hB)
      (hC.fderivWithin_collapsed (hS₀.symm ▸ hz.1)
        (hS₀.symm ▸ interiorModelMap_zero_pos_of_outer hz.2.1.2)) _
  set q := interiorSlopeRate σ P x₀ y₀ g δ ε z.2
  have hd0 : interiorScaling σ 0 d = 0 := by
    rw [interiorScaling_interiorModelMap, mul_one, interiorModelMap_zero, Prod.mk_zero_zero,
      map_zero]
  have hβ : Tendsto (fun t => β t (interiorPolarBasis σ (interiorScalePlace n m σ))) (𝓝[>] 0)
      (𝓝 (cutoffSlope (z.1 ^ 2 * q) * (2 * z.1 * q))) := by
    have h := tendsto_cutoffDifferential_contraction (g := g) (v' := v) (ξ := d)
      (convex_halfBall _ _) hC.interior_nonempty hC.smooth (hS₀.symm ▸ mem_of_mem_nhds hB)
      (hS₀.symm ▸ hC.map_collapsed_eq_zero (mem_of_mem_nhds hB)) hd0
      (hevB.mono fun t ht => by rwa [← interiorScaling_eq_contraction, hpt])
    rw [hsub, hS₀] at h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h
    have h1 : ∀ i, (z.1 * fderivWithin ℝ g B v₀ d i) ^ 2 =
        z.1 ^ 2 * fderivWithin ℝ g B v₀ d i ^ 2 := fun i => mul_pow _ _ _
    have h2 : ∀ i, 2 * (z.1 * fderivWithin ℝ g B v₀ d i) * fderivWithin ℝ g B v₀ d i =
        2 * z.1 * fderivWithin ℝ g B v₀ d i ^ 2 := fun i => by ring
    simp only [B] at h1 h2
    simp only [h1, h2, ← Finset.mul_sum] at h
    refine h.congr fun t => ?_
    simp only [β, ContinuousLinearMap.comp_apply, hCm, interiorPolarBasis_scalePlace]
    rw [← hpt, interiorScaling_eq_contraction σ t]
    refine congrArg _ (congrArg _ ?_)
    have hD : polarScaleDeriv (n := n) (kB := kOut + 1) (mB := m) (kU := j) (mU := 1) z (1, 0) =
        (1, 0, z.2.2) := by
      simp [polarScaleDeriv]
    rw [hD, interiorPolarMap_apply, mul_one]
  have hAker : interiorSliceFrame (n := n) (j := j) (kOut := kOut) (m := m) 0
      (interiorPolarBasis σ (interiorScalePlace n m σ)) = 0 := by
    rw [interiorPolarBasis_scalePlace, interiorSliceFrame_apply]
    simp [interiorSlice_zero]
  have hlim := tendsto_wedgeValue_cons_radial S PointFactor.degree
    (interiorPolarBasis (n := n) (m := m) σ) (interiorScalePlace n m σ) hbound hβ hAker ha
  rw [wedgeValue_coord_eq_interiorDensity hdeg heta hS hC.generic.1 hR0 hΦc hΦeq] at hlim
  have hfT : Tendsto (fun t => f (straightBulk P x₀ (γ t), straightBoundary P y₀ (γ t)))
      (𝓝[>] 0) (𝓝 (f (straightBulk P x₀ v₀, straightBoundary P y₀ v₀))) :=
    (hf.tendsto _).comp ((continuousOn_straightPoints v₀
      (hC.subset (mem_of_mem_nhds hB))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hγ, hevI.mono fun t ht => ht.1.1⟩))
  have hrhs := (hfT.mul hlim).const_mul (interiorPolarSign n m σ ε)
  rw [interiorFaceWeight, indicator_of_mem hz]
  refine (show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) from ?_)
  convert hrhs.congr' ?_ using 2
  · ring
  filter_upwards [hevI] with t ht
  rw [scaledInteriorCutoff, indicator_of_mem (show v ∈ interiorScaling σ t ⁻¹'
    straightInterior P x₀ y₀ by rw [mem_preimage, hpt]; exact ht), hpt, cutoffCoefficient]
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (V := ConfigurationVector n k m)
    (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)
      (cutoffDifferential g B t (γ t))⟩ :: straightList x₀ y₀ G S (γ t))
    (k * (n + 1) + m * n)
  have hframe := apply_polarScaleFrame (L := interiorPolarMap σ ε) (h := interiorPolar_card σ)
    (s := interiorPolarSign n m σ ε)
    (fun h0 => by simpa [h0] using interiorPolarSign_mul_self (n := n) (m := m) (σ := σ) hε)
    (det_interiorPolarFrame σ ε) z (Ω.compLinearMap (interiorScaling σ t).toLinearMap)
  simp only [AlternatingMap.compLinearMap_apply] at hframe
  have hcomp : wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (β t)⟩ ::
      S.map fun i => (⟨i.degree, (straightValue P x₀ y₀ G (γ t) i).compContinuousLinearMap
        (Cm t)⟩ : HomForm (PolarModel n (kOut + 1) m j 1)))
      (interiorPolarBasis (n := n) (m := m) σ) =
      Ω fun i => interiorScaling σ t (interiorPolarMap σ ε
        (polarScaleDeriv z
          (polarBasis n (kOut + 1) m j 1 (Fin.cast (interiorPolar_card σ) i)))) := by
    have he : (fun i => interiorScaling σ t (interiorPolarMap σ ε (polarScaleDeriv z
        (polarBasis n (kOut + 1) m j 1 (Fin.cast (interiorPolar_card σ) i))))) =
        ⇑(Cm t) ∘ ⇑(interiorPolarBasis (n := n) (m := m) σ) := funext fun i => by
      simp [hCm, interiorPolarBasis, finCongr_apply]
    rw [he, hΩ, ← wedgeValue_map_comp, List.map_cons, List.map_map]
    congr 1
  rw [hcomp]
  have hframe' : Ω (fun i => interiorScaling σ t (interiorPolarMap σ ε
      (polarScaleDeriv z (polarBasis n (kOut + 1) m j 1 (Fin.cast (interiorPolar_card σ) i))))) =
      interiorPolarSign n m σ ε * z.1 ^ (j * (n + 1) + 1 * n) *
        Ω (⇑(interiorScaling σ t) ∘ ⇑(configurationBasis n k m)) := hframe
  rw [hframe', hΩ]
  linear_combination (z.1 ^ (j * (n + 1) + 1 * n) *
    f (straightBulk P x₀ (γ t), straightBoundary P y₀ (γ t)) *
      wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
        (0 : Fin 1) (cutoffDifferential g B t (γ t))⟩ :: straightList x₀ y₀ G S (γ t))
        (⇑(interiorScaling σ t) ∘ ⇑(configurationBasis n k m))) *
    interiorPolarSign_mul_self (n := n) (m := m) (σ := σ) hε

/-- **The limit off the face.** -/
theorem tendsto_scaledInteriorCutoff_zero (hC : IsInteriorClusterChart σ P x₀ y₀ g δ c) {δ' : ℝ}
    (hδ' : δ' < δ)
    (hf : ∀ v ∈ straightRegion P x₀ y₀, f (straightBulk P x₀ v, straightBoundary P y₀ v) ≠ 0 →
      v ∈ ball (straightBase P x₀ y₀) δ')
    {ε : ℝ} {z : PolarModel n (kOut + 1) m j 1}
    (hz : z.2 ∉ interiorFaceDomain σ P x₀ y₀ δ ε) :
    Tendsto (fun t =>
        scaledInteriorCutoff σ P x₀ y₀ G S f g δ t (interiorPolarMap σ ε (polarScale z)))
      (𝓝[>] 0) (𝓝 0) := by
  set v := interiorPolarMap σ ε (polarScale z)
  set v₀ := interiorModelMap σ 0 (z.2.1, 0) with hv₀
  have hpt : ∀ t, interiorScaling σ t v =
      interiorBlowup σ (t * z.1, z.2.1, interiorSlice ε z.2.2) :=
    fun t => interiorScaling_polarMap σ t ε z
  have key : ∀ t, scaledInteriorCutoff σ P x₀ y₀ G S f g δ t v ≠ 0 →
      interiorScaling σ t v ∈ straightInterior P x₀ y₀ ∧
        interiorScaling σ t v ∈ ball (straightBase P x₀ y₀) δ' := fun t h => by
    have hmem : v ∈ interiorScaling σ t ⁻¹' straightInterior P x₀ y₀ := mem_of_indicator_ne_zero h
    rw [scaledInteriorCutoff, indicator_of_mem hmem, cutoffCoefficient] at h
    exact ⟨hmem, hf _ hmem.1.1 (left_ne_zero_of_mul h)⟩
  refine tendsto_const_nhds.congr' ?_
  by_cases hball : v₀ ∈ ball (straightBase P x₀ y₀) δ
  · refine Eventually.of_forall fun t => ?_
    by_contra h
    obtain ⟨hI, -⟩ := key t (Ne.symm h)
    rw [hpt] at hI
    have hB := mem_straightHalfBall hball (interiorModelMap_zero_pos hI.2)
    have he : interiorBlowup σ (0, z.2.1, interiorSlice ε z.2.2) = v₀ :=
      interiorModelMap_zero _ _
    obtain ⟨h1, h2⟩ := mem_straightInterior_of_interiorBlowup σ hC.generic hI
      (he.symm ▸ hC.subset hB) (hC.source v₀ hB) (he.symm ▸ hC.apart v₀ hB)
    exact hz ⟨hball, h1, (interiorRelative_eq_cons ε z.2.2).symm ▸ h2⟩
  · have hlim : Tendsto (fun t => interiorScaling σ t v) (𝓝[>] 0) (𝓝 v₀) := by
      refine (Continuous.tendsto' ?_ 0 v₀ ?_).mono_left nhdsWithin_le_nhds
      · rw [funext fun t => congrArg (· v) (interiorScaling_eq_contraction σ t)]
        simp only [clusterContraction_apply]
        fun_prop
      · rw [hpt, zero_mul]; exact interiorModelMap_zero _ _
    rw [mem_ball, not_lt] at hball
    filter_upwards [((continuous_id.dist continuous_const).tendsto v₀).comp hlim |>.eventually
      (eventually_gt_nhds (hδ'.trans_le hball))] with t ht
    by_contra h
    exact lt_asymm ht (mem_ball.1 (key t (Ne.symm h)).2)

end BVBFV
