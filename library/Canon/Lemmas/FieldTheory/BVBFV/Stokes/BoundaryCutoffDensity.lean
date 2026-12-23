/-
The limit of the differential of a cutoff at a cluster at the boundary, as an integrated density.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.MovingForms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryScalingGeometry
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterDomination
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.RadialWedge

/-!
# The cutoff limit at a cluster at the boundary, in straight coordinates

Near a configuration where a cluster is alone at a point of the boundary, the integral of the
differential of the cutoff of a weight of the cluster against a product of regular factors tends,
as the scale tends to zero, to the integral over outer configurations and relative positions of
the density of the face.  The cluster is scaled by the scale of the cutoff; in coordinates with a
scale the differential of the cutoff only sees the radial vector, which the limit factors kill.

* `BVBFV.tendsto_boundaryCutoff_density`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512

noncomputable section

namespace BVBFV

variable {n k m k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The scale multiplied by `ε`. -/
def scaleMap (ε : ℝ) : PolarModel n kOut (mOut + 1) k' m' →L[ℝ]
    PolarModel n kOut (mOut + 1) k' m' :=
  (ε • ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _)

theorem scaleMap_apply (ε : ℝ) (z : PolarModel n kOut (mOut + 1) k' m') :
    scaleMap ε z = (ε * z.1, z.2) := rfl

/-- The contraction on coordinates with a scale is the blow-up at a multiple of the scale. -/
theorem boundaryScaling_polarScaleDeriv (ε : ℝ) (z w : PolarModel n kOut (mOut + 1) k' m') :
    boundaryScaling σ π ε (boundaryPolarMap σ π (polarScaleDeriv z w)) =
      fderiv ℝ (boundaryBlowup σ π) (scaleMap ε z) (scaleMap ε w) := by
  have h1 := ((boundaryScaling (n := n) σ π ε).comp (boundaryPolarMap σ π)).hasFDerivAt.comp z
    (hasFDerivAt_polarScale z)
  have h2 := ((contDiff_boundaryBlowup (r := 1) σ π).differentiable one_ne_zero
    (scaleMap ε z)).hasFDerivAt.comp z (scaleMap ε).hasFDerivAt
  have he : ⇑((boundaryScaling (n := n) σ π ε).comp (boundaryPolarMap σ π)) ∘ polarScale =
      boundaryBlowup σ π ∘ ⇑(scaleMap ε) :=
    funext fun z => boundaryScaling_polarMap σ π ε z
  rw [he] at h1
  exact DFunLike.congr_fun (h1.unique h2) w

variable {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N} {p₀ : P.N}

/-- **The product of the limit factors against the dual of the radial vector** is the density. -/
theorem exists_radialProduct (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hdeg : (S.map fun j => j.degree).sum + 1 = k * (n + 1) + m * n)
    (hbase : (x₀, y₀) ∈ boundaryLocus P σ π) (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) :
    ∃ Φ : ∀ j : PointFactor n k m P.M P.N, PolarModel n kOut (mOut + 1) k' m' →
        PolarModel n kOut (mOut + 1) k' m' [⋀^Fin j.degree]→L[ℝ] ℝ,
      (∀ j ∈ S, ContinuousOn (Φ j) (boundaryBlowupRegion σ π P x₀ y₀ p₀)) ∧
      (∀ j ∈ S, ∀ x ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀, 0 < x.1 →
        Φ j x = (straightValue P x₀ y₀ G (boundaryBlowup σ π x) j).compContinuousLinearMap
          (fderiv ℝ (boundaryBlowup σ π) x)) ∧
      ∀ z, ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ →
        wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ
            (PolarModel n kOut (mOut + 1) k' m') ℝ (0 : Fin 1)
            (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
              ((polarBasis n kOut (mOut + 1) k' m').coord 0))⟩ ::
          S.map fun j => (⟨j.degree, (Φ j (0, z)).compContinuousLinearMap (scaleMap 0)⟩ :
            HomForm (PolarModel n kOut (mOut + 1) k' m')))
          (polarBasis n kOut (mOut + 1) k' m') = boundaryDensity σ π P x₀ y₀ G S z := by
  classical
  choose Φ hΦc hΦe using fun j (hj : j ∈ S) =>
    exists_boundaryExtension (G := G) heta hbase hp₀ (hS j hj)
  let Φ' : ∀ j : PointFactor n k m P.M P.N, PolarModel n kOut (mOut + 1) k' m' →
      PolarModel n kOut (mOut + 1) k' m' [⋀^Fin j.degree]→L[ℝ] ℝ :=
    fun j => if hj : j ∈ S then Φ j hj else 0
  have hΦ' : ∀ j (hj : j ∈ S), Φ' j = Φ j hj := fun j hj => dif_pos hj
  refine ⟨Φ', fun j hj => hΦ' j hj ▸ hΦc j hj,
    fun j hj x hx ht => by rw [hΦ' j hj]; exact hΦe j hj x hx ht, fun z hz => ?_⟩
  set R := boundaryBlowupRegion σ π P x₀ y₀ p₀
  -- the density is the product of the limit factors on the frame
  have hden : boundaryDensity σ π P x₀ y₀ G S z =
      wedgeValue (S.map fun j => (⟨j.degree, Φ' j (0, z)⟩ :
        HomForm (PolarModel n kOut (mOut + 1) k' m'))) boundaryDensityFrame := by
    have hc := continuousOn_wedgeValue (s := R) S (fun j => j.degree) (fun x j => Φ' j x)
      (fun j hj => hΦ' j hj ▸ hΦc j hj) (fun _ => boundaryDensityFrame)
      continuousOn_const
    have hev := eventually_mem_boundaryBlowupRegion hbase hp₀ hz
    refine ((hc _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).mono_left
        nhdsWithin_le_nhds, hev⟩)).congr' ?_ |>.limUnder_eq
    filter_upwards [hev, self_mem_nhdsWithin] with t htR (htp : 0 < t)
    rw [← wedgeValue_map_comp, List.map_map]
    refine congrArg (fun l => wedgeValue l boundaryDensityFrame)
      (List.map_congr_left fun j hj => ?_)
    show (⟨j.degree, Φ' j (t, z)⟩ : HomForm (PolarModel n kOut (mOut + 1) k' m')) = ⟨j.degree, _⟩
    rw [hΦ' j hj, hΦe j hj _ htR htp]
  set d := (kOut * (n + 1) + (mOut + 1) * n) + (k' * (n + 1) + m' * n) with hd
  have hN : 1 + d = kOut * (n + 1) + (mOut + 1) * n + 1 + (k' * (n + 1) + m' * n) := by omega
  have hsum : degreeSum (S.map fun j => (⟨j.degree, (Φ' j (0, z)).compContinuousLinearMap
      (scaleMap 0)⟩ : HomForm (PolarModel n kOut (mOut + 1) k' m'))) = d := by
    rw [degreeSum_map]
    show (S.map fun j : PointFactor n k m P.M P.N => j.degree).sum = d
    have := boundaryPolar_card (n := n) σ π
    omega
  have hcoord : ∀ i, (polarBasis n kOut (mOut + 1) k' m').coord 0
      (polarBasis n kOut (mOut + 1) k' m' i) = if i = 0 then 1 else 0 := fun i => by
    simp [Basis.coord_apply, Finsupp.single_apply]
  rw [wedgeValue_congr_cast _ hN, wedgeValue_cons_of_kills _ _ hsum _ ?_ fun i hi => ?_]
  rotate_left
  · rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, LinearMap.coe_toContinuousLinearMap',
      comp_apply, hcoord]
    exact if_pos (Fin.ext (by simp))
  · rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, LinearMap.coe_toContinuousLinearMap',
      comp_apply, hcoord]
    exact if_neg fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
  rw [hden, show (S.map fun j => (⟨j.degree, (Φ' j (0, z)).compContinuousLinearMap (scaleMap 0)⟩ :
      HomForm (PolarModel n kOut (mOut + 1) k' m'))) = (S.map fun j => (⟨j.degree, Φ' j (0, z)⟩ :
      HomForm (PolarModel n kOut (mOut + 1) k' m'))).map
        (fun a : HomForm (PolarModel n kOut (mOut + 1) k' m') => a.comp (scaleMap 0)) by
    rw [List.map_map]; rfl, wedgeValue_map_comp]
  refine congrArg _ (funext fun i => ?_)
  have hr : ∀ a : Fin (kOut * (n + 1) + (mOut + 1) * n),
      Fin.cast hN (Fin.natAdd 1 (Fin.castAdd _ a)) = Fin.castAdd _ a.succ := fun a =>
    Fin.ext (by simp; omega)
  have hl : ∀ a : Fin (k' * (n + 1) + m' * n),
      Fin.cast hN (Fin.natAdd 1 (Fin.natAdd (kOut * (n + 1) + (mOut + 1) * n) a)) =
        Fin.natAdd (kOut * (n + 1) + (mOut + 1) * n + 1) a := fun a =>
    Fin.ext (by simp; omega)
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [boundaryDensityFrame, coe_polarBasis, hr, scaleMap_apply]
  · simp [boundaryDensityFrame, coe_polarBasis, hl, scaleMap_apply]

/-- The radius within which contracting the cluster keeps a configuration near the base. -/
theorem exists_collapseRadius (hgen : (x₀, y₀) ∈ boundaryGenericLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₁ δ₂, 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧ δ₁ ≤ δ ∧
      (∀ v ∈ closedBall (straightBase P x₀ y₀) δ₁ ∩ configurationHalfSpace n k m,
        v ∈ straightRegion P x₀ y₀ ∧
        straightSign P x₀ y₀ v = straightSign P x₀ y₀ (straightBase P x₀ y₀) ∧
        IsApart P x₀ y₀ v) ∧
      ∀ v ∈ configurationHalfSpace n k m, v ∈ ball (straightBase P x₀ y₀) δ₂ →
        v ∈ closedBall (straightBase P x₀ y₀) δ₁ ∩ configurationHalfSpace n k m ∧
        boundaryScaling σ π 0 v ∈
          closedBall (straightBase P x₀ y₀) δ₁ ∩ configurationHalfSpace n k m ∧
        boundaryParam P p₀ (horizontalPart ((boundaryScaling σ π 0 v).1 (σ (Sum.inl 0)))) ∈
          (extChartAt (𝓡 n) p₀).source := by
  set base := straightBase P x₀ y₀
  set S₀ := boundaryScaling (n := n) σ π 0
  obtain ⟨δ₁, hδ₁, hδ₁δ, hnb⟩ := exists_straightNeighbourhood x₀ y₀ hδ
  have hfoot : ∀ᶠ v in 𝓝 base, boundaryParam P p₀ (horizontalPart (v.1 (σ (Sum.inl 0)))) ∈
      (extChartAt (𝓡 n) p₀).source := by
    have he : horizontalPart (base.1 (σ (Sum.inl 0))) = boundaryCoord P p₀ p₀ := by
      simp only [base, straightBase, boundaryCoord, hp₀]
    have hcont : Continuous fun v : ConfigurationVector n k m =>
        horizontalPart (v.1 (σ (Sum.inl 0))) := by
      simpa only [horizontalProj_eq_horizontalPart, Function.comp_def] using
        (horizontalProj n).continuous.comp
          ((continuous_apply (σ (Sum.inl 0))).comp continuous_fst)
    refine ((contMDiffAt_boundaryParam (he ▸ boundaryCoord_mem_range
      (mem_extChartAt_source _))).continuousAt.comp (f := fun v : ConfigurationVector n k m =>
        horizontalPart (v.1 (σ (Sum.inl 0)))) hcont.continuousAt).eventually
      ((isOpen_extChartAt_source p₀).eventually_mem ?_)
    show boundaryParam P p₀ (horizontalPart (base.1 (σ (Sum.inl 0)))) ∈ _
    rw [he, boundaryParam_boundaryCoord (mem_extChartAt_source _)]
    exact mem_extChartAt_source _
  obtain ⟨δ₃, hδ₃, hfoot⟩ := Metric.eventually_nhds_iff.1 hfoot
  set δ₂ := min δ₁ δ₃ / (‖S₀‖ + 1)
  have hδ₂ : 0 < δ₂ := by positivity
  have hle : δ₂ ≤ δ₁ := (div_le_self (lt_min hδ₁ hδ₃).le
    (le_add_of_nonneg_left (norm_nonneg _))).trans (min_le_left _ _)
  refine ⟨δ₁, δ₂, hδ₂, hle, hδ₁δ, fun v hv => ⟨(hnb v hv).1, (hnb v hv).2.1, (hnb v hv).2.2.2⟩,
    fun v hv hball => ?_⟩
  rw [mem_ball, dist_eq_norm] at hball
  have h1 : ‖S₀ v - base‖ < min δ₁ δ₃ := by
    rw [show S₀ v - base = S₀ (v - base) by
      rw [map_sub]; exact congrArg _ (boundaryScaling_straightBase σ π hgen.1 0).symm]
    refine ((S₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))).trans_lt ?_
    exact (mul_lt_mul_of_pos_left hball (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity : (‖S₀‖ + 1) ≠ 0))
  exact ⟨⟨mem_closedBall_iff_norm.2 (hball.le.trans hle), hv⟩,
    ⟨mem_closedBall_iff_norm.2 (h1.le.trans (min_le_left _ _)),
      boundaryScaling_mem_halfSpace σ π hv le_rfl⟩,
    hfoot (by rw [dist_eq_norm]; exact h1.trans_le (min_le_right _ _))⟩

variable {r : ℕ} {g : ConfigurationVector n k m → Fin r → ℝ} {δ δ₁ δ₂ : ℝ}

/-- The differential of a map vanishing on the locus vanishes along the locus. -/
theorem fderivWithin_boundaryScaling_eq_zero
    (hg : ContDiffOn ℝ 2 g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m))
    (hg0 : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
      (boundaryModelCoordinates σ π v).2 = 0 → g v = 0)
    (hδ₂ : ∀ v ∈ configurationHalfSpace n k m, v ∈ ball (straightBase P x₀ y₀) δ₂ →
      boundaryScaling σ π 0 v ∈ closedBall (straightBase P x₀ y₀) δ)
    {v : ConfigurationVector n k m} (hv : v ∈ straightInterior P x₀ y₀)
    (hball : v ∈ ball (straightBase P x₀ y₀) δ₂) (ξ : ConfigurationVector n k m) :
    fderivWithin ℝ g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m)
      (boundaryScaling σ π 0 v) (boundaryScaling σ π 0 ξ) = 0 := by
  have hH := fun {u : ConfigurationVector n k m} (hu : u ∈ straightInterior P x₀ y₀) =>
    straightRegion_subset_halfSpace hu.1.1
  refine fderivWithin_apply_eq_zero_of_eventually ((hg.differentiableOn two_ne_zero) _
    ⟨hδ₂ v (hH hv) hball, boundaryScaling_mem_halfSpace σ π (hH hv) le_rfl⟩) ?_
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), v + s • ξ ∈
      straightInterior P x₀ y₀ ∩ ball (straightBase P x₀ y₀) δ₂ :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) v
      (by simp)).eventually
        ((isOpen_straightInterior.inter isOpen_ball).eventually_mem ⟨hv, hball⟩)
  filter_upwards [hev] with s hs
  rw [← map_smul, ← map_add]
  have hmem : boundaryScaling σ π 0 (v + s • ξ) ∈ closedBall (straightBase P x₀ y₀) δ ∩
      configurationHalfSpace n k m :=
    ⟨hδ₂ _ (hH hs.1) hs.2, boundaryScaling_mem_halfSpace σ π (hH hs.1) le_rfl⟩
  refine ⟨hmem, hg0 _ hmem ?_⟩
  rw [boundaryModelCoordinates_scaling, zero_smul]

variable (P x₀ y₀ G S) in
/-- The differential of the cutoff at scale `ε` times the factors at a configuration contracted by
`ε`, on the contracted standard frame. -/
def boundaryCutoffProduct (g : ConfigurationVector n k m → Fin r → ℝ) (δ ε : ℝ)
    (v : ConfigurationVector n k m) : ℝ :=
  wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
      (0 : Fin 1) (cutoffDifferential g
        (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m) ε
        (boundaryScaling σ π ε v))⟩ :: straightList x₀ y₀ G S (boundaryScaling σ π ε v))
    (⇑(boundaryScaling σ π ε) ∘ ⇑(configurationBasis n k m))

/-- **The contracted products are dominated** near the base by one integrable function. -/
theorem exists_boundaryCutoff_bound (heta : IsSmoothOnTwoPoints P G.eta)
    (hS : ∀ j ∈ S, j.IsRegular) (hgen : (x₀, y₀) ∈ boundaryGenericLocus P σ π)
    (hδ : 0 < δ) (hδ₁ : δ₁ ≤ δ) {c : ℝ} (hc : 0 < c)
    (hg : ContDiffOn ℝ 2 g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m))
    (hg0 : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
      (boundaryModelCoordinates σ π v).2 = 0 → g v = 0)
    (hgc : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
      c * ‖(boundaryModelCoordinates σ π v).2‖ ≤ ‖g v‖)
    (hK : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ₁ ∩ configurationHalfSpace n k m,
      v ∈ straightRegion P x₀ y₀ ∧ IsApart P x₀ y₀ v)
    (hδ₂ : ∀ v ∈ configurationHalfSpace n k m, v ∈ ball (straightBase P x₀ y₀) δ₂ →
      v ∈ closedBall (straightBase P x₀ y₀) δ₁ ∧
      boundaryScaling σ π 0 v ∈ closedBall (straightBase P x₀ y₀) δ) :
    ∃ D : ConfigurationVector n k m → ℝ, Integrable D ∧ (∀ v, 0 ≤ D v) ∧
      ∀ ε, 0 < ε → ε ≤ 1 → ∀ v, boundaryScaling σ π ε v ∈ straightInterior P x₀ y₀ →
        boundaryScaling σ π ε v ∈ ball (straightBase P x₀ y₀) δ₂ →
        |boundaryCutoffProduct σ π P G S x₀ y₀ g δ ε v| ≤ D v := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  set base := straightBase P x₀ y₀
  set B := closedBall base δ ∩ configurationHalfSpace n k m
  set W₁ := boundaryModelMap (n := n) σ π 1
  set Co := boundaryModelCoordinates (n := n) σ π
  set Rb := ‖W₁‖ * max (‖Co‖ * (‖base‖ + δ)) (2 / c)
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cutoffDifferential_contraction_bound
    (S₀ := boundaryScaling (n := n) σ π 0) (convex_halfBall base δ) (isCompact_halfBall base δ)
    (nonempty_interior_halfBall
      (straightRegion_subset_halfSpace (straightBase_mem_region P x₀ y₀)) hδ) hg Rb
  obtain ⟨gd, hgd, hdom⟩ := exists_boundaryScaling_bound (G := G) (S := S) heta hgen
    (isCompact_halfBall base δ₁) (fun v hv => (hK v hv).1) (fun v hv => (hK v hv).2) hS
  set D := (closedBall (0 : ConfigurationVector n k m) Rb).indicator fun v => Kc * |gd v|
  have hD0 : ∀ v, 0 ≤ D v := fun v => indicator_nonneg (fun _ _ => by positivity) v
  have hgi : IntegrableOn (fun v => Kc * |gd v|) (closedBall 0 Rb) :=
    ((hgd _ isBounded_closedBall).abs).const_mul Kc
  refine ⟨D, hgi.integrable_indicator measurableSet_closedBall, hD0,
    fun ε hε hε1 v' hvA hball => ?_⟩
  set v := boundaryScaling σ π ε v' with hv'
  have hH := straightRegion_subset_halfSpace hvA.1.1
  obtain ⟨hv₁, hv₀⟩ := hδ₂ v hH hball
  have hvB : v ∈ B := ⟨closedBall_subset_closedBall hδ₁ hv₁, hH⟩
  rw [boundaryCutoffProduct, ← hv']
  by_cases h2 : 2 < (∑ i, g v i ^ 2) / ε ^ 2
  · rw [wedgeValue_eq_zero_of_mem (q := 1) (by
      rw [cutoffDifferential_eq_zero h2,
        show ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
          (0 : Fin 1) (0 : ConfigurationVector n k m →L[ℝ] ℝ) = 0 by ext; simp]
      exact List.mem_cons_self ..), abs_zero]
    exact hD0 v'
  have hgle : ‖g v‖ ≤ 2 * ε := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have h3 := Finset.single_le_sum (f := fun i => g v i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 (not_lt.1 h2)
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ε]) (by positivity)
  have hco : Co v = ((Co v').1, ε • (Co v').2) := boundaryModelCoordinates_scaling σ π ε v'
  have hrel : ‖(Co v').2‖ ≤ 2 / c := by
    rw [le_div_iff₀ hc]
    have h5 : c * ‖(Co v).2‖ ≤ 2 * ε := (hgc v hvB).trans hgle
    rw [hco, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at h5
    nlinarith
  have hout : ‖(Co v').1‖ ≤ ‖Co‖ * (‖base‖ + δ) := by
    have h6 : ‖(Co v).1‖ ≤ ‖Co‖ * (‖base‖ + δ) := by
      refine (norm_fst_le _).trans ((Co.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      calc ‖v‖ ≤ ‖base‖ + ‖v - base‖ := norm_le_insert' _ _
        _ ≤ ‖base‖ + δ := add_le_add le_rfl (mem_closedBall_iff_norm.1 hvB.1)
    rwa [hco] at h6
  have hv'R : ‖v'‖ ≤ Rb := by
    rw [← boundaryModelMap_coordinates σ π v']
    refine (W₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Prod.norm_def]
    exact max_le (hout.trans (le_max_left _ _)) (hrel.trans (le_max_right _ _))
  simp only [D, indicator_of_mem (mem_closedBall_zero_iff.2 hv'R)]
  have hS₀v : boundaryScaling σ π 0 v = boundaryScaling σ π 0 v' := by
    rw [hv', boundaryScaling_eq_contraction σ π ε,
      apply_clusterContraction (boundaryScaling_zero_idem σ π)]
  refine (hdom ε hε hε1 v' ⟨hv₁, hH⟩ hvA _ Kc hKc0 fun ξ => ?_).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hKc0)
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, hv',
    boundaryScaling_eq_contraction σ π ε]
  exact hKc ε hε v' hv'R (boundaryScaling_eq_contraction σ π ε ▸ hvB)
    (hS₀v ▸ ⟨hv₀, boundaryScaling_mem_halfSpace σ π hH le_rfl⟩)
    (fun η => hS₀v ▸ fderivWithin_boundaryScaling_eq_zero σ π hg hg0
      (fun u hu hu' => (hδ₂ u hu hu').2) hvA hball η) ξ

variable (P x₀ y₀) in
/-- The square of the derivative of a map along the radial vector at the point of collapse. -/
def radialSquare (g : ConfigurationVector n k m → Fin r → ℝ) (δ : ℝ)
    (z : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') : ℝ :=
  ∑ i, fderivWithin ℝ g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m)
    (boundaryBlowup σ π (0, z)) (boundaryPolarMap σ π (1, (0, z.2))) i ^ 2

/-- A point with a scale differs from its contraction by a multiple of the radial vector. -/
theorem boundaryPolarMap_sub_scaling (z : PolarModel n kOut (mOut + 1) k' m') :
    boundaryPolarMap σ π (polarScale z) -
        boundaryScaling σ π 0 (boundaryPolarMap σ π (polarScale z)) =
      z.1 • boundaryPolarMap σ π (1, (0, z.2.2)) := by
  rw [boundaryScaling_polarMap, zero_mul]
  simp only [boundaryPolarMap_apply, polarScale, boundaryBlowup]
  rw [boundaryModelMap_eq_one σ π 0, zero_smul, ← map_sub, ← map_smul]
  congr 1
  simp

/-- Configurations with a small scale are near the point of collapse. -/
theorem eventually_boundaryBlowup_mem {p₀ : P.N} (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {z : PolarModel n kOut (mOut + 1) k' m'} (hr : 0 < z.1)
    (hzR : ((0 : ℝ), z.2) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀)
    {U : Set (ConfigurationVector n k m)} (hU : IsOpen U)
    (h0 : boundaryBlowup σ π (0, z.2) ∈ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), scaleMap ε z ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ ∧
      boundaryScaling σ π ε (boundaryPolarMap σ π (polarScale z)) ∈
        straightInterior P x₀ y₀ ∩ U := by
  have hscale : Tendsto (fun ε : ℝ => ε * z.1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0
      (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => mul_pos hε hr⟩
  have hU' : ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryBlowup σ π (t, z.2) ∈ U :=
    ((((contDiff_boundaryBlowup (r := 1) σ π).continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds).eventually (hU.eventually_mem h0)
  filter_upwards [hscale.eventually
    ((eventually_mem_boundaryBlowupRegion hbase hp₀ hzR).and hU'), self_mem_nhdsWithin]
    with ε ⟨h, h'⟩ (hε : 0 < ε)
  rw [boundaryScaling_polarMap]
  exact ⟨h, h.2.2.2.2 (mul_pos hε hr), h'⟩

variable (hbase : (x₀, y₀) ∈ boundaryLocus P σ π) (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))
  (hδ : 0 < δ) (hδ₂δ : δ₂ ≤ δ)
  (hg : ContDiffOn ℝ 2 g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m))
  (hg0 : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
    (boundaryModelCoordinates σ π v).2 = 0 → g v = 0)
  {z : PolarModel n kOut (mOut + 1) k' m'} (hr : 0 < z.1)
  (hzR : ((0 : ℝ), z.2) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀)
  (hz₀ : boundaryBlowup σ π (0, z.2) ∈ ball (straightBase P x₀ y₀) δ₂)

include hbase hp₀ hδ₂δ hg hg0 hr hzR hz₀

/-- Along a contraction the map grows at the rate of its radial derivative. -/
theorem tendsto_radial_growth :
    Tendsto (fun ε => ε⁻¹ • g (boundaryScaling σ π ε (boundaryPolarMap σ π (polarScale z))))
      (𝓝[>] 0) (𝓝 (z.1 • fderivWithin ℝ g
        (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m)
        (boundaryBlowup σ π (0, z.2)) (boundaryPolarMap σ π (1, (0, z.2.2))))) := by
  set v' := boundaryPolarMap σ π (polarScale z)
  have hv₀ : boundaryScaling σ π 0 v' = boundaryBlowup σ π (0, z.2) := by
    rw [boundaryScaling_polarMap, zero_mul]
  have hv₀B : boundaryScaling σ π 0 v' ∈
      closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m := hv₀ ▸
    ⟨closedBall_subset_closedBall hδ₂δ (ball_subset_closedBall hz₀),
      straightRegion_subset_halfSpace hzR.2.2.2.1⟩
  have h := tendsto_contraction_smul ((hg.differentiableOn two_ne_zero) _ hv₀B)
    (hg0 _ hv₀B (by rw [boundaryModelCoordinates_scaling, zero_smul]))
    ((eventually_boundaryBlowup_mem σ π hbase hp₀ hr hzR isOpen_ball hz₀).mono fun ε h =>
      boundaryScaling_eq_contraction σ π ε ▸
        ⟨closedBall_subset_closedBall hδ₂δ (ball_subset_closedBall h.2.2),
          straightRegion_subset_halfSpace h.2.1.1.1⟩)
  rw [boundaryPolarMap_sub_scaling, map_smul, hv₀] at h
  exact h.congr fun ε => by rw [boundaryScaling_eq_contraction σ π ε]

/-- The radial derivative of a map bounded below by the size of the cluster is not zero. -/
theorem radialSquare_pos {c : ℝ} (hc : 0 < c)
    (hgc : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
      c * ‖(boundaryModelCoordinates σ π v).2‖ ≤ ‖g v‖) :
    0 < radialSquare σ π P x₀ y₀ g δ z.2 := by
  set v' := boundaryPolarMap σ π (polarScale z)
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * z.1 ≤ ‖ε⁻¹ • g (boundaryScaling σ π ε v')‖ := by
    filter_upwards [eventually_boundaryBlowup_mem σ π hbase hp₀ hr hzR isOpen_ball hz₀,
      self_mem_nhdsWithin] with ε h (hε : 0 < ε)
    have h3 := hgc _ ⟨closedBall_subset_closedBall hδ₂δ (ball_subset_closedBall h.2.2),
      straightRegion_subset_halfSpace h.2.1.1.1⟩
    rw [boundaryModelCoordinates_scaling, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at h3
    have h4 : z.1 ≤ ‖(boundaryModelCoordinates σ π v').2‖ := by
      simp only [v', boundaryPolarMap_apply, boundaryModelCoordinates_modelMap, polarScale]
      exact le_trans (by simp [le_abs_self]) (norm_fst_le _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε), le_inv_mul_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_pos hc hε).le]
  have hγ := ge_of_tendsto (tendsto_radial_growth σ π hbase hp₀ hδ₂δ hg hg0 hr hzR hz₀).norm hle
  refine (Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h => ?_
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm
  rw [show fderivWithin ℝ g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m)
      (boundaryBlowup σ π (0, z.2)) (boundaryPolarMap σ π (1, (0, z.2.2))) = 0 from
    funext fun i => pow_eq_zero_iff two_ne_zero |>.1 (h5 i (Finset.mem_univ i)), smul_zero,
    norm_zero] at hγ
  nlinarith [mul_pos hc hr]

include hδ in
/-- **The limit of a contracted product in coordinates with a scale.** -/
theorem tendsto_boundaryCutoffProduct (heta : IsSmoothOnTwoPoints P G.eta)
    (hS : ∀ j ∈ S, j.IsRegular)
    (hdeg : (S.map fun j => j.degree).sum + 1 = k * (n + 1) + m * n)
    (hδ₂ : ∀ v ∈ configurationHalfSpace n k m, v ∈ ball (straightBase P x₀ y₀) δ₂ →
      boundaryScaling σ π 0 v ∈ closedBall (straightBase P x₀ y₀) δ) :
    Tendsto (fun ε => z.1 ^ (k' * (n + 1) + m' * n) *
        boundaryCutoffProduct σ π P G S x₀ y₀ g δ ε (boundaryPolarMap σ π (polarScale z)))
      (𝓝[>] 0) (𝓝 (signValue (sortingSign (boundaryClusterOrder (n := n) σ π)) *
        (cutoffSlope (z.1 ^ 2 * radialSquare σ π P x₀ y₀ g δ z.2) *
          (2 * z.1 * radialSquare σ π P x₀ y₀ g δ z.2) *
            boundaryDensity σ π P x₀ y₀ G S z.2))) := by
  set base := straightBase P x₀ y₀
  set B := closedBall base δ ∩ configurationHalfSpace n k m
  set L := boundaryPolarMap (n := n) σ π
  set v' := L (polarScale z) with hv'def
  set SS := signValue (sortingSign (boundaryClusterOrder (n := n) σ π))
  have hSS : SS ≠ 0 := fun h => by
    simpa [SS, h] using signValue_mul_self (sortingSign (boundaryClusterOrder (n := n) σ π))
  obtain ⟨Φ, hΦc, hΦe, hΦd⟩ := exists_radialProduct σ π (G := G) heta hS hdeg hbase hp₀
  have hTv : ∀ ε, boundaryScaling σ π ε v' = boundaryBlowup σ π (scaleMap ε z) := fun ε =>
    boundaryScaling_polarMap σ π ε z
  have hv₀ : boundaryScaling σ π 0 v' = boundaryBlowup σ π (0, z.2) := by
    rw [boundaryScaling_polarMap, zero_mul]
  have hev := eventually_boundaryBlowup_mem σ π hbase hp₀ hr hzR isOpen_ball hz₀
  have hconv : Convex ℝ B := convex_halfBall base δ
  have hint : (interior B).Nonempty :=
    nonempty_interior_halfBall
      (straightRegion_subset_halfSpace (straightBase_mem_region P x₀ y₀)) hδ
  have hv₀B : boundaryScaling σ π 0 v' ∈ B := hv₀ ▸
    ⟨closedBall_subset_closedBall hδ₂δ (ball_subset_closedBall hz₀),
      straightRegion_subset_halfSpace hzR.2.2.2.1⟩
  have hevB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), clusterContraction (boundaryScaling σ π 0) ε v' ∈ B :=
    hev.mono fun ε h => boundaryScaling_eq_contraction σ π ε ▸
      ⟨closedBall_subset_closedBall hδ₂δ (ball_subset_closedBall h.2.2),
        straightRegion_subset_halfSpace h.2.1.1.1⟩
  let C : ℝ → PolarModel n kOut (mOut + 1) k' m' →L[ℝ] ConfigurationVector n k m := fun ε =>
    ((boundaryScaling σ π ε).comp L).comp (polarScaleDeriv z)
  let β : ℝ → PolarModel n kOut (mOut + 1) k' m' →L[ℝ] ℝ := fun ε =>
    (cutoffDifferential g B ε (boundaryScaling σ π ε v')).comp (C ε)
  let a : ℝ → ∀ j : PointFactor n k m P.M P.N,
      PolarModel n kOut (mOut + 1) k' m' [⋀^Fin j.degree]→L[ℝ] ℝ := fun ε j =>
    (straightValue P x₀ y₀ G (boundaryScaling σ π ε v') j).compContinuousLinearMap (C ε)
  -- change to the frame of scale, outer coordinates and relative positions
  have hwedge : ∀ ε, z.1 ^ (k' * (n + 1) + m' * n) *
      boundaryCutoffProduct σ π P G S x₀ y₀ g δ ε v' = SS * wedgeValue
        (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (PolarModel n kOut (mOut + 1) k' m') ℝ
          (0 : Fin 1) (β ε)⟩ :: S.map fun j =>
            (⟨j.degree, a ε j⟩ : HomForm (PolarModel n kOut (mOut + 1) k' m')))
        (polarBasis n kOut (mOut + 1) k' m') := fun ε => by
    obtain ⟨ζ, hζ⟩ := exists_alternatingMap_eq_wedgeValue (⟨1,
      ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)
        (cutoffDifferential g B ε (boundaryScaling σ π ε v'))⟩ ::
      straightList x₀ y₀ G S (boundaryScaling σ π ε v')) (k * (n + 1) + m * n)
    have h := apply_polarScaleFrame hSS (det_boundaryPolarFrame σ π) z
      (ζ.compLinearMap (boundaryScaling σ π ε).toLinearMap)
    simp only [AlternatingMap.compLinearMap_apply, ContinuousLinearMap.coe_coe, hζ] at h
    have h' : wedgeValue
        (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ (PolarModel n kOut (mOut + 1) k' m') ℝ
          (0 : Fin 1) (β ε)⟩ :: S.map fun j =>
            (⟨j.degree, a ε j⟩ : HomForm (PolarModel n kOut (mOut + 1) k' m')))
        (polarBasis n kOut (mOut + 1) k' m') =
      SS * z.1 ^ (k' * (n + 1) + m' * n) *
        boundaryCutoffProduct σ π P G S x₀ y₀ g δ ε v' := by
      refine Eq.trans ?_ h
      refine Eq.trans ?_ (congrArg _ (rfl : ⇑(C ε) ∘ (⇑(polarBasis n kOut (mOut + 1) k' m') ∘
        Fin.cast (boundaryPolar_card σ π)) = _))
      rw [← wedgeValue_map_comp, ← wedgeValue_congr_cast, List.map_cons, List.map_map]
      rfl
    rw [h', ← mul_assoc, ← mul_assoc, signValue_mul_self, one_mul]
  have hrad : L (polarScaleDeriv z (polarBasis n kOut (mOut + 1) k' m' 0)) =
      L (1, (0, z.2.2)) := by
    rw [coe_polarBasis, show (0 : Fin (kOut * (n + 1) + (mOut + 1) * n + 1 +
      (k' * (n + 1) + m' * n))) = Fin.castAdd _ 0 from Fin.ext rfl, Fin.append_left,
      Fin.cons_zero]
    simp [polarScaleDeriv]
  have hS₀e : boundaryScaling σ π 0 (L (1, (0, z.2.2))) = 0 := by
    rw [boundaryPolarMap_apply, boundaryScaling, ContinuousLinearMap.comp_apply,
      boundaryModelCoordinates_modelMap, boundaryModelMap_eq_one, zero_smul]
    exact map_zero _
  have hβ : Tendsto (fun ε => β ε (polarBasis n kOut (mOut + 1) k' m' 0)) (𝓝[>] 0)
      (𝓝 (cutoffSlope (z.1 ^ 2 * radialSquare σ π P x₀ y₀ g δ z.2) *
        (2 * z.1 * radialSquare σ π P x₀ y₀ g δ z.2))) := by
    have hlim := tendsto_cutoffDifferential_contraction hconv hint hg hv₀B
      (hg0 _ hv₀B (by rw [boundaryModelCoordinates_scaling, zero_smul])) hS₀e hevB
    rw [boundaryPolarMap_sub_scaling, map_smul, hv₀] at hlim
    simp only [Pi.smul_apply, smul_eq_mul] at hlim
    set γ := fderivWithin ℝ g B (boundaryBlowup σ π (0, z.2)) (L (1, (0, z.2.2)))
    rw [show (∑ i, (z.1 * γ i) ^ 2) = z.1 ^ 2 * radialSquare σ π P x₀ y₀ g δ z.2 by
        rw [radialSquare, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
      show (∑ i, 2 * (z.1 * γ i) * γ i) = 2 * z.1 * radialSquare σ π P x₀ y₀ g δ z.2 by
        rw [radialSquare, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring] at hlim
    refine hlim.congr fun ε => ?_
    simp only [β, C, ContinuousLinearMap.comp_apply, hrad, boundaryScaling_eq_contraction σ π ε]
  obtain ⟨K, hK0, hK⟩ := exists_cutoffDifferential_contraction_bound
    (S₀ := boundaryScaling (n := n) σ π 0) hconv (isCompact_halfBall base δ) hint hg ‖v'‖
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, |β ε (polarBasis n kOut (mOut + 1) k' m' i)| ≤
      K * ∑ i, ‖L (polarScaleDeriv z (polarBasis n kOut (mOut + 1) k' m' i))‖ := by
    filter_upwards [hev, hevB, self_mem_nhdsWithin] with ε h hB (hε : 0 < ε) i
    simp only [β, C, ContinuousLinearMap.comp_apply, boundaryScaling_eq_contraction σ π ε]
    have hS₀v : boundaryScaling σ π 0 (boundaryScaling σ π ε v') = boundaryScaling σ π 0 v' := by
      rw [boundaryScaling_eq_contraction σ π ε, apply_clusterContraction (boundaryScaling_zero_idem σ π)]
    refine (hK ε hε v' le_rfl hB hv₀B
      (fun η => hS₀v ▸ fderivWithin_boundaryScaling_eq_zero σ π hg hg0 hδ₂ h.2.1 h.2.2 η)
      _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact Finset.single_le_sum (f := fun i =>
      ‖L (polarScaleDeriv z (polarBasis n kOut (mOut + 1) k' m' i))‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have hx : Tendsto (fun ε => scaleMap ε z) (𝓝[>] 0)
      (𝓝[boundaryBlowupRegion σ π P x₀ y₀ p₀] ((0 : ℝ), z.2)) :=
    tendsto_nhdsWithin_iff.2 ⟨(((continuous_id.mul continuous_const).prodMk
      continuous_const).tendsto' (0 : ℝ) _ (by simp)).mono_left nhdsWithin_le_nhds,
      hev.mono fun ε h => h.1⟩
  have ha : ∀ j ∈ S, Tendsto (fun ε => a ε j) (𝓝[>] 0)
      (𝓝 ((Φ j (0, z.2)).compContinuousLinearMap (scaleMap 0))) := fun j hj => by
    have hA : Continuous fun ε : ℝ =>
        (scaleMap ε : PolarModel n kOut (mOut + 1) k' m' →L[ℝ] _) :=
      (continuous_const.add (continuous_id.smul continuous_const)).congr fun ε =>
        show scaleMap 0 + ε • (scaleMap 1 - scaleMap 0) = scaleMap ε from
          ContinuousLinearMap.ext fun w => by refine Prod.ext ?_ ?_ <;> simp [scaleMap_apply]
    have h1 : Tendsto (fun ε => (Φ j (scaleMap ε z)).compContinuousLinearMap (scaleMap ε))
        (𝓝[>] 0) (𝓝 ((Φ j (0, z.2)).compContinuousLinearMap (scaleMap 0))) :=
      tendsto_compContinuousLinearMap (((hΦc j hj) _ hzR).tendsto.comp hx)
        ((hA.tendsto 0).mono_left nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with ε h (hε : 0 < ε)
    refine ContinuousAlternatingMap.ext fun w => ?_
    simp only [a, hΦe j hj _ h.1 (mul_pos hε hr), hTv,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun i => ?_)
    exact (boundaryScaling_polarScaleDeriv σ π ε z (w i)).symm
  have hkill : scaleMap 0 (polarBasis n kOut (mOut + 1) k' m' 0) = 0 := by
    rw [coe_polarBasis, show (0 : Fin (kOut * (n + 1) + (mOut + 1) * n + 1 +
      (k' * (n + 1) + m' * n))) = Fin.castAdd _ 0 from Fin.ext rfl, Fin.append_left,
      Fin.cons_zero]
    simp [scaleMap_apply]
  have hwlim := tendsto_wedgeValue_cons_radial S (fun j => j.degree)
    (polarBasis n kOut (mOut + 1) k' m') 0 hbound hβ hkill ha
  rw [hΦd _ hzR] at hwlim
  exact (hwlim.const_mul SS).congr fun ε => (hwedge ε).symm

omit hbase hp₀ hδ₂δ hg hg0 hr hzR hz₀

/-- **The cutoff limit at a cluster at the boundary, in straight coordinates.** -/
theorem tendsto_boundaryCutoff_density (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hdeg : (S.map fun j => j.degree).sum + 1 = k * (n + 1) + m * n)
    {Q : PointFunction k m P.M P.N} (hQ : Q.IsSmooth (n := n))
    (hgen : (x₀, y₀) ∈ boundaryGenericLocus P σ π) (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {r : ℕ} {g : ConfigurationVector n k m → Fin r → ℝ}
    (hg : ContDiffOn ℝ 2 g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m))
    (hQg : ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
      Q.eval P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) = ∑ i, g v i ^ 2 ∧
      ((boundaryModelCoordinates σ π v).2 = 0 → g v = 0) ∧
      c * ‖(boundaryModelCoordinates σ π v).2‖ ≤ ‖g v‖) :
    ∃ U : Set ((Fin k → P.M) × (Fin m → P.N)), IsOpen U ∧ (x₀, y₀) ∈ U ∧
      (∀ x y, (x, y) ∈ U → IsInCharts (n := n) x₀ y₀ x y ∧
        ∀ b, P.incl (y b) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) ∧
      (∀ v ∈ straightRegion P x₀ y₀, (straightBulk P x₀ v, straightBoundary P y₀ v) ∈ U →
        straightSign P x₀ y₀ v = straightSign P x₀ y₀ (straightBase P x₀ y₀)) ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f → tsupport f ⊆ U →
        let F := fun z : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m' =>
          f (boundaryCollapse P σ π (straightBulk P (outerBulk P x₀ σ) z.1)
            (straightBoundary P (outerBoundary π P y₀ p₀) z.1)) *
            boundaryDensity σ π P x₀ y₀ G S z
        let Z := straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) ×ˢ
          relativeDomain (n := n) (k' := k') m'
        IntegrableOn F Z ∧
        Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w) (𝓝[>] 0)
          (𝓝 ((straightSign P x₀ y₀ (straightBase P x₀ y₀) *
            signValue (sortingSign (boundaryClusterOrder (n := n) σ π)) *
              ∫ z in Z, F z : ℝ) : ℂ)) := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  have hbase := hgen.1
  set base := straightBase P x₀ y₀ with hbdef
  set B := closedBall base δ ∩ configurationHalfSpace n k m
  set κ := straightSign P x₀ y₀ base
  set SS := signValue (sortingSign (boundaryClusterOrder (n := n) σ π))
  set L := boundaryPolarMap (n := n) σ π
  obtain ⟨δ₁, δ₂, hδ₂, hδ₂₁, hδ₁δ, hnb, hrad⟩ := exists_collapseRadius σ π hgen hp₀ hδ
  have hδ₂δ := hδ₂₁.trans hδ₁δ
  have hS₀B : ∀ v ∈ configurationHalfSpace n k m, v ∈ ball base δ₂ →
      boundaryScaling σ π 0 v ∈ closedBall base δ := fun v hv hv' =>
    closedBall_subset_closedBall hδ₁δ (hrad v hv hv').2.1.1
  obtain ⟨U, hUo, hU0, hUc, hUball⟩ := exists_chartNeighbourhood x₀ y₀ hδ₂
  have hH := fun {v : ConfigurationVector n k m} (hv : v ∈ straightRegion P x₀ y₀) =>
    straightRegion_subset_halfSpace hv
  refine ⟨U, hUo, hU0, hUc,
    fun v hv hU => (hnb v (hrad v (hH hv) (hUball v hv hU)).1).2.1, fun f hf hfU => ?_⟩
  intro F Z
  let pts : ConfigurationVector n k m → (Fin k → P.M) × (Fin m → P.N) := fun v =>
    (straightBulk P x₀ v, straightBoundary P y₀ v)
  have hsupp : ∀ z, f z ≠ 0 → z ∈ U := fun z hz => hfU (subset_tsupport f hz)
  have hfv : ∀ v ∈ straightRegion P x₀ y₀, f (pts v) ≠ 0 → v ∈ ball base δ₂ :=
    fun v hv h => hUball v hv (hsupp _ h)
  obtain ⟨Mf, hMf⟩ := (isCompact_range hf).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨D₀, hD₀i, hD₀, hdom⟩ := exists_boundaryCutoff_bound σ π (G := G) (S := S) heta hS hgen
    hδ hδ₁δ hc hg (fun v hv => (hQg v hv).2.1) (fun v hv => (hQg v hv).2.2)
    (fun v hv => ⟨(hnb v hv).1, (hnb v hv).2.2⟩)
    (fun v hv hv' => ⟨(hrad v hv hv').1.1, hS₀B v hv hv'⟩)
  let A := straightInterior P x₀ y₀
  have hAm : MeasurableSet A := isOpen_straightInterior.measurableSet
  let H : ℝ → ConfigurationVector n k m → ℝ := fun ε =>
    (boundaryScaling σ π ε ⁻¹' A).indicator fun v' =>
      f (pts (boundaryScaling σ π ε v')) * boundaryCutoffProduct σ π P G S x₀ y₀ g δ ε v'
  have hnear : ∀ v ∈ A, f (pts v) ≠ 0 → v ∈ ball base δ₂ ∧
      straightSign P x₀ y₀ v = κ ∧ B ∈ 𝓝 v := fun v hv h => by
    have h1 := hfv v hv.1.1 h
    exact ⟨h1, (hnb v (hrad v (hH hv.1.1) h1).1).2.1,
      halfBall_mem_nhds (ball_subset_ball hδ₂δ h1) hv.2⟩
  have hbd : ∀ ε, 0 < ε → ε ≤ 1 → ∀ v', |H ε v'| ≤
      |f (pts (boundaryScaling σ π ε v'))| * D₀ v' := by
    intro ε hε hε1 v'
    by_cases hvA : v' ∈ boundaryScaling σ π ε ⁻¹' A
    swap
    · simp only [H, indicator_of_notMem hvA, abs_zero]
      exact mul_nonneg (abs_nonneg _) (hD₀ v')
    simp only [H, indicator_of_mem hvA, abs_mul]
    by_cases hf0 : f (pts (boundaryScaling σ π ε v')) = 0
    · simp [hf0]
    exact mul_le_mul_of_nonneg_left (hdom ε hε hε1 v' hvA (hnear _ hvA hf0).1) (abs_nonneg _)
  -- the integral at a positive scale
  have hI : ∀ ε, 0 < ε → Integrable (H ε) ∧
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w) =
        ((κ * ∫ v', H ε v' : ℝ) : ℂ) := by
    intro ε hε
    let Ω : ConfigurationVector n k m →
        (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℝ := fun v w =>
      f (pts v) * wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ
        (ConfigurationVector n k m) ℝ (0 : Fin 1) (cutoffDifferential g B ε v)⟩ ::
          straightList x₀ y₀ G S v) w
    have hΩ : ∀ v, ∃ ζ : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ,
        ∀ w, Ω v w = ζ w := fun v => by
      obtain ⟨ζ, hζ⟩ := exists_alternatingMap_eq_wedgeValue (⟨1,
        ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)
          (cutoffDifferential g B ε v)⟩ :: straightList x₀ y₀ G S v) (k * (n + 1) + m * n)
      exact ⟨f (pts v) • ζ, fun w => by simp [Ω, hζ]⟩
    obtain ⟨h1, h2⟩ := configurationIntegral_covectorProduct_straight (x₀ := x₀) (y₀ := y₀)
      hincl heta hS (hQ.comp (contDiff_faceCutoff ε)) hf fun x y h => hUc x y (hsupp _ h)
    have heq : EqOn (fun v => straightSign P x₀ y₀ v * (f (pts v) *
        wedgeValue (⟨1, (Q.comp (faceCutoff ε)).covector G (straightBulk P x₀ v)
            (straightBoundary P y₀ v)⟩ ::
            valueList G S (straightBulk P x₀ v) (straightBoundary P y₀ v))
          (⇑(straightTangent P x₀ y₀ v) ∘ ⇑(configurationBasis n k m))))
        (fun v => κ * Ω v (configurationBasis n k m)) A := by
      intro v hv
      show _ = κ * (f (pts v) * _)
      by_cases hf0 : f (pts v) = 0
      · simp [hf0]
      obtain ⟨-, h3, h4⟩ := hnear v hv hf0
      simp only
      rw [h3, Complex.ofReal_inj.1 (covectorProduct_straight (G := G) (S := S) hincl hQ hg
        (fun u hu => (hQg u hu).1) hv.1.1 hv.2 h4 ε (configurationBasis n k m))]
    have hκ : κ ≠ 0 := abs_pos.1 (by rw [abs_straightSign]; exact one_pos)
    have h5 : IntegrableOn (fun v => Ω v (configurationBasis n k m)) A := by
      have h6 := Integrable.const_mul ((integrableOn_congr_fun heq hAm).1 h1) κ⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hκ, one_mul] at h6
      exact h6
    have hdet : 0 < (boundaryScaling (n := n) σ π ε).det := by
      rw [boundaryScaling_eq_contraction]
      exact det_clusterContraction_pos (boundaryScaling_zero_idem σ π) hε
    have hpre : MeasurableSet (boundaryScaling σ π ε ⁻¹' A) :=
      (boundaryScaling σ π ε).continuous.measurable hAm
    refine ⟨(integrableOn_scaling volume _ _ hdet Ω hΩ hAm h5).integrable_indicator hpre, ?_⟩
    rw [h2, Complex.ofReal_inj, setIntegral_congr_fun hAm heq, integral_const_mul,
      setIntegral_scaling volume _ _ hdet Ω hΩ hAm]
    exact congrArg _ (integral_indicator hpre).symm
  have hZreg : ∀ z ∈ Z, ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ ∧
      pts (boundaryBlowup σ π (0, z)) = boundaryCollapse P σ π
        (straightBulk P (outerBulk P x₀ σ) z.1)
        (straightBoundary P (outerBoundary π P y₀ p₀) z.1) := fun z hz => by
    obtain ⟨h1, h2⟩ := straightPoints_boundaryBlowup_zero σ π hbase hp₀ (u := z.2) hz.1.1.1
    exact ⟨⟨le_rfl, hz.2, hz.1, h1, fun h => absurd h (lt_irrefl _)⟩, h2⟩
  have hq : ∀ z, Z.indicator F z ≠ 0 → 0 < radialSquare σ π P x₀ y₀ g δ z := by
    intro z hz
    obtain ⟨hzZ, hzF⟩ := indicator_apply_ne_zero.1 hz
    obtain ⟨hzR, hpt⟩ := hZreg z hzZ
    have hf0 : f (pts (boundaryBlowup σ π (0, z))) ≠ 0 := fun h => hzF (by
      show f _ * _ = 0
      rw [← hpt, h, zero_mul])
    exact radialSquare_pos σ π hbase hp₀ hδ₂δ hg (fun v hv => (hQg v hv).2.1)
      (z := ((1 : ℝ), z)) one_pos hzR (hfv _ hzR.2.2.2.1 hf0) hc fun v hv => (hQg v hv).2.2
  -- the limit in coordinates with a scale
  have hin : ∀ z : PolarModel n kOut (mOut + 1) k' m', 0 < z.1 →
      Tendsto (fun ε => z.1 ^ (k' * (n + 1) + m' * n) * H ε (L (polarScale z))) (𝓝[>] 0)
        (𝓝 (SS * (cutoffSlope (z.1 ^ 2 * radialSquare σ π P x₀ y₀ g δ z.2) *
          (2 * z.1 * radialSquare σ π P x₀ y₀ g δ z.2) * Z.indicator F z.2))) := by
    intro z hr
    set v' := L (polarScale z) with hv'def
    have hv₀ : boundaryScaling σ π 0 v' = boundaryBlowup σ π (0, z.2) := by
      rw [boundaryScaling_polarMap, zero_mul]
    by_cases hz : z.2 ∈ Z
    swap
    · rw [indicator_of_notMem hz, mul_zero, mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [eq_comm, mul_eq_zero]
      refine Or.inr (indicator_apply_eq_zero.2 fun hA => ?_)
      by_contra hne
      obtain ⟨h1, -, -⟩ := hnear _ hA fun h => hne (by rw [h, zero_mul])
      have h2 : boundaryScaling σ π 0 (boundaryScaling σ π ε v') = boundaryBlowup σ π (0, z.2) := by
        rw [boundaryScaling_eq_contraction σ π ε,
          apply_clusterContraction (boundaryScaling_zero_idem σ π), hv₀]
      obtain ⟨-, h3, h4⟩ := hrad _ (hH (hA : _ ∈ A).1.1) h1
      rw [h2] at h3 h4
      obtain ⟨h5, -, h6⟩ := hnb _ h3
      refine hz (mem_straightInterior_of_boundaryBlowup σ π hgen hp₀ (mul_pos hε hr)
        (b := z.2.1) (u := z.2.2) ?_ h5 ?_ h6)
      · show boundaryBlowup σ π (scaleMap ε z) ∈ A
        rw [scaleMap_apply, ← boundaryScaling_polarMap]
        exact hA
      · have e : horizontalPart ((boundaryBlowup σ π (0, z.2)).1 (σ (Sum.inl 0))) = z.2.1.2 0 := by
          simp [boundaryBlowup, boundaryModelMap_fst_inl]
        rwa [e] at h4
    obtain ⟨hzR, hpt⟩ := hZreg z.2 hz
    have hev := eventually_boundaryBlowup_mem σ π hbase hp₀ hr hzR isOpen_univ (mem_univ _)
    have hf' : Tendsto (fun ε => f (pts (boundaryScaling σ π ε v'))) (𝓝[>] 0)
        (𝓝 (f (pts (boundaryBlowup σ π (0, z.2))))) := by
      have hvlim : Tendsto (fun ε => boundaryScaling σ π ε v') (𝓝[>] 0)
          (𝓝[straightRegion P x₀ y₀] boundaryBlowup σ π (0, z.2)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun ε h => h.2.1.1.1⟩
        simp only [v', L, boundaryScaling_polarMap]
        exact ((contDiff_boundaryBlowup (r := 1) σ π).continuous.comp
          ((continuous_id.mul continuous_const).prodMk continuous_const)).tendsto' (0 : ℝ) _
            (by simp) |>.mono_left nhdsWithin_le_nhds
      have hpc : ContinuousWithinAt pts (straightRegion P x₀ y₀)
          (boundaryBlowup σ π (0, z.2)) :=
        (continuousWithinAt_pi.2 fun i => continuousOn_straightPoint (Sum.inl i) _
          hzR.2.2.2.1).prodMk (continuousWithinAt_pi.2 fun b =>
            (ContinuousAt.comp (f := fun v : ConfigurationVector n k m => v.2 b)
              (contMDiffAt_boundaryParam (hzR.2.2.2.1.2 b)).continuousAt
              ((continuous_apply b).comp continuous_snd).continuousAt).continuousWithinAt)
      exact (hf.tendsto _).comp (hpc.tendsto.comp hvlim)
    rw [indicator_of_mem hz, show F z.2 = f (pts (boundaryBlowup σ π (0, z.2))) *
      boundaryDensity σ π P x₀ y₀ G S z.2 by rw [hpt]]
    by_cases hf0 : f (pts (boundaryBlowup σ π (0, z.2))) = 0
    · rw [hf0] at hf' ⊢
      simp only [zero_mul, mul_zero]
      have h0 : Tendsto (fun ε => z.1 ^ (k' * (n + 1) + m' * n) *
          (|f (pts (boundaryScaling σ π ε v'))| * D₀ v')) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf'.abs.mul_const (D₀ v')).const_mul (z.1 ^ (k' * (n + 1) + m' * n))
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε (hε : 0 < ε) hε1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr _)]
      exact mul_le_mul_of_nonneg_left (hbd ε hε hε1 v') (pow_pos hr _).le
    have h0 := hfv _ hzR.2.2.2.1 hf0
    have hlim := hf'.mul (tendsto_boundaryCutoffProduct σ π hbase hp₀ hδ hδ₂δ hg
      (fun v hv => (hQg v hv).2.1) hr hzR h0 (G := G) (S := S) heta hS hdeg hS₀B)
    refine (hlim.congr' ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
    filter_upwards [hev] with ε h
    simp only [H, indicator_of_mem (show v' ∈ boundaryScaling σ π ε ⁻¹' A from h.2.1)]
    ring
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (H ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hI ε hε).1.aestronglyMeasurable
  have hout : ∀ v, v ∉ (fun z => L (polarScale z)) '' {z | 0 < z.1} →
      Tendsto (fun ε => H ε v) (𝓝[>] 0) (𝓝 0) := fun v hv => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine (indicator_of_notMem (fun hA => hv (mem_image_boundaryPolarMap σ π ?_)) _).symm
    have h := congrArg (fun p => p.2.1) (boundaryModelCoordinates_scaling σ π ε v)
    simp [boundaryModelCoordinates, configurationPosition_inl] at h
    have h' := (hA : boundaryScaling σ π ε v ∈ A).2 (σ (Sum.inl 0))
    rw [h] at h'
    exact pos_of_mul_pos_right h' hε.le
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, |H ε v| ≤ |Mf| * D₀ v := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε (hε : 0 < ε) hε1 v
    refine (hbd ε hε hε1 v).trans (mul_le_mul_of_nonneg_right ?_ (hD₀ v))
    exact ((Real.norm_eq_abs _).symm.trans_le (hMf _ (mem_range_self _))).trans (le_abs_self _)
  have hs : |SS| = 1 := by
    rcases Int.units_eq_one_or (sortingSign (boundaryClusterOrder (n := n) σ π)) with h | h <;>
      simp [SS, signValue, h]
  obtain ⟨hGint, hlim⟩ := tendsto_integral_polar hs (det_boundaryPolarFrame σ π)
    (hD₀i.const_mul |Mf|) hmeas hle (fun h => by simp [h] at hs : SS ≠ 0) hq hout hin
  have hZm : MeasurableSet Z := isOpen_straightInterior.measurableSet.prod
    isOpen_relativeDomain.measurableSet
  refine ⟨(integrable_indicator_iff hZm).1 hGint, ?_⟩
  have hfin := (Complex.continuous_ofReal.tendsto _).comp (hlim.const_mul κ)
  rw [integral_indicator hZm, ← mul_assoc] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using ((hI ε hε).2).symm

end BVBFV
