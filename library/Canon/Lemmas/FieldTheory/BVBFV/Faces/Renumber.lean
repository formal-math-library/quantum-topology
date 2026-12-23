/-
Renumbering the points of a collapse at the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Normalise
import Canon.Lemmas.FieldTheory.BVBFV.Faces.RelativeDomain
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Renumbering the points of a collapse

The relative positions of a collapse at the boundary are read with the first bulk point at `(1, 0)`.
Exchanging two bulk points `a` and `b` changes the relative positions by an involution of
determinant of sign `(-1) ^ (n + 1)`.

## Main definitions

* `BVBFV.renumberPositions`: the relative positions after renumbering the bulk points.

## Main results

* `BVBFV.pointPosition_renumberPositions`: the new relative positions.
* `BVBFV.setIntegral_renumberPositions_swap`: **the change of variables.**
* `BVBFV.nearbyPull_renumberPositions`: forms on pairs of points.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Equiv
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m : ℕ} (σ : Perm (Fin (k' + 1)))

/-- The relative positions after renumbering the bulk points: `v` is the old point `σ v`. -/
def renumberPositions (z : ConfigurationVector n k' m) : ConfigurationVector n k' m :=
  (normalise (fun a => pointPosition (a.map σ id)) z).2.2

variable {σ} {z : ConfigurationVector n k' m}

theorem pointPosition_renumberPositions (h : pointPosition (Sum.inl (σ 0)) z 0 ≠ 0)
    (a : FacePoint k' m) :
    pointPosition a (renumberPositions σ z) = (pointPosition (Sum.inl (σ 0)) z 0)⁻¹ •
      (pointPosition (a.map σ id) z -
        horizontalLift n (horizontalPart (pointPosition (Sum.inl (σ 0)) z))) := by
  have h1 := masterPoint_normalise (X := fun a => pointPosition (n := n) (m := m) (a.map σ id))
    (w := z) h (fun b => horizontalLift_apply_zero _) a
  rw [← h1]
  simp only [masterPoint, normalise, Sum.map_inl]
  rw [add_sub_cancel_left, inv_smul_smul₀ h]
  rfl

/-- Relative positions are determined by those of the points. -/
theorem eq_of_pointPosition {z z' : ConfigurationVector n k' m}
    (h : ∀ a, pointPosition a z = pointPosition a z') : z = z' := by
  refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
  · simpa [pointPosition, boundaryRelative] using h (Sum.inl v.succ)
  · simpa [pointPosition] using congrArg horizontalPart (h (Sum.inr b))

/-- **Exchanging points twice** gives the relative positions back. -/
theorem renumberPositions_renumberPositions (hσ : Function.Involutive σ) (hz : ∀ v, 0 < z.1 v 0) :
    renumberPositions σ (renumberPositions σ z) = z := by
  set x := pointPosition (Sum.inl (σ 0)) z with hx
  have h : x 0 ≠ 0 := (pointPosition_apply_zero_pos hz (σ 0)).ne'
  have h0 : pointPosition (Sum.inl (σ 0)) (renumberPositions σ z) =
      (x 0)⁻¹ • (EuclideanSpace.single 0 1 - horizontalLift n (horizontalPart x)) := by
    rw [pointPosition_renumberPositions h, Sum.map_inl, hσ]
    rfl
  have h1 : horizontalPart (pointPosition (Sum.inl (σ 0)) (renumberPositions σ z)) =
      -((x 0)⁻¹ • horizontalPart x) := by
    rw [h0]
    ext i
    simp [horizontalPart, Fin.succ_ne_zero]
  have h2 : pointPosition (Sum.inl (σ 0)) (renumberPositions σ z) 0 = (x 0)⁻¹ := by
    simp [h0]
  refine eq_of_pointPosition fun a => ?_
  rw [pointPosition_renumberPositions (h2.trans_ne (inv_ne_zero h)), h1, h2,
    pointPosition_renumberPositions h, Sum.map_map, hσ.comp_self, Function.comp_id, Sum.map_id_id]
  simp [h, ← hx]

theorem renumberPositions_mem (hz : z ∈ relativeDomain (n := n) (k' := k') m) :
    renumberPositions σ z ∈ relativeDomain (n := n) (k' := k') m := by
  have hpos := pointPosition_apply_zero_pos hz.1
  have h := pointPosition_renumberPositions (σ := σ) (m := m) (hpos (σ 0)).ne'
  have hne : ∀ {a b : FacePoint k' m}, pointPosition a (renumberPositions σ z) =
      pointPosition b (renumberPositions σ z) → a = b := fun {a b} hab => by
    rw [h, h, smul_right_inj (inv_ne_zero (hpos _).ne'), sub_left_inj] at hab
    by_contra hne
    exact pointPosition_ne_of_mem_relativeDomain hz
      ((σ.injective.sumMap Function.injective_id).ne hne) hab
  refine ⟨fun v => ?_, fun v v' hv => Sum.inl_injective (hne hv), fun b b' hb =>
    Sum.inr_injective (hne (congrArg (horizontalLift n) hb))⟩
  have h1 : (renumberPositions σ z).1 v = pointPosition (Sum.inl v.succ) (renumberPositions σ z) :=
    rfl
  rw [h1, h]
  simpa using mul_pos (inv_pos.2 (hpos (σ 0))) (hpos (σ v.succ))

/-- The differential of the new relative positions. -/
theorem exists_hasFDerivAt_renumberPositions (h : pointPosition (Sum.inl (σ 0)) z 0 ≠ 0) :
    ∃ D : ConfigurationVector n k' m →L[ℝ] ConfigurationVector n k' m,
      HasFDerivAt (renumberPositions σ) D z ∧ ∀ a δ,
        pointPosition (Sum.inl (σ 0)) z 0 • pointLinear a (D δ) =
          pointLinear (a.map σ id) δ - (horizontalLift n (horizontalPart
            (pointLinear (Sum.inl (σ 0)) δ)) + pointLinear (Sum.inl (σ 0)) δ 0 •
              pointPosition a (renumberPositions σ z)) := by
  obtain ⟨DN, hDN, -⟩ := exists_hasFDerivAt_normalise
    (fun a : FacePoint k' m => hasFDerivAt_pointPosition (a.map σ id) z) h
  have hD := hDN.snd.snd
  refine ⟨_, hD, fun a δ => ?_⟩
  have h0 : HasFDerivAt (fun z => pointPosition (Sum.inl (σ 0)) z 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp (pointLinear (Sum.inl (σ 0)))) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp z
      (hasFDerivAt_pointPosition _ z)
  have h1 := h0.smul ((hasFDerivAt_pointPosition a _).comp z hD)
  have h2 := (hasFDerivAt_pointPosition (a.map σ id) z).sub
    (((horizontalLift n).comp (horizontalProj n)).hasFDerivAt.comp z
      (hasFDerivAt_pointPosition (Sum.inl (σ 0)) z))
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun z => pointPosition (Sum.inl (σ 0)) z 0 •
      pointPosition a (renumberPositions σ z)) (by
    filter_upwards [h0.continuousAt.eventually_ne h] with z' hz'
    rw [pointPosition_renumberPositions hz', smul_inv_smul₀ hz']
    simp)
  rw [← sub_sub, eq_sub_iff_add_eq]
  simpa [renumberPositions] using DFunLike.congr_fun (h1.unique h3) δ

/-- **Exchanging two bulk points** changes the orientation of the relative positions by
`(-1) ^ (n + 1)`. -/
theorem det_fderiv_renumberPositions_swap {a b : Fin (k' + 1)} (hab : a ≠ b)
    (hz : ∀ v, 0 < z.1 v 0) :
    (fderiv ℝ (renumberPositions (swap a b)) z).det =
      (-1) ^ (n + 1) * |(fderiv ℝ (renumberPositions (swap a b)) z).det| := by
  set σ := swap a b
  have hpos := pointPosition_apply_zero_pos hz
  set x := pointPosition (Sum.inl (σ 0)) z
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_renumberPositions (hpos (σ 0)).ne'
  rw [hD.fderiv]
  set z' := renumberPositions σ z
  have hx : ∀ e : EuclideanSpace ℝ (Fin (n + 1)),
      horizontalLift n (horizontalPart e) + e 0 • EuclideanSpace.single 0 1 = e := fun e => by
    ext l
    refine Fin.cases ?_ (fun i => ?_) l <;> simp [horizontalPart, Fin.succ_ne_zero]
  let κ : Fin (k' + 1) → ℝ := fun v => (if v = a then 1 else 0) - if v = b then 1 else 0
  let ξ : ConfigurationVector n k' m →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (pointLinear (Sum.inl b) - pointLinear (Sum.inl a)).toLinearMap
  let A : FacePoint k' m → EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    fun c => ((horizontalLift n).comp (horizontalProj n) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight (pointPosition c z')).toLinearMap
  have hA : ∀ c e, A c e = horizontalLift n (horizontalPart e) + e 0 • pointPosition c z' :=
    fun c e => by simp [A]
  let y : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ConfigurationVector n k' m :=
    (LinearMap.pi fun v => κ v.succ • LinearMap.id - κ 0 • A (Sum.inl v.succ)).prod
      (LinearMap.pi fun c => -κ 0 • (horizontalProj n).toLinearMap ∘ₗ A (Sum.inr c))
  have hy : ∀ c e, pointLinear c (y e) = (c.elim κ 0 : ℝ) • e - κ 0 • A c e := by
    rintro (v | c) e
    · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
      · have h : pointPosition (Sum.inl 0) z' = EuclideanSpace.single 0 1 := rfl
        rw [hA, h, hx]
        exact (sub_self _).symm
      · rfl
    · have h : A (Sum.inr c) e 0 = 0 := by
        rw [hA]
        simp [pointPosition]
      rw [← horizontalLift_horizontalPart h]
      simp [pointLinear, y]
  have hs : ∀ c δ, pointLinear (c.map σ id) δ = pointLinear c δ + (c.elim κ 0 : ℝ) • ξ δ := by
    rintro (v | c) δ
    · by_cases ha : v = a
      · subst ha
        simp [κ, ξ, σ, hab]
      · by_cases hb : v = b
        · subst hb
          simp [κ, ξ, σ, ha]
        · simp [κ, σ, ha, hb, swap_apply_of_ne_of_ne ha hb]
    · simp
  have hinj : ∀ {δ δ' : ConfigurationVector n k' m}, (∀ c, pointLinear c δ = pointLinear c δ') →
      δ = δ' := fun h => eq_of_pointPosition fun c => by
    rw [pointPosition_eq_add, h, ← pointPosition_eq_add]
  have hDy : x 0 • D.toLinearMap = LinearMap.id + y ∘ₗ ξ := by
    refine LinearMap.ext fun δ => hinj fun c => ?_
    have h0 : pointLinear (Sum.inl (σ 0)) δ = κ 0 • ξ δ := (hs (Sum.inl 0) δ).trans (zero_add _)
    have h1 := hD' c δ
    rw [← hA, h0, hs, map_smul] at h1
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_add, hy]
    rw [map_smul]
    exact h1.trans (add_sub_assoc _ _ _)
  have hdet : LinearMap.det (LinearMap.id + ξ ∘ₗ y) = (-1) ^ (n + 1) *
      (1 + κ 0 * (pointPosition (Sum.inl b) z' 0 - pointPosition (Sum.inl a) z' 0)) := by
    have h : LinearMap.id + ξ ∘ₗ y = (-1 : ℝ) • LinearMap.transvection
        (κ 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).toLinearMap)
        (pointPosition (Sum.inl b) z' - pointPosition (Sum.inl a) z') := by
      refine LinearMap.ext fun e => ?_
      show e + (pointLinear (Sum.inl b) (y e) - pointLinear (Sum.inl a) (y e)) = _
      rw [hy, hy, hA, hA]
      simp [κ, hab, hab.symm, LinearMap.transvection.apply]
      module
    rw [h, LinearMap.det_smul, LinearMap.transvection.det, finrank_euclideanSpace_fin]
    rfl
  have hz' : ∀ v, 0 < pointPosition (Sum.inl v) z' 0 := fun v => by
    rw [pointPosition_renumberPositions (hpos (σ 0)).ne']
    simpa using mul_pos (inv_pos.2 (hpos (σ 0))) (hpos (σ v))
  have hpos' : 0 < 1 + κ 0 * (pointPosition (Sum.inl b) z' 0 - pointPosition (Sum.inl a) z' 0) := by
    have h1 : pointPosition (Sum.inl 0) z' 0 = 1 := by simp [pointPosition, boundaryRelative]
    by_cases ha : a = 0
    · subst ha
      simpa [κ, h1, hab] using hz' b
    · by_cases hb : b = 0
      · subst hb
        simpa [κ, h1, Ne.symm ha] using hz' a
      · simp [κ, Ne.symm ha, Ne.symm hb]
  have h := congrArg LinearMap.det hDy
  rw [LinearMap.det_smul, AngularForm.det_one_add_comp_comm, hdet] at h
  have hr := pow_pos (hpos (σ 0)) (Module.finrank ℝ (ConfigurationVector n k' m))
  change _ * D.det = _ at h
  rcases neg_one_pow_eq_or ℝ (n + 1) with h1 | h1 <;> rw [h1] at h ⊢
  · rw [one_mul] at h
    rw [one_mul, abs_of_pos (pos_of_mul_pos_right (h ▸ hpos') hr.le)]
  · rw [neg_one_mul] at h
    rw [neg_one_mul, abs_of_neg (neg_of_mul_neg_right (h ▸ neg_neg_of_pos hpos') hr.le), neg_neg]

/-- **The change of variables** when two bulk points are exchanged. -/
theorem setIntegral_renumberPositions_swap {a b : Fin (k' + 1)} (hab : a ≠ b)
    (g : ConfigurationVector n k' m → ℝ) :
    ∫ z in relativeDomain m, (fderiv ℝ (renumberPositions (swap a b)) z).det *
        g (renumberPositions (swap a b) z) = (-1) ^ (n + 1) * ∫ z in relativeDomain m, g z := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m)
  have hinv : ∀ z ∈ relativeDomain (n := n) (k' := k') m,
      renumberPositions (swap a b) (renumberPositions (swap a b) z) = z := fun z hz =>
    renumberPositions_renumberPositions (swap_apply_self a b ·) hz.1
  have himg : renumberPositions (swap a b) '' relativeDomain (n := n) (k' := k') m =
      relativeDomain m :=
    Subset.antisymm (image_subset_iff.2 fun z hz => renumberPositions_mem hz)
      fun z hz => ⟨_, renumberPositions_mem hz, hinv z hz⟩
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    isOpen_relativeDomain.measurableSet (fun z hz =>
      let ⟨D, hD, _⟩ := exists_hasFDerivAt_renumberPositions (σ := swap a b)
        (pointPosition_apply_zero_pos hz.1 _).ne'
      hD.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz z' hz' h => (hinv z hz).symm.trans ((congrArg _ h).trans (hinv z' hz'))) g
  rw [himg] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun isOpen_relativeDomain.measurableSet fun z hz => ?_
  beta_reduce
  rw [smul_eq_mul, ← mul_assoc, ← det_fderiv_renumberPositions_swap hab hz.1]

section Pair

variable {P : PolarisedManifold n} {y₀ : P.N} {q : ℕ} {η : P.PairForm q}
  {F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin n)}

/-- The new relative positions are smooth. -/
theorem contDiffAt_renumberPositions (h : pointPosition (Sum.inl (σ 0)) z 0 ≠ 0) :
    ContDiffAt ℝ 1 (renumberPositions σ) z := by
  have hp : ∀ a : FacePoint k' m, ContDiffAt ℝ 1 (pointPosition (n := n) a) z := fun a =>
    (contDiff_pointPosition a).contDiffAt
  have hh : ∀ a : FacePoint k' m, ContDiffAt ℝ 1 (fun z => horizontalPart (pointPosition a z)) z :=
    fun a => (horizontalProj n).contDiff.contDiffAt.comp z (hp a)
  have h0 : ContDiffAt ℝ 1 (fun z => (pointPosition (Sum.inl (σ 0)) z 0)⁻¹) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.contDiffAt.comp z (hp _)).inv h
  exact (contDiffAt_pi.2 fun v => h0.smul ((hp _).sub
    ((horizontalLift n).contDiff.contDiffAt.comp z (hh _)))).prodMk
      (contDiffAt_pi.2 fun b => h0.smul ((hh _).sub (hh _)))

/-- Two points of a collapse in the chart as a nearby pair. -/
theorem masterPair_mem_nearbyPairDomain {x : ℝ × FaceSpace n k' m} (h0 : 0 ≤ x.1)
    (hx : x.2.2 ∈ relativeDomain (n := n) (k' := k') m) {a b : FacePoint k' m} (hab : a ≠ b)
    (ha : masterPoint a x ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target)
    (hb : masterPoint b x ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target) :
    masterPair a b x ∈ nearbyPairDomain P (P.incl y₀) := by
  have hm := nearbyPairMap_masterPair a b x
  have hpos : ∀ a : FacePoint k' m, 0 ≤ pointPosition a x.2.2 0 := by
    rintro (v | b)
    · exact (pointPosition_apply_zero_pos hx.1 v).le
    · exact (horizontalLift_apply_zero _).ge
  refine ⟨h0, zero_le_one, sub_ne_zero.2 (pointPosition_ne_of_mem_relativeDomain hx hab.symm),
    ?_, ?_, Or.inr one_pos, ?_, ?_⟩
  · simpa [masterPair] using hpos a
  · simpa [masterPair] using hpos b
  · rwa [hm]
  · rwa [hm]

/-- **A form on pairs of points** at scale zero after renumbering the bulk points. -/
theorem nearbyPull_renumberPositions (hF : IsNearbyExtension P (P.incl y₀) η F)
    (hp : p ∈ boundaryCoordRange P y₀) (hz : z ∈ relativeDomain (n := n) (k' := k') m)
    {a b : FacePoint k' m} (hab : a ≠ b) :
    (nearbyPull F (masterPair (a.map σ id) (b.map σ id)) (0, (p, z))).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ ℝ _) =
      ((nearbyPull F (masterPair a b) (0, (p, renumberPositions σ z))).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ ℝ _)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ _).prodMap (fderiv ℝ (renumberPositions σ) z)) := by
  have hpos := pointPosition_apply_zero_pos hz.1
  set h : ConfigurationVector n k' m → EuclideanSpace ℝ (Fin (n + 1)) :=
    pointPosition (Sum.inl (σ 0)) with hh
  have hh0 : h z 0 ≠ 0 := (hpos (σ 0)).ne'
  have hhs : ContDiff ℝ 1 h := contDiff_pointPosition _
  let R : ℝ × FaceSpace n k' m → ℝ × FaceSpace n k' m := fun x =>
    (x.1 * h x.2.2 0, (x.2.1 + x.1 • horizontalPart (h x.2.2), renumberPositions σ x.2.2))
  have hR : ContDiffAt ℝ 1 R (0, (p, z)) := by
    have hs : ContDiffAt ℝ 1 (fun x : ℝ × FaceSpace n k' m => h x.2.2) (0, (p, z)) :=
      (hhs.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
    have hs0 : ContDiffAt ℝ 1 (fun x : ℝ × FaceSpace n k' m => h x.2.2 0) (0, (p, z)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.contDiffAt.comp _ hs
    exact (contDiffAt_fst.mul hs0).prodMk (((contDiff_fst.comp contDiff_snd).contDiffAt.add
      (contDiffAt_fst.smul ((horizontalProj n).contDiff.contDiffAt.comp _ hs))).prodMk
        (ContDiffAt.comp (g := renumberPositions σ) _ (contDiffAt_renumberPositions hh0)
          (contDiff_snd.comp contDiff_snd).contDiffAt))
  have hR0 : R (0, (p, z)) = (0, (p, renumberPositions σ z)) := by simp [R]
  have hRm : ∀ (c : FacePoint k' m) {x : ℝ × FaceSpace n k' m}, h x.2.2 0 ≠ 0 →
      masterPoint c (R x) = masterPoint (c.map σ id) x := fun c x hx => by
    simp only [masterPoint, R]
    rw [pointPosition_renumberPositions hx, mul_smul, smul_inv_smul₀ hx]
    simp [smul_sub, hh]
  have hne : ∀ᶠ x : ℝ × FaceSpace n k' m in 𝓝 (0, (p, z)), h x.2.2 0 ≠ 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
      (hhs.continuous.comp (continuous_snd.comp continuous_snd))).continuousAt.eventually_ne hh0
  -- the points stay in the chart
  have hl : Tendsto (fun t : ℝ => (t, (p, z))) (𝓝[>] 0) (𝓝 (0, (p, z))) :=
    ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  have h0 : ∀ (c : FacePoint k' m) (w : ConfigurationVector n k' m),
      masterPoint c (0, (p, w)) = horizontalLift n p := fun c w => by
    simp [masterPoint]
  have hnonneg : ∀ c : FacePoint k' m, 0 ≤ pointPosition c z 0 := by
    rintro (v | b)
    exacts [(hpos v).le, (horizontalLift_apply_zero _).ge]
  have htar : ∀ c : FacePoint k' m, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      masterPoint c (t, (p, z)) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target := fun c => by
    have h1 : Tendsto (fun t : ℝ => masterPoint c (t, (p, z))) (𝓝[>] 0)
        (𝓝[range (𝓡∂ (n + 1))] horizontalLift n p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← h0 c z]
        exact ((contDiff_masterPoint (r := 1) c).continuous.tendsto _).comp hl
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [range_modelWithCornersEuclideanHalfSpace]
        simpa [masterPoint] using mul_nonneg ht.le (hnonneg c)
    exact h1 (extChartAt_target_mem_nhdsWithin_of_mem hp)
  have hinj := (σ.injective.sumMap (Function.injective_id (α := Fin m))).ne hab
  have hz' := renumberPositions_mem (σ := σ) hz
  have h0' : ∀ (c : FacePoint k' m) (w : ConfigurationVector n k' m),
      masterPoint c (0, (p, w)) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target := fun c w => by
    rw [h0]
    exact hp
  have hx : masterPair (a.map σ id) (b.map σ id) (0, (p, z)) ∈ nearbyPairDomain P (P.incl y₀) :=
    masterPair_mem_nearbyPairDomain (x := (0, (p, z))) le_rfl hz hinj (h0' _ z) (h0' _ z)
  have hx' : masterPair a b (R (0, (p, z))) ∈ nearbyPairDomain P (P.incl y₀) := by
    rw [hR0]
    exact masterPair_mem_nearbyPairDomain (x := (0, (p, renumberPositions σ z))) le_rfl hz' hab
      (h0' a _) (h0' b _)
  have hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (masterPair (a.map σ id) (b.map σ id) (t, (p, z)) ∈ nearbyPairDomain P (P.incl y₀) ∧
        0 < (masterPair (a.map σ id) (b.map σ id) (t, (p, z))).2.1 ∧
          0 < (masterPair (a.map σ id) (b.map σ id) (t, (p, z))).2.2.2.1) ∧
      masterPair a b (R (t, (p, z))) ∈ nearbyPairDomain P (P.incl y₀) ∧
        0 < (masterPair a b (R (t, (p, z)))).2.1 ∧
          0 < (masterPair a b (R (t, (p, z)))).2.2.2.1 := by
    filter_upwards [htar (a.map σ id), htar (b.map σ id), self_mem_nhdsWithin]
      with t ha hb (ht : 0 < t)
    have ht' : 0 < t * h z 0 := mul_pos ht (hpos (σ 0))
    rw [← hRm _ (x := (t, (p, z))) hh0] at ha hb
    exact ⟨⟨masterPair_mem_nearbyPairDomain (x := (t, (p, z))) ht.le hz hinj
        (by rwa [← hRm _ (x := (t, (p, z))) hh0]) (by rwa [← hRm _ (x := (t, (p, z))) hh0]), ht,
          one_pos⟩,
      masterPair_mem_nearbyPairDomain (x := R (t, (p, z))) ht'.le hz' hab ha hb, ht', one_pos⟩
  have heq : ∀ᶠ x in 𝓝 ((0 : ℝ), (p, z)), 0 < x.1 →
      nearbyPairMap (masterPair (a.map σ id) (b.map σ id) x) =
        nearbyPairMap (masterPair a b (R x)) := by
    filter_upwards [hne] with x hx _
    rw [nearbyPairMap_masterPair, nearbyPairMap_masterPair, hRm a hx, hRm b hx]
  have key := nearbyPull_unique hF (contDiff_masterPair _ _).contDiffAt
    ((contDiff_masterPair a b).contDiffAt.comp _ hR) hx hx' hpair heq
  have hchain : (fderiv ℝ R (0, (p, z))).comp (ContinuousLinearMap.inr ℝ ℝ _) =
      (ContinuousLinearMap.inr ℝ ℝ _).comp
        ((ContinuousLinearMap.id ℝ _).prodMap (fderiv ℝ (renumberPositions σ) z)) := by
    have h1 := (hR.differentiableAt one_ne_zero).hasFDerivAt.comp (p, z)
      (ContinuousLinearMap.inr ℝ ℝ (FaceSpace n k' m)).hasFDerivAt
    have h2 := (ContinuousLinearMap.inr ℝ ℝ (FaceSpace n k' m)).hasFDerivAt.comp (p, z)
      ((hasFDerivAt_id p).prodMap (p, z)
        ((contDiffAt_renumberPositions hh0).differentiableAt one_ne_zero).hasFDerivAt)
    exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun w => Prod.ext (by simp [R])
      (Prod.ext (by simp [R]) rfl)))
  rw [key, nearbyPull_comp _ _ ((contDiff_masterPair (r := 1) _ _).differentiable one_ne_zero _)
    (hR.differentiableAt one_ne_zero), hR0]
  exact congrArg (nearbyPull F (masterPair a b) _).compContinuousLinearMap hchain

end Pair

end BVBFV
