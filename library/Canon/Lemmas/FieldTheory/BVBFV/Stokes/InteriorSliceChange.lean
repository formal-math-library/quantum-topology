/-
Relative positions on slices under a linear change of coordinates of the points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PolarModel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Changes of slices

The relative positions of a cluster in the interior, up to scale, are read on the two slices where
the first coordinate of the second point is `1` or `-1`.  A linear automorphism of the space of the
points changes slices by a projective map.  It preserves the difference of the integrals over the
slices of forms of top degree up to the sign of its determinant at each relative position.

* `BVBFV.sliceChange`: the projective map, with `BVBFV.hasFDerivAt_sliceChange`.
* `BVBFV.det_sliceChangeDeriv`: its determinant.
* `BVBFV.integral_interiorDomain_change`: the difference of the integrals.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n j : ℕ}

/-- The coordinates on a slice of relative positions. -/
def sliceCoordinates :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ConfigurationVector n j 1 :=
  (ContinuousLinearMap.pi fun i : Fin j => ContinuousLinearMap.proj i.succ).prod
    (ContinuousLinearMap.pi fun _ : Fin 1 =>
      (horizontalProj n).comp (ContinuousLinearMap.proj 0))

/-- The first coordinate of the second point. -/
def sliceHeight : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp (ContinuousLinearMap.proj 0)

@[simp] theorem sliceCoordinates_interiorSliceCone (ε : ℝ) (x : ℝ × ConfigurationVector n j 1) :
    sliceCoordinates (interiorSliceCone ε x) = x.2 := by
  obtain ⟨r, u⟩ := x
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [sliceCoordinates, interiorSliceCone_apply, interiorSlice, interiorRelative]
  · rw [Subsingleton.elim i 0]
    ext l
    simp [sliceCoordinates, interiorSliceCone_apply, interiorSlice, interiorRelative,
      horizontalPart]

@[simp] theorem sliceHeight_interiorSliceCone (ε : ℝ) (x : ℝ × ConfigurationVector n j 1) :
    sliceHeight (interiorSliceCone ε x) = ε * x.1 := by
  obtain ⟨r, u⟩ := x
  simp [sliceHeight, interiorSliceCone_apply, interiorSlice, interiorRelative]

/-- Height and coordinates give the relative positions back. -/
theorem interiorSliceCone_coordinates {ε : ℝ} (hε : ε * ε = 1)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorSliceCone ε (ε * sliceHeight s, sliceCoordinates s) = s := by
  rw [interiorSliceCone_apply, ← mul_assoc, hε, one_mul]
  funext i
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
  · ext l
    refine Fin.cases ?_ (fun l => ?_) l <;>
      simp [interiorSlice, interiorRelative, sliceCoordinates, sliceHeight, horizontalPart]
  · simp [interiorSlice, interiorRelative, sliceCoordinates]

/-- A slice and the multiples of it. -/
theorem interiorSliceCone_one (ε : ℝ) (u : ConfigurationVector n j 1) :
    interiorSliceCone ε (1, u) = interiorSlice ε u := by
  rw [interiorSliceCone_apply, mul_one]

/-- Relative positions of positive height over `ε` are multiples of the slice `ε`. -/
theorem smul_interiorSlice_coordinates {ε : ℝ} (hε : ε * ε = 1)
    {s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))} (hs : ε * sliceHeight s ≠ 0) :
    (ε * sliceHeight s) • interiorSlice ε ((ε * sliceHeight s)⁻¹ • sliceCoordinates s) = s := by
  conv_rhs => rw [← interiorSliceCone_coordinates hε s]
  rw [← interiorSliceCone_one, ← map_smul, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hs, one_smul,
    smul_eq_mul, mul_one]

/-- The cone over a slice as coordinates of relative positions. -/
def interiorSliceEquiv {ε : ℝ} (hε : ε * ε = 1) :
    (ℝ × ConfigurationVector n j 1) ≃ₗ[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  { (interiorSliceCone ε).toLinearMap with
    invFun := fun s => (ε * sliceHeight s, sliceCoordinates s)
    left_inv := fun x => by
      show (ε * sliceHeight (interiorSliceCone ε x), sliceCoordinates (interiorSliceCone ε x)) = x
      simp [← mul_assoc, hε]
    right_inv := interiorSliceCone_coordinates hε }

/-- A linear map at each relative position. -/
def relativePositionsMap (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun i => A.comp (ContinuousLinearMap.proj i)

/-- The scale of the changed relative positions over the slice `ε'`. -/
def sliceChangeScale (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ε ε' : ℝ) (u : ConfigurationVector n j 1) : ℝ :=
  ε' * sliceHeight (relativePositionsMap A (interiorSlice ε u))

/-- The changed relative positions on the slice `ε'`. -/
def sliceChange (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ε ε' : ℝ) (u : ConfigurationVector n j 1) : ConfigurationVector n j 1 :=
  (sliceChangeScale A ε ε' u)⁻¹ • sliceCoordinates (relativePositionsMap A (interiorSlice ε u))

/-- The variation on the slice `ε'` of positions varying by `L` from the multiple `ρ` of `v`. -/
def projectiveDeriv (ε' ρ : ℝ) (v : ConfigurationVector n j 1)
    (L : ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))) :
    ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1 :=
  ρ⁻¹ • (sliceCoordinates.comp L - (ε' • sliceHeight.comp L).smulRight v)

/-- The differential of the change of slices. -/
def sliceChangeDeriv (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ε ε' : ℝ) (u : ConfigurationVector n j 1) :
    ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1 :=
  projectiveDeriv ε' (sliceChangeScale A ε ε' u) (sliceChange A ε ε' u)
    ((relativePositionsMap A).comp
      ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)))

variable {A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {ε ε' : ℝ}

theorem interiorSliceCone_inr (ε : ℝ) (η : ConfigurationVector n j 1) :
    interiorSliceCone ε ((0 : ℝ), η) = interiorSliceCone 0 ((0 : ℝ), η) := by
  simp [interiorSliceCone_apply]

/-- The slice is affine in the coordinates. -/
theorem hasFDerivAt_interiorSlice (ε : ℝ) (u : ConfigurationVector n j 1) :
    HasFDerivAt (interiorSlice ε) ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)) u :=
    by
  have h := ((interiorSliceCone (n := n) (j := j) ε).hasFDerivAt).comp u
    ((hasFDerivAt_const (1 : ℝ) u).prodMk (hasFDerivAt_id u))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
  · exact (interiorSliceCone_one ε v).symm
  · refine ContinuousLinearMap.ext fun η => ?_
    simpa using interiorSliceCone_inr ε η

/-- The differential of the change of slices. -/
theorem hasFDerivAt_sliceChange {u : ConfigurationVector n j 1}
    (hu : sliceChangeScale A ε ε' u ≠ 0) :
    HasFDerivAt (sliceChange A ε ε') (sliceChangeDeriv A ε ε' u) u := by
  have hs := (relativePositionsMap (j := j) A).hasFDerivAt.comp u (hasFDerivAt_interiorSlice ε u)
  have hρ : HasFDerivAt (sliceChangeScale A ε ε') (ε' • (sliceHeight.comp
      ((relativePositionsMap (j := j) A).comp
        ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _))))) u :=
    ((sliceHeight (n := n) (j := j)).hasFDerivAt.comp u hs).const_mul ε'
  have h := ((hasFDerivAt_inv hu).comp u hρ).smul
    ((sliceCoordinates (n := n) (j := j)).hasFDerivAt.comp u hs)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun η => ?_)
  simp only [sliceChangeDeriv, projectiveDeriv, sliceChange, Function.comp_apply, add_apply,
    smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  match_scalars <;> field_simp

/-- The determinant of a unipotent map of the cone. -/
private theorem det_one_add_slice (f : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ]
    (ℝ × ConfigurationVector n j 1)) (hf : ∀ x, f (f x) = 0) :
    LinearMap.det (1 + f) = 1 :=
  det_one_add_of_comp_self_eq_zero f (LinearMap.ext hf)

/-- **The determinant of the change of slices.** -/
theorem det_sliceChangeDeriv (hε : ε * ε = 1) (hε' : ε' * ε' = 1)
    {u : ConfigurationVector n j 1} (hu : sliceChangeScale A ε ε' u ≠ 0) :
    (sliceChangeDeriv A ε ε' u).det *
        sliceChangeScale A ε ε' u ^ (finrank ℝ (ConfigurationVector n j 1) + 1) =
      ε * ε' * LinearMap.det A.toLinearMap ^ (j + 1) := by
  set ρ := sliceChangeScale A ε ε' u with hρ
  set v := sliceChange A ε ε' u with hv
  set DΨ := sliceChangeDeriv A ε ε' u with hD
  set L := (relativePositionsMap (j := j) A).toLinearMap
  let dρ : ConfigurationVector n j 1 →ₗ[ℝ] ℝ :=
    ε' • (sliceHeight.comp ((relativePositionsMap A).comp
      ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)))).toLinearMap
  let Su : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (LinearMap.inr ℝ ℝ _).comp ((LinearMap.fst ℝ ℝ _).smulRight u)
  let Sv : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (LinearMap.inr ℝ ℝ _).comp ((LinearMap.fst ℝ ℝ _).smulRight v)
  let N : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (LinearMap.inl ℝ ℝ _).comp ((ρ⁻¹ • dρ).comp (LinearMap.snd ℝ ℝ _))
  let D : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (ρ • LinearMap.id).prodMap (ρ • DΨ.toLinearMap)
  let M : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    ((interiorSliceEquiv hε').symm.toLinearMap.comp L).comp (interiorSliceEquiv hε).toLinearMap
  have hkey : M * (1 + Su) = (1 + Sv) * (D * (1 + N)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨r, η⟩ := x
    have hx : interiorSliceCone ε (r, η + r • u) =
        r • interiorSlice ε u + interiorSliceCone 0 ((0 : ℝ), η) := by
      rw [← interiorSliceCone_one, ← interiorSliceCone_inr ε, ← map_smul, ← map_add]
      simp [add_comm]
    have hs : relativePositionsMap A (interiorSlice ε u) = ρ • interiorSlice ε' v :=
      (smul_interiorSlice_coordinates hε' hu).symm
    have h1 : (1 + Su) (r, η) = (r, η + r • u) := by simp [Su]
    have h2 : D ((1 + N) (r, η)) = (ρ * r + dρ η, ρ • DΨ η) := by
      simp [N, D, mul_add, ← mul_assoc, mul_inv_cancel₀ hu]
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
    refine (interiorSliceEquiv hε').injective ?_
    show (interiorSliceEquiv hε') ((interiorSliceEquiv hε').symm
      (L (interiorSliceEquiv hε (r, η + r • u)))) = _
    rw [LinearEquiv.apply_symm_apply]
    show relativePositionsMap A (interiorSliceCone ε (r, η + r • u)) =
      interiorSliceCone ε' ((1 + Sv) (ρ * r + dρ η, ρ • DΨ η))
    rw [hx, map_add, map_smul, hs, smul_smul, mul_comm r, ← interiorSliceCone_coordinates hε'
      (relativePositionsMap A (interiorSliceCone 0 ((0 : ℝ), η))), ← interiorSliceCone_one,
      ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp [Sv, dρ]
    · simp only [Sv, dρ, hD, sliceChangeDeriv, projectiveDeriv, ← hρ, ← hv]
      simp [smul_smul, mul_inv_cancel₀ hu, add_smul]
      abel
  have hM : LinearMap.det M = ε * ε' * LinearMap.det A.toLinearMap ^ (j + 1) := by
    let σ : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
      ((ε' * ε) • LinearMap.id).prodMap LinearMap.id
    have hσ : M = σ * ((interiorSliceEquiv hε).symm.toLinearMap.comp
        (L.comp (interiorSliceEquiv hε).toLinearMap)) := LinearMap.ext fun x => by
      show (ε' * sliceHeight (L (interiorSliceEquiv hε x)),
          sliceCoordinates (L (interiorSliceEquiv hε x))) =
        σ (ε * sliceHeight (L (interiorSliceEquiv hε x)),
          sliceCoordinates (L (interiorSliceEquiv hε x)))
      refine Prod.ext ?_ rfl
      simp [σ, ← mul_assoc, mul_assoc ε', hε]
    have hc : LinearMap.det ((interiorSliceEquiv hε).symm.toLinearMap.comp
        (L.comp (interiorSliceEquiv hε).toLinearMap)) = LinearMap.det L := by
      have h := LinearMap.det_conj L (interiorSliceEquiv hε).symm
      rwa [LinearEquiv.symm_symm] at h
    rw [hσ, map_mul, hc, LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_smul,
      LinearMap.det_id, finrank_self, pow_one, mul_one, mul_comm ε' ε]
    congr 1
    exact (LinearMap.det_pi _).trans (by simp)
  have hdet := congrArg LinearMap.det hkey
  rw [map_mul, map_mul, map_mul, det_one_add_slice Su fun x => by simp [Su],
    det_one_add_slice Sv fun x => by simp [Sv], det_one_add_slice N fun x => by simp [N], hM,
    mul_one, mul_one,
    one_mul, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, finrank_self, pow_one,
    mul_one, LinearMap.det_smul] at hdet
  rw [hdet, pow_succ, ContinuousLinearMap.det]
  ring

/-- The injectivity of relative positions survives changes and scales. -/
theorem mem_interiorDomain_sliceChange (hA : Injective A) (hε' : ε' * ε' = 1)
    {u : ConfigurationVector n j 1} (hu : sliceChangeScale A ε ε' u ≠ 0) :
    sliceChange A ε ε' u ∈ interiorDomain ε' ↔ u ∈ interiorDomain ε := by
  have hs := smul_interiorSlice_coordinates hε' (s := relativePositionsMap A (interiorSlice ε u)) hu
  have hrel : ∀ (δ : ℝ) (w : ConfigurationVector n j 1),
      interiorRelative δ w = Fin.cons 0 (interiorSlice δ w) := fun δ w =>
    funext fun i => by
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]
  have hcomp : (fun i => A (interiorRelative ε u i)) =
      fun i => sliceChangeScale A ε ε' u • interiorRelative ε' (sliceChange A ε ε' u) i := by
    funext i
    rw [hrel, hrel]
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · simp
    · simp only [Fin.cons_succ]
      exact (congrFun hs i).symm
  show Injective _ ↔ Injective _
  constructor
  · intro h a c hac
    have := congrFun hcomp a
    exact h (smul_right_injective _ hu ((congrFun hcomp a).symm.trans
      ((congrArg A hac).trans (congrFun hcomp c))))
  · intro h a c hac
    exact h (hA ((congrFun hcomp a).trans ((congrArg (sliceChangeScale A ε ε' u • ·) hac).trans
      (congrFun hcomp c).symm)))

/-- The part of the slice `ε` with changed positions over the slice `ε'`. -/
def sliceChangeDomain (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ε ε' : ℝ) : Set (ConfigurationVector n j 1) :=
  interiorDomain ε ∩ {u | 0 < sliceChangeScale A ε ε' u}

theorem continuous_sliceChangeScale :
    Continuous (sliceChangeScale (j := j) A ε ε') :=
  continuous_const.mul ((sliceHeight.continuous.comp (relativePositionsMap A).continuous).comp
    (continuous_iff_continuousAt.2 fun u => (hasFDerivAt_interiorSlice ε u).continuousAt))

theorem measurableSet_sliceChangeDomain : MeasurableSet (sliceChangeDomain (j := j) A ε ε') :=
  (isOpen_interiorSliceDomain ε).measurableSet.inter
    (isOpen_lt continuous_const continuous_sliceChangeScale).measurableSet

/-- A change and its inverse are inverse to each other on the domains. -/
theorem sliceChange_inverse
    {e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hε : ε * ε = 1) (hε' : ε' * ε' = 1) {u : ConfigurationVector n j 1}
    (hu : u ∈ sliceChangeDomain e ε ε') :
    sliceChange e ε ε' u ∈ sliceChangeDomain e.symm ε' ε ∧
      sliceChange e.symm ε' ε (sliceChange (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) ε ε' u) =
        u := by
  set ρ := sliceChangeScale (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) ε ε' u with hρ
  set v := sliceChange (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) ε ε' u
  have hρ0 : 0 < ρ := hu.2
  have hs : relativePositionsMap (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) (interiorSlice ε u) =
      ρ • interiorSlice ε' v :=
    (smul_interiorSlice_coordinates hε' hρ0.ne').symm
  have hback : relativePositionsMap (e.symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _)
      (interiorSlice ε' v) = ρ⁻¹ • interiorSlice ε u := by
    rw [← inv_smul_smul₀ hρ0.ne' (interiorSlice ε' v), ← hs, map_smul]
    congr 1
    funext i
    simp [relativePositionsMap]
  have hscale :
      sliceChangeScale (e.symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) ε' ε v = ρ⁻¹ := by
    rw [sliceChangeScale, hback, map_smul, ← interiorSliceCone_one, sliceHeight_interiorSliceCone,
      smul_eq_mul, mul_one, mul_left_comm, hε, mul_one]
  refine ⟨⟨(mem_interiorDomain_sliceChange e.injective hε' hρ0.ne').2 hu.1, ?_⟩, ?_⟩
  · show 0 < sliceChangeScale _ ε' ε v
    rw [hscale]
    exact inv_pos.2 hρ0
  · rw [sliceChange, hscale, hback, map_smul, smul_smul, inv_mul_cancel₀ (inv_ne_zero hρ0.ne'),
      one_smul, ← interiorSliceCone_one, sliceCoordinates_interiorSliceCone]

/-- The relative positions with changed height zero are null. -/
theorem volume_sliceChangeScale_eq_zero (hA : Surjective A) (hε : ε * ε = 1) (hε' : ε' ≠ 0) :
    volume {u : ConfigurationVector n j 1 | sliceChangeScale A ε ε' u = 0} = 0 := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  let l : ConfigurationVector n j 1 →ₗ[ℝ] ℝ := (sliceHeight.comp ((relativePositionsMap A).comp
    ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)))).toLinearMap
  let c : ℝ := sliceHeight (relativePositionsMap A (interiorSlice (n := n) (j := j) ε 0))
  have haff : ∀ u, sliceChangeScale A ε ε' u = ε' * (c + l u) := fun u => by
    have h : interiorSlice ε u = interiorSlice ε 0 + interiorSliceCone 0 ((0 : ℝ), u) := by
      rw [← interiorSliceCone_inr ε, ← interiorSliceCone_one, ← interiorSliceCone_one, ← map_add]
      simp
    rw [sliceChangeScale, h, map_add, map_add]
    rfl
  by_cases hl : l = 0
  · have hc : c ≠ 0 := fun hc => by
      obtain ⟨a, ha⟩ := hA (EuclideanSpace.single 0 (1 : ℝ))
      have h0 : ∀ s, sliceHeight (relativePositionsMap (j := j) A s) = 0 := fun s => by
        rw [← interiorSliceCone_coordinates hε s,
          show ((ε * sliceHeight s, sliceCoordinates s) : ℝ × ConfigurationVector n j 1) =
            (ε * sliceHeight s) • ((1 : ℝ), (0 : ConfigurationVector n j 1)) +
              ((0 : ℝ), sliceCoordinates s) by simp,
          map_add, map_smul, interiorSliceCone_one, interiorSliceCone_inr, map_add, map_add,
          map_smul, map_smul]
        change _ • c + l _ = 0
        simp [hc, hl]
      have h1 := h0 fun _ => a
      simp [relativePositionsMap, sliceHeight, ha] at h1
    convert measure_empty (μ := (volume : Measure (ConfigurationVector n j 1)))
    ext u
    simp [haff, hl, hc, hε']
  · obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
      by_contra h
      push Not at h
      exact hl (LinearMap.ext h)
    have heq : {u : ConfigurationVector n j 1 | sliceChangeScale A ε ε' u = 0} =
        (fun u => u + (c / l w) • w) ⁻¹' (l.ker : Set (ConfigurationVector n j 1)) := by
      ext u
      simp [haff, hε', div_mul_cancel₀ _ hw, add_comm c]
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule _ _ fun htop => hl (LinearMap.ker_eq_top.1 htop)

/-- **Changes of slices** keep the difference of the integrals over the two slices up to sign. -/
theorem integral_interiorDomain_change
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {f F : ℝ → ConfigurationVector n j 1 → ℝ}
    (hf : ∀ δ : ℝ, δ * δ = 1 → IntegrableOn (f δ) (interiorDomain δ))
    (hF : ∀ δ δ' : ℝ, δ * δ = 1 → δ' * δ' = 1 →
      ∀ u ∈ sliceChangeDomain (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) δ δ',
        F δ u = (sliceChangeDeriv (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) δ δ' u).det *
          f δ' (sliceChange (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) δ δ' u)) :
    (∫ u in interiorDomain 1, F 1 u) - ∫ u in interiorDomain (-1), F (-1) u =
      (SignType.sign (LinearMap.det
          (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _).toLinearMap) : ℝ) ^ (j + 1) *
        ((∫ u in interiorDomain 1, f 1 u) - ∫ u in interiorDomain (-1), f (-1) u) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  set A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  set B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (e.symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  have hA : LinearMap.det A.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  set s : ℝ := (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) ^ (j + 1)
  -- one piece
  have hpiece : ∀ δ δ' : ℝ, δ * δ = 1 → δ' * δ' = 1 →
      IntegrableOn (F δ) (sliceChangeDomain A δ δ') ∧
        ∫ u in sliceChangeDomain A δ δ', F δ u =
          δ * δ' * s * ∫ v in sliceChangeDomain B δ' δ, f δ' v := by
    intro δ δ' hδ hδ'
    set Z := sliceChangeDomain (j := j) A δ δ'
    have hd : ∀ u ∈ Z, HasFDerivWithinAt (sliceChange A δ δ') (sliceChangeDeriv A δ δ' u) Z u :=
      fun u hu => (hasFDerivAt_sliceChange hu.2.ne').hasFDerivWithinAt
    have hinj : InjOn (sliceChange A δ δ') Z :=
      LeftInvOn.injOn (f₁' := sliceChange B δ' δ) fun u hu => (sliceChange_inverse hδ hδ' hu).2
    have himage : sliceChange A δ δ' '' Z = sliceChangeDomain B δ' δ := by
      refine Subset.antisymm (image_subset_iff.2 fun u hu => (sliceChange_inverse hδ hδ' hu).1)
        fun v hv => ?_
      have h := sliceChange_inverse (e := e.symm) hδ' hδ hv
      rw [ContinuousLinearEquiv.symm_symm] at h
      exact ⟨_, h.1, h.2⟩
    have habs : ∀ u ∈ Z, |(sliceChangeDeriv A δ δ' u).det| • f δ' (sliceChange A δ δ' u) =
        δ * δ' * s * F δ u := fun u hu => by
      have hρ : 0 < sliceChangeScale A δ δ' u ^ (finrank ℝ (ConfigurationVector n j 1) + 1) :=
        pow_pos hu.2 _
      have h := det_sliceChangeDeriv hδ hδ' (A := A) hu.2.ne'
      rw [hF δ δ' hδ hδ' u hu, smul_eq_mul, ← mul_assoc]
      congr 1
      have hsign : ((SignType.sign (LinearMap.det A.toLinearMap) : ℝ)) *
          LinearMap.det A.toLinearMap = |LinearMap.det A.toLinearMap| := sign_mul_self _
      have hδ2 : (δ * δ') * (δ * δ') = 1 := by linear_combination (δ' * δ') * hδ + hδ'
      have h2 : δ * δ' * s * (sliceChangeDeriv A δ δ' u).det *
          sliceChangeScale A δ δ' u ^ (finrank ℝ (ConfigurationVector n j 1) + 1) =
          |LinearMap.det A.toLinearMap| ^ (j + 1) := by
        rw [mul_assoc, h, ← hsign, mul_pow]
        linear_combination (LinearMap.det A.toLinearMap ^ (j + 1) * s) * hδ2
      have habs1 : |δ * δ' * s| = 1 := by
        have hone : |(SignType.sign (LinearMap.det A.toLinearMap) : ℝ)| = 1 := by
          rcases lt_or_gt_of_ne hA with h | h <;> simp [h]
        rw [abs_mul, abs_pow, hone, one_pow, mul_one, ← Real.sqrt_mul_self_eq_abs, hδ2,
          Real.sqrt_one]
      refine (abs_eq_abs.2 (Or.inl rfl) : |(sliceChangeDeriv A δ δ' u).det| = _).trans ?_
      rw [← one_mul |(sliceChangeDeriv A δ δ' u).det|, ← habs1, ← abs_mul]
      refine abs_of_nonneg ?_
      exact nonneg_of_mul_nonneg_left (h2 ▸ by positivity) hρ
    have hZ : MeasurableSet Z := measurableSet_sliceChangeDomain
    have hs2 : (δ * δ' * s) * (δ * δ' * s) = 1 := by
      have hone : (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) *
          (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) = 1 := by
        rcases lt_or_gt_of_ne hA with h | h <;> simp [h]
      have : s * s = 1 := by rw [← mul_pow, hone, one_pow]
      linear_combination (δ' * δ' * s * s) * hδ + (s * s) * hδ' + this
    refine ⟨?_, ?_⟩
    · have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hZ hd hinj
        (f δ')).1 ((hf δ' hδ').mono_set (himage ▸ inter_subset_left))
      refine ((integrableOn_congr_fun habs hZ).1 h1).const_mul (δ * δ' * s) |>.congr
        (Eventually.of_forall fun u => ?_)
      show δ * δ' * s * (δ * δ' * s * F δ u) = F δ u
      rw [← mul_assoc, hs2, one_mul]
    · rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hZ hd hinj,
        setIntegral_congr_fun hZ habs, integral_const_mul, ← mul_assoc, hs2, one_mul]
  -- each slice is cut in two
  have hsplit : ∀ (C : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      Surjective C → ∀ (δ : ℝ), δ * δ = 1 → ∀ g : ConfigurationVector n j 1 → ℝ,
      IntegrableOn g (sliceChangeDomain C δ 1) → IntegrableOn g (sliceChangeDomain C δ (-1)) →
        ∫ u in interiorDomain δ, g u =
          (∫ u in sliceChangeDomain C δ 1, g u) + ∫ u in sliceChangeDomain C δ (-1), g u := by
    intro C hC δ hδ g h1 h2
    have hneg : ∀ u : ConfigurationVector n j 1,
        sliceChangeScale C δ (-1) u = -sliceChangeScale C δ 1 u := fun u => by
      simp [sliceChangeScale]
    have hdisj : Disjoint (sliceChangeDomain (j := j) C δ 1) (sliceChangeDomain C δ (-1)) :=
      disjoint_left.2 fun u hu hu' => by
        have h := hu'.2
        rw [mem_ofPred_eq, hneg] at h
        have h' : 0 < sliceChangeScale C δ 1 u := hu.2
        linarith
    rw [← setIntegral_union hdisj measurableSet_sliceChangeDomain h1 h2]
    refine setIntegral_congr_set ?_
    have hnull : ∀ᵐ u : ConfigurationVector n j 1, sliceChangeScale C δ 1 u ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.1 (volume_sliceChangeScale_eq_zero hC hδ one_ne_zero)
    filter_upwards [hnull] with u hu
    refine propext ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
    rcases lt_or_gt_of_ne hu with h' | h'
    · exact Or.inr ⟨h, show 0 < sliceChangeScale C δ (-1) u by rw [hneg]; linarith⟩
    · exact Or.inl ⟨h, h'⟩
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hfint : ∀ δ δ' : ℝ, δ' * δ' = 1 → IntegrableOn (f δ') (sliceChangeDomain B δ' δ) :=
    fun δ δ' h => (hf δ' h).mono_set inter_subset_left
  rw [hsplit A e.surjective 1 h1 _ (hpiece 1 1 h1 h1).1 (hpiece 1 (-1) h1 h2).1,
    hsplit A e.surjective (-1) h2 _ (hpiece (-1) 1 h2 h1).1 (hpiece (-1) (-1) h2 h2).1,
    hsplit B e.symm.surjective 1 h1 _ (hfint 1 1 h1) (hfint (-1) 1 h1),
    hsplit B e.symm.surjective (-1) h2 _ (hfint 1 (-1) h2) (hfint (-1) (-1) h2),
    (hpiece 1 1 h1 h1).2, (hpiece 1 (-1) h1 h2).2, (hpiece (-1) 1 h2 h1).2,
    (hpiece (-1) (-1) h2 h2).2]
  ring

end BVBFV
