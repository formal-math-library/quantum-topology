import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscPositions
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Two marks in a cylinder

Times of the cylinder `Z × [0, 1]` used to cut two balls out of it: a change of time that is the
identity near `0` and stays below `1/8`, the time at which it cuts, and a time about `1/2` that is
linear near the origin; and positive charts of the cylinder about two points of its middle level,
the last coordinate of the first running down and of the second up.

## Main definitions

* `Canon.PuncturedCylinder.thinTime`, `cutTime`, `seamTime`, `midTime`, and with values in the
  interval `thinInterval`, `seamInterval`, `midInterval`;
* `Canon.PuncturedCylinder.chart`, `Canon.PuncturedCylinder.Marks` and its `chartFst`, `chartSnd`.

## Main results

* `Canon.PuncturedCylinder.exists_marks`: marks at two distinct points.
-/

noncomputable section

open Set Function Filter Module Topology Metric
open scoped Manifold ContDiff

namespace Canon.PuncturedCylinder

open Canon.Manifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Times -/

/-- An increasing time below `1/8` that is the identity near `0`. -/
def thinTime (t : ℝ) : ℝ := collarProfile (4 * t) / 4

/-- The time at which the cylinder is cut. -/
def cutTime : ℝ := thinTime 1

/-- The time along the two-sided collar of the cut level. -/
def seamTime (s : ℝ) : ℝ := thinTime (1 - collarProfile (-s))

theorem contDiff_thinTime : ContDiff ℝ ∞ thinTime :=
  (contDiff_collarProfile.comp (contDiff_const.mul contDiff_id)).div_const 4

theorem deriv_thinTime_pos (t : ℝ) : 0 < deriv thinTime t := by
  have h : HasDerivAt thinTime (deriv collarProfile (4 * t) * 4 / 4) t :=
    ((differentiable_collarProfile _).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul 4)).div_const 4
  rw [h.deriv]
  linarith [deriv_collarProfile_pos (4 * t)]

theorem strictMono_thinTime : StrictMono thinTime := strictMono_of_deriv_pos deriv_thinTime_pos

theorem thinTime_of_le {t : ℝ} (ht : t ≤ 1 / 64) : thinTime t = t := by
  rw [thinTime, collarProfile_of_le (by linarith)]
  ring

@[simp]
theorem thinTime_zero : thinTime 0 = 0 := thinTime_of_le (by norm_num)

theorem thinTime_lt (t : ℝ) : thinTime t < 1 / 8 := by
  have := collarProfile_lt_half (4 * t)
  rw [thinTime]
  linarith

theorem thinTime_pos {t : ℝ} (ht : 0 < t) : 0 < thinTime t :=
  thinTime_zero.symm.trans_lt (strictMono_thinTime ht)

theorem contDiff_seamTime : ContDiff ℝ ∞ seamTime :=
  contDiff_thinTime.comp (contDiff_const.sub (contDiff_collarProfile.comp contDiff_neg))

theorem deriv_seamTime_pos (s : ℝ) : 0 < deriv seamTime s := by
  have hin : HasDerivAt (fun s ↦ 1 - collarProfile (-s)) (deriv collarProfile (-s)) s := by
    simpa using ((differentiable_collarProfile _).hasDerivAt.comp s (hasDerivAt_id s).neg).const_sub 1
  have h : HasDerivAt seamTime
      (deriv thinTime (1 - collarProfile (-s)) * deriv collarProfile (-s)) s :=
    (contDiff_thinTime.differentiable (by simp) _).hasDerivAt.comp s hin
  rw [h.deriv]
  exact mul_pos (deriv_thinTime_pos _) (deriv_collarProfile_pos _)

theorem strictMono_seamTime : StrictMono seamTime := strictMono_of_deriv_pos deriv_seamTime_pos

theorem seamTime_zero : seamTime 0 = cutTime := by
  simp [seamTime, cutTime, collarProfile_zero]

theorem cutTime_le_seamTime_iff {s : ℝ} : cutTime ≤ seamTime s ↔ 0 ≤ s := by
  rw [← seamTime_zero, strictMono_seamTime.le_iff_le]

theorem seamTime_mem (s : ℝ) : seamTime s ∈ Ioo (0 : ℝ) (1 / 8) :=
  ⟨thinTime_pos (by linarith [collarProfile_lt_half (-s)]), thinTime_lt _⟩

theorem seamTime_mem_Ioo (s : ℝ) : seamTime s ∈ Ioo (0 : ℝ) 1 :=
  ⟨(seamTime_mem s).1, (seamTime_mem s).2.trans (by norm_num)⟩

theorem cutTime_mem : cutTime ∈ Ioo (0 : ℝ) (1 / 8) := seamTime_zero ▸ seamTime_mem 0

/-- A bounded change of variable that is the identity on `[-4, 4]`. -/
def squash (y : ℝ) : ℝ :=
  -(64 * collarProfile (-(64 * collarProfile (y / 64)) / 64))

theorem squash_of_mem {y : ℝ} (hy : |y| ≤ 4) : squash y = y := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  rw [squash, collarProfile_of_le (by linarith : y / 64 ≤ 1 / 16),
    collarProfile_of_le (by linarith)]
  ring

theorem squash_mem (y : ℝ) : squash y ∈ Ioo (-32 : ℝ) 32 := by
  have h₁ := collarProfile_lt_half (y / 64)
  have h₂ := collarProfile_lt_half (-(64 * collarProfile (y / 64)) / 64)
  have h₃ : collarProfile (-(1 / 2)) < collarProfile (-(64 * collarProfile (y / 64)) / 64) :=
    strictMono_collarProfile (by linarith)
  rw [collarProfile_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 16)] at h₃
  constructor <;> (rw [squash]; linarith)

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  (contDiff_const.mul (contDiff_collarProfile.comp ((contDiff_const.mul
    (contDiff_collarProfile.comp (contDiff_id.div_const _))).neg.div_const _))).neg

theorem deriv_squash_pos (y : ℝ) : 0 < deriv squash y := by
  have h₁ : HasDerivAt (fun y ↦ -(64 * collarProfile (y / 64)) / 64)
      (-(64 * (deriv collarProfile (y / 64) * (1 / 64))) / 64) y :=
    ((((differentiable_collarProfile _).hasDerivAt.comp y
      ((hasDerivAt_id y).div_const 64)).const_mul 64).neg).div_const 64
  have h := ((((differentiable_collarProfile _).hasDerivAt.comp y h₁).const_mul 64)).neg
  rw [show deriv squash y = _ from h.deriv]
  nlinarith [mul_pos (deriv_collarProfile_pos (y / 64))
    (deriv_collarProfile_pos (-(64 * collarProfile (y / 64)) / 64))]

/-- The time along the last axis of a mark. -/
def midTime (y : ℝ) : ℝ := 1 / 2 + squash y / 128

theorem contDiff_midTime : ContDiff ℝ ∞ midTime :=
  contDiff_const.add (contDiff_squash.div_const _)

theorem midTime_mem (y : ℝ) : midTime y ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h₁, h₂⟩ := squash_mem y
  constructor <;> (rw [midTime]; linarith)

theorem midTime_mem_Ioo (y : ℝ) : midTime y ∈ Ioo (0 : ℝ) 1 :=
  ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans (midTime_mem y).1,
    (midTime_mem y).2.trans (by norm_num)⟩

theorem midTime_of_mem {y : ℝ} (hy : |y| ≤ 4) : midTime y = 1 / 2 + y / 128 := by
  rw [midTime, squash_of_mem hy]

theorem deriv_midTime_pos (y : ℝ) : 0 < deriv midTime y := by
  have h : HasDerivAt midTime (deriv squash y / 128) y :=
    ((contDiff_squash.differentiable (by simp) y).hasDerivAt.div_const 128).const_add (1 / 2)
  rw [h.deriv]
  exact div_pos (deriv_squash_pos y) (by norm_num)

theorem strictMono_midTime : StrictMono midTime := strictMono_of_deriv_pos deriv_midTime_pos

/-- The thin time on the interval. -/
def thinInterval (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨thinTime t, thinTime_zero.symm.trans_le (strictMono_thinTime.monotone t.2.1),
    (thinTime_lt _).le.trans (by norm_num)⟩

@[simp]
theorem coe_thinInterval (t : Icc (0 : ℝ) 1) : (thinInterval t : ℝ) = thinTime t := rfl

theorem injective_thinInterval : Injective thinInterval := fun _ _ h ↦
  Subtype.ext (strictMono_thinTime.injective (Subtype.ext_iff.1 h))

theorem contMDiff_thinInterval : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ thinInterval := by
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : Icc (0 : ℝ) 1 ↦ thinTime t :=
    contDiff_thinTime.contMDiff.comp contMDiff_subtypeVal_Icc
  exact contMDiff_iff_comp_subtypeVal_Icc.2 ⟨h.continuous.subtype_mk _, h⟩

theorem isOrientationPreserving_thinInterval :
    IsOrientationPreserving (ManifoldOrientation.Icc 0 1) (ManifoldOrientation.Icc 0 1)
      thinInterval := fun t ↦
  PreservesOrientationAt.of_comp_left (isOrientationPreserving_intervalVal _)
    ((preservesOrientationAt_line_of_deriv_pos (g := thinTime) (deriv_thinTime_pos _)).comp
      (isOrientationPreserving_intervalVal t)
      (contDiff_thinTime.differentiable (by simp) _).mdifferentiableAt
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero))
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    (contMDiff_thinInterval.mdifferentiableAt (by simp))

theorem isLocalDiffeomorphAt_thinInterval {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ thinInterval t := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
    (Icc_isInteriorPoint_interior ht) (Icc_isInteriorPoint_interior ?_) univ_mem
    contMDiff_thinInterval.contMDiffOn (isOrientationPreserving_thinInterval t).bijective
  rw [coe_thinInterval]
  exact ⟨thinTime_pos ht.1, (thinTime_lt _).trans (by norm_num)⟩

/-- The time along the collar of the cut level, in the interval. -/
def seamInterval (s : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨seamTime s, Ioo_subset_Icc_self (seamTime_mem_Ioo s)⟩

@[simp]
theorem coe_seamInterval (s : ℝ) : (seamInterval s : ℝ) = seamTime s := rfl

/-- The time along the last axis of a mark, in the interval. -/
def midInterval (y : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨midTime y, Ioo_subset_Icc_self (midTime_mem_Ioo y)⟩

@[simp]
theorem coe_midInterval (y : ℝ) : (midInterval y : ℝ) = midTime y := rfl

theorem contMDiff_seamInterval : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ seamInterval :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨contDiff_seamTime.continuous.subtype_mk _, contDiff_seamTime.contMDiff⟩

theorem contMDiff_midInterval : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ midInterval :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨contDiff_midTime.continuous.subtype_mk _, contDiff_midTime.contMDiff⟩

/-- A smooth map of the line into the interval is positive if its values grow. -/
theorem isOrientationPreserving_interval {f : ℝ → Icc (0 : ℝ) 1}
    (hf : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ f) (hd : ∀ y, 0 < deriv (fun u ↦ (f u : ℝ)) y) :
    IsOrientationPreserving ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) f := fun y ↦
  PreservesOrientationAt.of_comp_left (isOrientationPreserving_intervalVal _)
    (preservesOrientationAt_line_of_deriv_pos (hd y))
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    (hf.mdifferentiableAt (by simp))

theorem isOrientationPreserving_seamInterval :
    IsOrientationPreserving ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) seamInterval :=
  isOrientationPreserving_interval contMDiff_seamInterval deriv_seamTime_pos

theorem isOrientationPreserving_midInterval :
    IsOrientationPreserving ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) midInterval :=
  isOrientationPreserving_interval contMDiff_midInterval deriv_midTime_pos

theorem isLocalDiffeomorph_seamInterval :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡∂ 1) ∞ seamInterval := fun s ↦
  isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image BoundarylessManifold.isInteriorPoint
    (Icc_isInteriorPoint_interior (seamTime_mem_Ioo s)) univ_mem contMDiff_seamInterval.contMDiffOn
    (isOrientationPreserving_seamInterval s).bijective

/-! ### Charts -/

/-- The first two coordinates, the second of them times `ε`. -/
def planePart (ε : ℝ) : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[v 0, ε * v 1]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
theorem planePart_apply (ε : ℝ) (v : E3) : planePart ε v = !₂[v 0, ε * v 1] := rfl

/-- The last coordinate times `ε`. -/
def linePart (ε : ℝ) : E3 →L[ℝ] ℝ := ε • EuclideanSpace.proj (2 : Fin 3)

@[simp]
theorem linePart_apply (ε : ℝ) (v : E3) : linePart ε v = ε * v 2 := rfl

/-- The two parts together are positive coordinates of space. -/
theorem preservesOrientation_parts {ε : ℝ} (hε : ε ≠ 0) :
    PreservesOrientation ((planePart ε).prod (linePart ε)).toLinearMap (euclideanOrientation 3)
      (prodOrientation (euclideanOrientation 2) realOrientation) := by
  have hrank : finrank ℝ (E2 × ℝ) = finrank ℝ E3 := by simp
  have hone : PreservesOrientation ((planePart 1).prod (linePart 1)).toLinearMap
      (euclideanOrientation 3) (prodOrientation (euclideanOrientation 2) realOrientation) := by
    have hinj : Injective ((planePart 1).prod (linePart 1)).toLinearMap := fun v w h ↦ by
      have h₀ := congrArg (fun q : E2 × ℝ ↦ q.1 0) h
      have h₁ := congrArg (fun q : E2 × ℝ ↦ q.1 1) h
      have h₂ := congrArg Prod.snd h
      ext i
      fin_cases i <;> simp_all
    refine preservesOrientation_of_isPositiveFrame
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank.symm).1 hinj⟩
      (isPositiveFrame_orientation_self _) hrank ?_
    convert (isPositiveFrame_prodOrientation_iff (euclideanOrientation 2) realOrientation _ _).2
      (.inl ⟨isPositiveFrame_orientation_self _, isPositiveFrame_orientation_self _⟩) using 1
    funext i
    obtain ⟨j | j, rfl⟩ := (prodFrameEquiv E2 ℝ).surjective i
    · obtain ⟨k, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).surjective j
      have hk : Fin.cast hrank (prodFrameEquiv E2 ℝ (Sum.inl (finCongr
          (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm k))) =
            finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm k.castSucc :=
        Fin.ext (by simp [prodFrameEquiv])
      rw [frameMap, prodFrame, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, hk]
      refine Prod.ext (PiLp.ext fun l ↦ ?_) ?_
      · fin_cases k <;> fin_cases l <;> simp
      · fin_cases k <;> simp
    · obtain ⟨k, rfl⟩ := (finCongr (finrank_self ℝ).symm).surjective j
      have hk : Fin.cast hrank (prodFrameEquiv E2 ℝ (Sum.inr (finCongr (finrank_self ℝ).symm k))) =
          finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2 :=
        Fin.ext (by simp [prodFrameEquiv])
      rw [frameMap, prodFrame, comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, hk]
      exact Prod.ext (PiLp.ext fun l ↦ by fin_cases l <;> simp) (by simp)
  let A : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v ↦ !₂[v 0, ε * v 1, ε * v 2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hA : PreservesOrientation A (euclideanOrientation 3) (euclideanOrientation 3) := by
    rw [preservesOrientation_self_iff_det_pos,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simpa [LinearMap.toMatrix_apply, A] using mul_self_pos.2 hε
  convert hA.comp hone using 1
  ext v <;> simp [A]

variable (Z : ClosedOrientedManifold 2)

/-- Two disjoint positive discs in a surface. -/
structure Marks where
  /-- The first disc. -/
  fst : EuclideanSpace ℝ (Fin 2) → Z.carrier
  /-- The second disc. -/
  snd : EuclideanSpace ℝ (Fin 2) → Z.carrier
  contMDiff_fst : ContMDiff (𝓡 2) (𝓡 2) ∞ fst
  contMDiff_snd : ContMDiff (𝓡 2) (𝓡 2) ∞ snd
  injective_fst : Injective fst
  injective_snd : Injective snd
  disjoint : Disjoint (range fst) (range snd)
  positive_fst : IsOrientationPreserving (standardOrientation 2) Z.orientation fst
  positive_snd : IsOrientationPreserving (standardOrientation 2) Z.orientation snd

variable {Z}

/-- Two distinct points are the centres of marks. -/
theorem exists_marks {a b : Z.carrier} (hab : a ≠ b) :
    ∃ D : Marks Z, D.fst 0 = a ∧ D.snd 0 = b := by
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation hab
  obtain ⟨j, hj, hji, hjU, hj0, hjp, -⟩ := exists_positive_disc Z.orientation hU ha
    (w := EuclideanSpace.single 0 1) (by simp)
  obtain ⟨k, hk, hki, hkV, hk0, hkp, -⟩ := exists_positive_disc Z.orientation hV hb
    (w := EuclideanSpace.single 0 1) (by simp)
  refine ⟨⟨j, k, hj.contMDiff, hk.contMDiff, hji, hki, hUV.mono hjU hkV, fun x ↦ ?_, fun x ↦ ?_⟩,
    hj0, hk0⟩
  · exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ ↦ (hj.contMDiff y).of_le (by simp))
      (fun y _ ↦ bijective_differential (hj y) (by simp)) (mem_univ 0) hjp (mem_univ x)
  · exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ ↦ (hk.contMDiff y).of_le (by simp))
      (fun y _ ↦ bijective_differential (hk y) (by simp)) (mem_univ 0) hkp (mem_univ x)

/-- The chart of the cylinder on a disc, with the last coordinate running in the direction `ε`. -/
def chart (χ : E2 → Z.carrier) (ε : ℝ) (v : E3) : Z.carrier × Icc (0 : ℝ) 1 :=
  (χ (planePart ε v), midInterval (linePart ε v))

theorem chart_fst (χ : E2 → Z.carrier) (ε : ℝ) (v : E3) :
    (chart χ ε v).1 = χ (planePart ε v) := rfl

theorem coe_chart_snd (χ : E2 → Z.carrier) (ε : ℝ) (v : E3) :
    ((chart χ ε v).2 : ℝ) = midTime (ε * v 2) := rfl

variable {χ : E2 → Z.carrier} {ε : ℝ}

theorem injective_chart (hχ : Injective χ) (hε : ε ≠ 0) : Injective (chart χ ε) := fun v w h ↦ by
  have h₁ : planePart ε v = planePart ε w := hχ (congrArg Prod.fst h)
  have h₂ : midTime (ε * v 2) = midTime (ε * w 2) := by
    rw [← coe_chart_snd χ, h, coe_chart_snd]
  have h₂' := mul_left_cancel₀ hε (strictMono_midTime.injective h₂)
  have h₁₀ : v 0 = w 0 := by simpa using congrArg (fun u : E2 ↦ u 0) h₁
  have h₁₁ : v 1 = w 1 := by simpa [hε] using congrArg (fun u : E2 ↦ u 1) h₁
  ext i
  fin_cases i <;> assumption

theorem isOrientationPreserving_chart (hχs : ContMDiff (𝓡 2) (𝓡 2) ∞ χ)
    (hχo : IsOrientationPreserving (standardOrientation 2) Z.orientation χ) (hε : ε ≠ 0) :
    IsOrientationPreserving (standardOrientation 3) Z.cylinderOrientation (chart χ ε) := fun v ↦ by
  have hχd : MDifferentiableAt (𝓡 2) (𝓡 2) χ (planePart ε v) := hχs.mdifferentiableAt (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) midInterval (linePart ε v) :=
    contMDiff_midInterval.mdifferentiableAt (by simp)
  have hL : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) (fun v ↦ (planePart ε v, linePart ε v)) v
      ((planePart ε).prod (linePart ε)) :=
    (planePart ε).hasFDerivAt.hasMFDerivAt.prodMk (linePart ε).hasFDerivAt.hasMFDerivAt
  have hLo : PreservesOrientationAt (standardOrientation 3)
      ((standardOrientation 2).prod ManifoldOrientation.real)
      (fun v ↦ (planePart ε v, linePart ε v)) v := by
    show PreservesOrientation (differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) _ v).toLinearMap _ _
    rw [differential, hL.mfderiv]
    exact preservesOrientation_parts hε
  exact PreservesOrientationAt.comp (f := fun v ↦ (planePart ε v, linePart ε v))
    (PreservesOrientationAt.prodMap (hχo _) (isOrientationPreserving_midInterval _) hχd hmd) hLo
    (hχd.prodMap hmd) hL.mdifferentiableAt

theorem isLocalDiffeomorph_chart (hχs : ContMDiff (𝓡 2) (𝓡 2) ∞ χ)
    (hχo : IsOrientationPreserving (standardOrientation 2) Z.orientation χ) (hε : ε ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (chart χ ε) := fun v ↦ by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
    BoundarylessManifold.isInteriorPoint ?_ univ_mem
    ((hχs.comp (planePart ε).contMDiff).prodMk
      (contMDiff_midInterval.comp (linePart ε).contMDiff)).contMDiffOn
    (isOrientationPreserving_chart hχs hχo hε v).bijective
  show chart χ ε v ∈ (collarModel 2).interior (Z.carrier × Icc (0 : ℝ) 1)
  rw [ModelWithCorners.interior_prod]
  exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior (midTime_mem_Ioo _)⟩

namespace Marks

variable (D : Marks Z)

/-- The chart at the first mark, its last coordinate running down. -/
def chartFst : EuclideanSpace ℝ (Fin 3) → Z.carrier × Icc (0 : ℝ) 1 := chart D.fst (-1)

/-- The chart at the second mark, its last coordinate running up. -/
def chartSnd : EuclideanSpace ℝ (Fin 3) → Z.carrier × Icc (0 : ℝ) 1 := chart D.snd 1

theorem coe_chartFst_snd (v : E3) : ((D.chartFst v).2 : ℝ) = midTime (-(v 2)) := by
  rw [chartFst, coe_chart_snd, neg_one_mul]

theorem coe_chartSnd_snd (v : E3) : ((D.chartSnd v).2 : ℝ) = midTime (v 2) := by
  rw [chartSnd, coe_chart_snd, one_mul]

theorem injective_chartFst : Injective D.chartFst :=
  injective_chart D.injective_fst (by norm_num)

theorem injective_chartSnd : Injective D.chartSnd :=
  injective_chart D.injective_snd one_ne_zero

theorem chartFst_ne_chartSnd (v w : E3) : D.chartFst v ≠ D.chartSnd w := fun h ↦
  disjoint_left.1 D.disjoint ⟨_, congrArg Prod.fst h⟩ ⟨_, rfl⟩

theorem isLocalDiffeomorph_chartFst :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ D.chartFst :=
  isLocalDiffeomorph_chart D.contMDiff_fst D.positive_fst (by norm_num)

theorem isLocalDiffeomorph_chartSnd :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ D.chartSnd :=
  isLocalDiffeomorph_chart D.contMDiff_snd D.positive_snd one_ne_zero

theorem isOrientationPreserving_chartFst :
    IsOrientationPreserving (standardOrientation 3) Z.cylinderOrientation D.chartFst :=
  isOrientationPreserving_chart D.contMDiff_fst D.positive_fst (by norm_num)

theorem isOrientationPreserving_chartSnd :
    IsOrientationPreserving (standardOrientation 3) Z.cylinderOrientation D.chartSnd :=
  isOrientationPreserving_chart D.contMDiff_snd D.positive_snd one_ne_zero

end Marks

end Canon.PuncturedCylinder

end
