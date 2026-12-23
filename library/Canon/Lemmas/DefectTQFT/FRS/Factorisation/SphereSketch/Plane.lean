/-
The plane of the drawing as the sphere without a point.
-/
import Canon.Lemmas.DefectTQFT.FRS.RoundSpherePair

/-!
# The plane as the sphere without the point `(-1, 0, 0)`

The stereographic chart from `(-1, 0, 0)` carries the plane positively onto the sphere without
this point, the points `(0, ±1)` to the poles.  The translations of the plane extend to
diffeomorphisms of the sphere which fix the missing point.

## Main definitions

* `DefectTQFT.RoundSphere.spherePos`: a point of the sphere as a triple.
* `DefectTQFT.RoundSphere.planePt`, `DefectTQFT.RoundSphere.planeCoord`: the chart and its inverse.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.RoundSphere

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The point of the sphere as a vector of space. -/
def sphereVec (p : S2) : EuclideanSpace ℝ (Fin 3) :=
  (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).1

/-- The vector as a triple. -/
def ofE3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

theorem toE3_ofE3 (v : EuclideanSpace ℝ (Fin 3)) : toE3 (ofE3 v) = v := by
  ext i
  fin_cases i <;> simp [ofE3, toE3_apply]

theorem ofE3_toE3 (p : ℝ × ℝ × ℝ) : ofE3 (toE3 p) = p := by
  simp [ofE3, toE3_apply]

/-- The point of the sphere as a triple. -/
def spherePos (p : S2) : ℝ × ℝ × ℝ :=
  ofE3 (sphereVec p)

theorem contMDiff_spherePos : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ spherePos :=
  ofE3.contDiff.contMDiff.comp ((contMDiff_coe_sphere (n := 2)).of_le le_top)

theorem sqLength_spherePos (p : S2) : sqLength (spherePos p) = 1 := by
  have h : ‖sphereVec p‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).2
  rw [← toE3_ofE3 (sphereVec p), norm_toE3] at h
  exact Real.sqrt_eq_one.1 h

theorem ofSpace_spherePos (p : S2) : ofSpace (spherePos p) = p :=
  Subtype.ext ((val_ofSpace_of_sqLength (sqLength_spherePos p)).trans (toE3_ofE3 _))

theorem spherePos_ofSpace {q : ℝ × ℝ × ℝ} (hq : 0 < sqLength q) :
    spherePos (ofSpace q) = (Real.sqrt (sqLength q))⁻¹ • q := by
  show ofE3 (ofSpace q).1 = _
  rw [val_ofSpace hq, map_smul, ofE3_toE3]

theorem ofSpace_eq_ofSpace {q q' : ℝ × ℝ × ℝ} (hq : 0 < sqLength q) {c : ℝ} (hc : 0 < c)
    (h : q' = c • q) : ofSpace q' = ofSpace q := by
  subst h
  have hl : sqLength (c • q) = c ^ 2 * sqLength q := by
    simp only [sqLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hq' : 0 < sqLength (c • q) := by
    rw [hl]
    positivity
  refine Subtype.ext ?_
  rw [val_ofSpace hq', val_ofSpace hq, map_smul, smul_smul, hl, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hc.le, mul_inv]
  congr 1
  field_simp

/-- A point in space over the point `(a, b)` of the plane. -/
def planeSpace (w : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - w.1 ^ 2 - w.2 ^ 2, 2 * w.1, 2 * w.2)

theorem sqLength_planeSpace (w : ℝ × ℝ) :
    sqLength (planeSpace w) = (1 + w.1 ^ 2 + w.2 ^ 2) ^ 2 := by
  simp only [sqLength, planeSpace]
  ring

theorem sqLength_planeSpace_pos (w : ℝ × ℝ) : 0 < sqLength (planeSpace w) := by
  rw [sqLength_planeSpace]
  positivity

theorem contDiff_planeSpace : ContDiff ℝ ∞ planeSpace := by
  unfold planeSpace
  fun_prop

/-- **The point of the sphere over a point of the plane.** -/
def planePt (w : ℝ × ℝ) : S2 :=
  ofSpace (planeSpace w)

theorem contMDiff_planePt : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ planePt := fun w =>
  (contMDiffAt_ofSpace (sqLength_planeSpace_pos w)).comp w contDiff_planeSpace.contMDiff.contMDiffAt

theorem spherePos_planePt (w : ℝ × ℝ) :
    spherePos (planePt w) = (1 + w.1 ^ 2 + w.2 ^ 2)⁻¹ • planeSpace w := by
  rw [planePt, spherePos_ofSpace (sqLength_planeSpace_pos w), sqLength_planeSpace,
    Real.sqrt_sq (by positivity)]

theorem one_add_spherePos_planePt_pos (w : ℝ × ℝ) : 0 < 1 + (spherePos (planePt w)).1 := by
  rw [spherePos_planePt]
  have h : (0 : ℝ) < 1 + w.1 ^ 2 + w.2 ^ 2 := by positivity
  simp only [planeSpace, Prod.smul_fst, smul_eq_mul]
  field_simp
  linarith

/-- The coordinates in the plane of a point of the sphere. -/
def planeCoord (p : S2) : ℝ × ℝ :=
  (1 + (spherePos p).1)⁻¹ • (spherePos p).2

theorem planeCoord_planePt (w : ℝ × ℝ) : planeCoord (planePt w) = w := by
  have h : (0 : ℝ) < 1 + w.1 ^ 2 + w.2 ^ 2 := by positivity
  rw [planeCoord, spherePos_planePt]
  ext <;> simp only [planeSpace, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

theorem planePt_injective : Function.Injective planePt :=
  Function.LeftInverse.injective planeCoord_planePt

theorem planePt_planeCoord {p : S2} (hp : 0 < 1 + (spherePos p).1) :
    planePt (planeCoord p) = p := by
  have hl := sqLength_spherePos p
  simp only [sqLength] at hl
  conv_rhs => rw [← ofSpace_spherePos p]
  refine ofSpace_eq_ofSpace (by rw [sqLength_spherePos]; exact one_pos)
    (c := 2 / (1 + (spherePos p).1)) (by positivity) ?_
  ext <;> simp only [planeSpace, planeCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp
  linear_combination -hl

theorem contMDiffAt_planeCoord {p : S2} (hp : 0 < 1 + (spherePos p).1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ planeCoord p := by
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => (1 + q.1)⁻¹ • q.2) (spherePos p) :=
    ((contDiffAt_const.add contDiffAt_fst).inv hp.ne').smul contDiffAt_snd
  exact h.contMDiffAt.comp p contMDiff_spherePos.contMDiffAt

/-- The chart has injective differential. -/
theorem injective_mfderiv_planePt (w : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt w) := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) planeCoord (planePt w) :=
    (contMDiffAt_planeCoord (one_add_spherePos_planePt_pos w)).mdifferentiableAt (by simp)
  intro u v e
  have hc : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) planeCoord (planePt w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt w x) = x := fun x => by
    rw [← mfderiv_comp_apply w hd (contMDiff_planePt.mdifferentiableAt (by simp)),
      show planeCoord ∘ planePt = id from funext planeCoord_planePt, mfderiv_id]
    rfl
  rw [← hc u, e, hc]

theorem mfderiv_planePt (w v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (planeSpace w)
        (-(2 * w.1 * v.1) - 2 * w.2 * v.2, 2 * v.1, 2 * v.2) := by
  have hd : HasFDerivAt planeSpace
      (((-(2 * w.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) w := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w := hasFDerivAt_snd
    refine ((((h1.pow 2).const_sub 1).sub (h2.pow 2)).prodMk
      ((h1.const_mul 2).prodMk (h2.const_mul 2))).congr_fderiv ?_
    ext <;> simp
  have h := mfderiv_comp_apply w ((contMDiffAt_ofSpace (sqLength_planeSpace_pos w)).mdifferentiableAt
    (by simp)) hd.hasMFDerivAt.mdifferentiableAt v
  refine h.trans ?_
  rw [hd.hasMFDerivAt.mfderiv]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show -(2 * w.1) * v.1 - 2 * w.2 * v.2 = _
    ring
  · rfl
  · rfl

/-- The linear part of a translation. -/
def translateSpace (c : ℝ × ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 - (c.1 * q.2.1 + c.2 * q.2.2) - (c.1 ^ 2 + c.2 ^ 2) / 2 * (1 + q.1),
    q.2.1 + c.1 * (1 + q.1), q.2.2 + c.2 * (1 + q.1))

theorem translateSpace_planeSpace (c w : ℝ × ℝ) :
    translateSpace c ((1 + w.1 ^ 2 + w.2 ^ 2)⁻¹ • planeSpace w) =
      (1 + w.1 ^ 2 + w.2 ^ 2)⁻¹ • planeSpace (w + c) := by
  have h : (0 : ℝ) < 1 + w.1 ^ 2 + w.2 ^ 2 := by positivity
  ext <;> simp only [translateSpace, planeSpace, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add] <;> field_simp <;> ring

theorem translateSpace_missing (c : ℝ × ℝ) : translateSpace c (-1, 0, 0) = (-1, 0, 0) := by
  simp [translateSpace]

theorem eq_missing {p : S2} (hp : ¬0 < 1 + (spherePos p).1) : spherePos p = (-1, 0, 0) := by
  have hl := sqLength_spherePos p
  simp only [sqLength] at hl
  have h1 : (spherePos p).1 = -1 := by
    nlinarith [sq_nonneg (spherePos p).2.1, sq_nonneg (spherePos p).2.2, not_lt.1 hp]
  refine Prod.ext h1 (Prod.ext ?_ ?_) <;> dsimp only <;>
    nlinarith [sq_nonneg (spherePos p).2.1, sq_nonneg (spherePos p).2.2]

theorem sqLength_translateSpace_pos (c : ℝ × ℝ) (p : S2) :
    0 < sqLength (translateSpace c (spherePos p)) := by
  by_cases hp : 0 < 1 + (spherePos p).1
  · rw [← planePt_planeCoord hp, spherePos_planePt, translateSpace_planeSpace]
    have h : sqLength ((1 + (planeCoord p).1 ^ 2 + (planeCoord p).2 ^ 2)⁻¹ •
        planeSpace (planeCoord p + c)) = ((1 + (planeCoord p).1 ^ 2 + (planeCoord p).2 ^ 2)⁻¹) ^ 2 *
          sqLength (planeSpace (planeCoord p + c)) := by
      simp only [sqLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h]
    exact mul_pos (by positivity) (sqLength_planeSpace_pos _)
  · rw [eq_missing hp, translateSpace_missing]
    norm_num [sqLength]

/-- The translation on the sphere. -/
def translateFun (c : ℝ × ℝ) (p : S2) : S2 :=
  ofSpace (translateSpace c (spherePos p))

/-- **Translations extend to the sphere.** -/
theorem translateFun_planePt (c w : ℝ × ℝ) : translateFun c (planePt w) = planePt (w + c) := by
  rw [translateFun, spherePos_planePt, translateSpace_planeSpace]
  exact ofSpace_eq_ofSpace (sqLength_planeSpace_pos _) (by positivity) rfl

theorem translateFun_missing (c : ℝ × ℝ) {p : S2} (hp : ¬0 < 1 + (spherePos p).1) :
    translateFun c p = p := by
  conv_rhs => rw [← ofSpace_spherePos p]
  rw [translateFun, eq_missing hp, translateSpace_missing]

theorem translateFun_translateFun (c c' : ℝ × ℝ) (p : S2) :
    translateFun c (translateFun c' p) = translateFun (c' + c) p := by
  by_cases hp : 0 < 1 + (spherePos p).1
  · rw [← planePt_planeCoord hp, translateFun_planePt, translateFun_planePt, translateFun_planePt,
      add_assoc]
  · rw [translateFun_missing c' hp, translateFun_missing c hp, translateFun_missing _ hp]

theorem translateFun_zero (p : S2) : translateFun 0 p = p := by
  simp [translateFun, translateSpace, ofSpace_spherePos]

theorem contMDiff_translateFun :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun z : (ℝ × ℝ) × S2 => translateFun z.1 z.2 := by
  intro z
  have h : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => translateSpace q.1 q.2 := by
    unfold translateSpace
    fun_prop
  exact (contMDiffAt_ofSpace (sqLength_translateSpace_pos z.1 z.2)).comp z
    (h.contMDiff.contMDiffAt.comp z
      (contMDiffAt_fst.prodMk_space (contMDiff_spherePos.contMDiffAt.comp z contMDiffAt_snd)))

theorem contMDiff_translateFun_right (c : ℝ × ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (translateFun c) := by
  intro p
  have h : ContDiff ℝ ∞ (translateSpace c) := by
    unfold translateSpace
    fun_prop
  exact (contMDiffAt_ofSpace (sqLength_translateSpace_pos c p)).comp p
    (h.contMDiff.contMDiffAt.comp p contMDiff_spherePos.contMDiffAt)

/-- The poles in the plane. -/
theorem planePt_pole (b : Bool) : planePt (0, if b then 1 else -1) = RoundSheets.polePt b := by
  rw [RoundSheets.polePt_eq]
  cases b <;> norm_num [planePt, planeSpace, heightSign]

end DefectTQFT.RoundSphere

end
