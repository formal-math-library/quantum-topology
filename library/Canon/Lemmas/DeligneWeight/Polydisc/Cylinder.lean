/-
The homotopy formula for forms on a vector space times the line, with a weight.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Integrals along the time of a form on a cylinder

Let `σ` be a smooth form of positive degree on `E × ℝ`.  The integral over the times from `0` to `1`
of `σ (x, t)` with the vector `∂ₜ` inserted in the first place, multiplied by a weight `w t`, is a
form on `E`.  If `σ` is closed, its exterior derivative is the integral of the weight times the time
derivative of the slices of `σ`: for the weight `1` the difference of the slices at the times `1`
and `0`, and for the weight `1 - t` the mean of the slices minus the one at the time `0`.

## Main results

* `FurtherNotions.DeligneWeight.extDeriv_timeIntegral_one`
* `FurtherNotions.DeligneWeight.extDeriv_timeIntegral_mean`
* `FurtherNotions.DeligneWeight.exists_extDeriv_eq_of_homotopy`: pull-backs of a closed form along the
  ends of a homotopy.
* `FurtherNotions.DeligneWeight.exists_extDeriv_eq_mean_sub`: the mean of the pull-backs of a closed
  form along a homotopy.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

/-- The insertion of `∂ₜ` in the first place of a form on `E × ℝ`, restricted to `E`. -/
def insertTime : ((E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] G) →L[ℝ] E [⋀^Fin k]→L[ℝ] G :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)).comp
    ((ContinuousLinearMap.apply ℝ ((E × ℝ) [⋀^Fin k]→L[ℝ] G) ((0, 1) : E × ℝ)).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := G)
        (n := k)).toContinuousLinearMap)

theorem insertTime_apply (σ : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] G) (v : Fin k → E) :
    insertTime σ v = σ (Matrix.vecCons (0, 1) fun i => (v i, 0)) :=
  rfl

/-- The integral along the time of a form on `E × ℝ`, with the weight `w`. -/
def timeIntegral (w : ℝ → ℝ) (σ : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] G) (x : E) :
    E [⋀^Fin k]→L[ℝ] G :=
  ∫ t in (0 : ℝ)..1, w t • insertTime (σ (x, t))

/-- The slice at the time `t` of a form on `E × ℝ`. -/
def slice (σ : E × ℝ → (E × ℝ) [⋀^Fin k]→L[ℝ] G) (t : ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] G :=
  (σ (x, t)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E ℝ)

section Derivative

variable [FiniteDimensional ℝ E] {U : Set E} {W : Set (E × ℝ)} {w : ℝ → ℝ}
  {σ : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] G}

omit [FiniteDimensional ℝ E] in
/-- The integrand of the integral along the time of a smooth form is smooth. -/
theorem contDiffOn_timeIntegrand (hw : ContDiff ℝ ∞ w) (hσ : ContDiffOn ℝ ∞ σ W) :
    ContDiffOn ℝ ∞ (fun y : E × ℝ => w y.2 • insertTime (σ y)) W := by
  have h1 : ContDiffOn ℝ ∞ (fun y : E × ℝ => w y.2) W := (hw.comp contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun y : E × ℝ => insertTime (σ y)) W :=
    (insertTime (E := E) (G := G) (k := k)).contDiff.comp_contDiffOn hσ
  exact h1.smul h2

/-- The integral along the time of a smooth form is smooth. -/
theorem contDiffOn_timeIntegral (hU : IsOpen U) (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hw : ContDiff ℝ ∞ w)
    (hσ : ContDiffOn ℝ ∞ σ W) : ContDiffOn ℝ ∞ (timeIntegral w σ) U :=
  StarConvexPrimitive.contDiffOn_parametric_intervalIntegral hU hW hUW
    (contDiffOn_timeIntegrand hw hσ)

/-- The exterior derivative of the integral along the time of a form is the integral of the time
derivative of the slices minus the exterior derivative with `∂ₜ` inserted. -/
theorem extDeriv_timeIntegral [CompleteSpace G] (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hw : ContDiff ℝ ∞ w)
    (hσ : ContDiffOn ℝ ∞ σ W) {x : E} (hx : x ∈ U) (v : Fin (k + 1) → E) :
    extDeriv (timeIntegral w σ) x v = ∫ t in (0 : ℝ)..1,
      w t • (fderiv ℝ σ (x, t) (0, 1) (fun i => (v i, 0)) - insertTime (extDeriv σ (x, t)) v) := by
  have hfW := contDiffOn_timeIntegrand hw hσ
  have hK := StarConvexPrimitive.hasFDerivAt_intervalIntegral hW (hfW.of_le (by simp)) (hUW x hx)
  set F' : ℝ → E →L[ℝ] E [⋀^Fin k]→L[ℝ] G := fun t =>
    (fderiv ℝ (fun y : E × ℝ => w y.2 • insertTime (σ y)) (x, t)).comp
      (ContinuousLinearMap.inl ℝ E ℝ) with hF'
  have hF'c : ContinuousOn F' (Icc 0 1) :=
    (((hfW.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hW le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn (hUW x hx)).clm_comp
        continuousOn_const
  have hF'v : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (h : E) (u : Fin k → E), F' t h u =
      w t • fderiv ℝ σ (x, t) (h, 0) (Matrix.vecCons (0, 1) fun i => (u i, 0)) := by
    intro t ht h u
    have hd : HasFDerivAt σ (fderiv ℝ σ (x, t)) (x, t) :=
      ((hσ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds (hUW x hx t ht))).hasFDerivAt
    have h1 : HasFDerivAt (fun y : E => σ (y, t))
        ((fderiv ℝ σ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      HasFDerivAt.comp (g := σ) x hd (hasFDerivAt_prodMk_left x t)
    have h1 : HasFDerivAt (fun y : E => insertTime (σ (y, t)))
        ((insertTime (E := E) (G := G) (k := k)).comp
          ((fderiv ℝ σ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))) x :=
      HasFDerivAt.comp (g := insertTime) x (insertTime (E := E) (G := G) (k := k)).hasFDerivAt h1
    have h2 : HasFDerivAt (fun y : E => w t • insertTime (σ (y, t))) (F' t) x :=
      HasFDerivAt.comp (g := fun y : E × ℝ => w y.2 • insertTime (σ y))
        (f := fun y : E => (y, t)) x ((hfW.differentiableOn (by simp)).differentiableAt
          (hW.mem_nhds (hUW x hx t ht))).hasFDerivAt (hasFDerivAt_prodMk_left x t)
    rw [h2.unique (h1.const_smul (w t))]
    rfl
  have hint : IntervalIntegrable F' volume 0 1 := hF'c.intervalIntegrable_of_Icc zero_le_one
  have hev : ∀ (h : E) (u : Fin k → E),
      (∫ t in (0 : ℝ)..1, F' t) h u = ∫ t in (0 : ℝ)..1, F' t h u := fun h u =>
    (((ContinuousAlternatingMap.apply ℝ E G u).comp
      (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] G) h)).intervalIntegral_comp_comm hint).symm
  have hcont : ∀ i : Fin (k + 1), ContinuousOn (fun t => (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℝ) •
      F' t (v i) (Fin.removeNth i v)) (Icc 0 1) := fun i =>
    (continuous_const_smul _).comp_continuousOn
      ((ContinuousAlternatingMap.apply ℝ E G (Fin.removeNth i v)).continuous.comp_continuousOn
        (hF'c.clm_apply continuousOn_const))
  have hfd : fderiv ℝ (timeIntegral w σ) x = ∫ t in (0 : ℝ)..1, F' t := hK.fderiv
  rw [extDeriv, hfd, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [hev, ← Int.cast_smul_eq_zsmul ℝ, ← intervalIntegral.integral_smul]
  rw [← intervalIntegral.integral_finsetSum fun (i : Fin (k + 1)) _ =>
    (hcont i).intervalIntegrable_of_Icc zero_le_one]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hc' := insertTime_apply (extDeriv σ (x, t)) v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ (n := k + 1)] at hc'
  simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_succ,
    Fin.val_succ] at hc'
  have hrem : ∀ i : Fin (k + 1), Fin.removeNth i.succ
      (Matrix.vecCons ((0 : E), (1 : ℝ)) fun i => (v i, (0 : ℝ))) =
        Matrix.vecCons (0, 1) fun j => (Fin.removeNth i v j, 0) := fun i => by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
  have hzero : Fin.removeNth (0 : Fin (k + 2))
      (Matrix.vecCons ((0 : E), (1 : ℝ)) fun i => (v i, (0 : ℝ))) = fun i => (v i, 0) := by
    simp [Fin.removeNth_zero]
  rw [hzero] at hc'
  simp only [hrem, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at hc'
  simp only [hF'v t ht]
  rw [extDeriv, hc', sub_add_cancel_left, neg_neg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul, smul_comm]

/-- The exterior derivative of the integral along the time of a closed form is the integral of the
time derivative of the slices. -/
theorem extDeriv_timeIntegral_of_closed [CompleteSpace G] (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hw : ContDiff ℝ ∞ w)
    (hσ : ContDiffOn ℝ ∞ σ W) (hc : ∀ p ∈ W, extDeriv σ p = 0) {x : E} (hx : x ∈ U)
    (v : Fin (k + 1) → E) :
    extDeriv (timeIntegral w σ) x v = ∫ t in (0 : ℝ)..1,
      w t • fderiv ℝ σ (x, t) (0, 1) fun i => (v i, 0) := by
  rw [extDeriv_timeIntegral hW hUW hw hσ hx]
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [hc _ (hUW x hx t (by simpa using ht)), map_zero, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- The time derivative of the slices of a smooth form. -/
theorem hasDerivAt_slice_apply (hW : IsOpen W) (hσ : ContDiffOn ℝ ∞ σ W) {x : E} {t : ℝ}
    (hx : (x, t) ∈ W) (v : Fin (k + 1) → E) :
    HasDerivAt (fun s => slice σ s x v) (fderiv ℝ σ (x, t) (0, 1) fun i => (v i, 0)) t := by
  have hd : HasFDerivAt σ (fderiv ℝ σ (x, t)) (x, t) :=
    ((hσ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (ContinuousAlternatingMap.apply ℝ (E × ℝ) G fun i => (v i, 0)).hasFDerivAt.comp_hasDerivAt t
    (hd.comp_hasDerivAt t h1)

omit [FiniteDimensional ℝ E] in
/-- The time derivative of the slices of a smooth form is continuous. -/
theorem continuousOn_fderiv_slice (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hσ : ContDiffOn ℝ ∞ σ W) {x : E}
    (hx : x ∈ U) (v : Fin (k + 1) → E) :
    ContinuousOn (fun t => fderiv ℝ σ (x, t) (0, 1) fun i => (v i, 0)) (Icc 0 1) :=
  (ContinuousAlternatingMap.apply ℝ (E × ℝ) G fun i => (v i, 0)).continuous.comp_continuousOn
    ((((hσ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hW le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn (hUW x hx)).clm_apply
        continuousOn_const)

omit [FiniteDimensional ℝ E] in
/-- The exterior derivative of a smooth form is smooth. -/
theorem contDiffOn_extDeriv_of_isOpen {U : Set E} (hU : IsOpen U) {η : E → E [⋀^Fin k]→L[ℝ] G}
    (hη : ContDiffOn ℝ ∞ η U) : ContDiffOn ℝ ∞ (extDeriv η) U :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E G).contDiff.comp_contDiffOn
    (hη.fderiv_of_isOpen hU (by simp))

omit [FiniteDimensional ℝ E] in
/-- The values of a smooth form with `∂ₜ` inserted depend continuously on the time. -/
theorem continuousOn_insertTime (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W)
    (hσ : ContDiffOn ℝ ∞ σ W) {x : E} (hx : x ∈ U) :
    ContinuousOn (fun t => insertTime (σ (x, t))) (Icc 0 1) :=
  (insertTime (E := E) (G := G) (k := k)).continuous.comp_continuousOn
    (hσ.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn (hUW x hx))

omit [FiniteDimensional ℝ E] in
/-- The values of the integral along the time, without a weight. -/
theorem timeIntegral_one_apply [CompleteSpace G] (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W)
    (hσ : ContDiffOn ℝ ∞ σ W) {x : E} (hx : x ∈ U) (v : Fin k → E) :
    timeIntegral (fun _ => 1) σ x v = ∫ t in (0 : ℝ)..1, insertTime (σ (x, t)) v := by
  simp only [timeIntegral, one_smul]
  exact ((ContinuousAlternatingMap.apply ℝ E G v).intervalIntegral_comp_comm
    ((continuousOn_insertTime hUW hσ hx).intervalIntegrable_of_Icc zero_le_one)).symm

/-- **The homotopy formula**: the slices at the times `1` and `0` of a form differ by the exterior
derivative of its integral along the time and the integral of its exterior derivative. -/
theorem extDeriv_timeIntegral_one [CompleteSpace G] (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hσ : ContDiffOn ℝ ∞ σ W) {x : E}
    (hx : x ∈ U) :
    extDeriv (timeIntegral (fun _ => 1) σ) x =
      slice σ 1 x - slice σ 0 x - timeIntegral (fun _ => 1) (extDeriv σ) x := by
  ext v
  have h1 := contDiffOn_extDeriv_of_isOpen hW hσ
  have h3 : ContinuousOn (fun t => insertTime (extDeriv σ (x, t)) v) (Icc 0 1) :=
    (ContinuousAlternatingMap.apply ℝ E G v).continuous.comp_continuousOn
      (continuousOn_insertTime hUW h1 hx)
  have h4 := continuousOn_fderiv_slice hW hUW hσ hx v
  rw [extDeriv_timeIntegral hW hUW contDiff_const hσ hx, ContinuousAlternatingMap.sub_apply,
    timeIntegral_one_apply hUW h1 hx]
  simp only [one_smul]
  rw [intervalIntegral.integral_sub (h4.intervalIntegrable_of_Icc zero_le_one)
    (h3.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_slice_apply hW hσ (hUW x hx t (by simpa using ht)) v)
    (h4.intervalIntegrable_of_Icc zero_le_one), ContinuousAlternatingMap.sub_apply]

omit [FiniteDimensional ℝ E] in
/-- The slices of a smooth form depend continuously on the time. -/
theorem continuousOn_slice (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W)
    (hσ : ContDiffOn ℝ ∞ σ W) {x : E} (hx : x ∈ U) :
    ContinuousOn (fun t => slice σ t x) (Icc 0 1) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      (hσ.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
        (hUW x hx))

/-- The homotopy formula for the mean: the mean of the slices of a closed form over the times from
`0` to `1` differs from the slice at the time `0` by an exterior derivative. -/
theorem extDeriv_timeIntegral_mean [CompleteSpace G] (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W)
    (hσ : ContDiffOn ℝ ∞ σ W) (hc : ∀ p ∈ W, extDeriv σ p = 0) {x : E} (hx : x ∈ U) :
    extDeriv (timeIntegral (fun t => 1 - t) σ) x =
      (∫ t in (0 : ℝ)..1, slice σ t x) - slice σ 0 x := by
  ext v
  have hs : ContinuousOn (fun t => slice σ t x v) (Icc 0 1) :=
    (ContinuousAlternatingMap.apply ℝ E G v).continuous.comp_continuousOn
      (continuousOn_slice hUW hσ hx)
  have h1 : ContinuousOn (fun t : ℝ => (1 - t) • fderiv ℝ σ (x, t) (0, 1) fun i => (v i, 0))
      (Icc 0 1) := ContinuousOn.smul (by fun_prop) (continuousOn_fderiv_slice hW hUW hσ hx v)
  have h2 : ContinuousOn (fun t => (-1 : ℝ) • slice σ t x v) (Icc 0 1) := hs.const_smul (-1 : ℝ)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (1 - t) • slice σ t x v)
    (fun t ht => ((hasDerivAt_id t).const_sub 1).smul
      (hasDerivAt_slice_apply hW hσ (hUW x hx t (by simpa using ht)) v))
    ((h1.add h2).intervalIntegrable_of_Icc zero_le_one)
  have hint := (ContinuousAlternatingMap.apply ℝ E G v).intervalIntegral_comp_comm
    ((continuousOn_slice hUW hσ hx).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  simp only [ContinuousAlternatingMap.apply_apply] at hint
  simp only [id_eq] at h
  rw [intervalIntegral.integral_add (h1.intervalIntegrable_of_Icc zero_le_one)
    (h2.intervalIntegrable_of_Icc zero_le_one)] at h
  simp only [neg_one_smul, intervalIntegral.integral_neg, sub_self, zero_smul, sub_zero, one_smul,
    zero_sub] at h
  rw [extDeriv_timeIntegral_of_closed hW hUW (by fun_prop) hσ hc hx,
    ContinuousAlternatingMap.sub_apply,
    ← hint, eq_sub_iff_add_eq, ← sub_neg_eq_add, ← h]
  abel

omit [FiniteDimensional ℝ E] in
/-- The slices of a form of degree zero differ by the integral of its exterior derivative. -/
theorem slice_sub_slice_eq [CompleteSpace G] {σ : E × ℝ → (E × ℝ) [⋀^Fin 0]→L[ℝ] G} (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hσ : ContDiffOn ℝ ∞ σ W) {x : E}
    (hx : x ∈ U) :
    slice σ 1 x - slice σ 0 x = timeIntegral (fun _ => 1) (extDeriv σ) x := by
  ext v
  have h1 := contDiffOn_extDeriv_of_isOpen hW hσ
  have h3 : ContinuousOn (fun t => insertTime (extDeriv σ (x, t)) v) (Icc 0 1) :=
    (ContinuousAlternatingMap.apply ℝ E G v).continuous.comp_continuousOn
      (continuousOn_insertTime hUW h1 hx)
  rw [timeIntegral_one_apply hUW h1 hx, ContinuousAlternatingMap.sub_apply]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => slice σ t x v)
    (fun t ht => ?_) (h3.intervalIntegrable_of_Icc zero_le_one)).symm
  have ht' := hUW x hx t (by simpa using ht)
  have hd : HasFDerivAt σ (fderiv ℝ σ (x, t)) (x, t) :=
    ((hσ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ht')).hasFDerivAt
  have h4 : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  refine ((ContinuousAlternatingMap.apply ℝ (E × ℝ) G fun i => (v i, 0)).hasFDerivAt
    |>.comp_hasDerivAt t (hd.comp_hasDerivAt t h4)).congr_deriv ?_
  rw [insertTime_apply, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

end Derivative

section Homotopy

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pull-back of a smooth form along a smooth map is smooth. -/
theorem contDiffOn_pullback {U : Set E} {U' : Set F} {f : E → F} {β : F → F [⋀^Fin k]→L[ℝ] G}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfU : MapsTo f U U') (hβ : ContDiffOn ℝ ∞ β U') :
    ContDiffOn ℝ ∞ (fun x => (β (f x)).compContinuousLinearMap (fderiv ℝ f x)) U :=
  Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hβ.comp hf hfU).prodMk (hf.fderiv_of_isOpen hU (by simp)))

/-- The pull-back of a closed form along a smooth map is closed. -/
theorem extDeriv_pullback_eq_zero {U : Set E} {U' : Set F} {f : E → F}
    {β : F → F [⋀^Fin k]→L[ℝ] G} (hU : IsOpen U) (hU' : IsOpen U') (hf : ContDiffOn ℝ ∞ f U)
    (hfU : MapsTo f U U') (hβ : ContDiffOn ℝ ∞ β U') (hc : ∀ y ∈ U', extDeriv β y = 0) {x : E}
    (hx : x ∈ U) :
    extDeriv (fun x => (β (f x)).compContinuousLinearMap (fderiv ℝ f x)) x = 0 := by
  rw [extDeriv_pullback ((hβ.differentiableOn (by simp)).differentiableAt (hU'.mem_nhds (hfU hx)))
    (hf.contDiffAt (hU.mem_nhds hx)) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out), hc _ (hfU hx)]
  ext v
  rfl

variable {U : Set E} {W : Set (E × ℝ)} {U' : Set F} {H : E × ℝ → F}
  {β : F → F [⋀^Fin (k + 1)]→L[ℝ] G}

/-- The slice of the pull-back along a homotopy is the pull-back along the map at that time. -/
theorem slice_pullback (hW : IsOpen W) (hH : ContDiffOn ℝ ∞ H W) {x : E} {t : ℝ}
    (hx : (x, t) ∈ W) :
    slice (fun y => (β (H y)).compContinuousLinearMap (fderiv ℝ H y)) t x =
      (β (H (x, t))).compContinuousLinearMap (fderiv ℝ (fun y => H (y, t)) x) := by
  have h : HasFDerivAt (fun y => H (y, t))
      ((fderiv ℝ H (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    HasFDerivAt.comp (g := H) (f := fun y : E => (y, t)) x
      ((hH.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)).hasFDerivAt
      (hasFDerivAt_prodMk_left x t)
  rw [h.fderiv]
  rfl

variable [FiniteDimensional ℝ E] [CompleteSpace G]

/-- **Homotopy invariance**: the pull-backs of a closed form along the two ends of a smooth homotopy
differ by the exterior derivative of a smooth form. -/
theorem exists_extDeriv_eq_of_homotopy (hU : IsOpen U) (hW : IsOpen W) (hU' : IsOpen U')
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hH : ContDiffOn ℝ ∞ H W)
    (hHU : MapsTo H W U') (hβ : ContDiffOn ℝ ∞ β U') (hc : ∀ y ∈ U', extDeriv β y = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] G, ContDiffOn ℝ ∞ η U ∧ ∀ x ∈ U, extDeriv η x =
      (β (H (x, 1))).compContinuousLinearMap (fderiv ℝ (fun y => H (y, 1)) x) -
        (β (H (x, 0))).compContinuousLinearMap (fderiv ℝ (fun y => H (y, 0)) x) := by
  refine ⟨_, contDiffOn_timeIntegral (w := fun _ => 1) hU hW hUW contDiff_const
    (contDiffOn_pullback hW hH hHU hβ),
    fun x hx => ?_⟩
  have h0 : timeIntegral (fun _ => 1) (extDeriv fun y => (β (H y)).compContinuousLinearMap
      (fderiv ℝ H y)) x = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    simp only [extDeriv_pullback_eq_zero hW hU' hH hHU hβ hc (hUW x hx t (by simpa using ht)),
      map_zero, smul_zero]
  rw [extDeriv_timeIntegral_one hW hUW (contDiffOn_pullback hW hH hHU hβ) hx, h0, sub_zero,
    slice_pullback hW hH (hUW x hx 1 (by simp)), slice_pullback hW hH (hUW x hx 0 (by simp))]

/-- The mean over the times from `0` to `1` of the pull-backs of a closed form along a smooth
homotopy differs from the first of them by the exterior derivative of a smooth form. -/
theorem exists_extDeriv_eq_mean_sub (hU : IsOpen U) (hW : IsOpen W) (hU' : IsOpen U')
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) (hH : ContDiffOn ℝ ∞ H W)
    (hHU : MapsTo H W U') (hβ : ContDiffOn ℝ ∞ β U') (hc : ∀ y ∈ U', extDeriv β y = 0) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] G, ContDiffOn ℝ ∞ η U ∧ ∀ x ∈ U, extDeriv η x =
      (∫ t in (0 : ℝ)..1,
        (β (H (x, t))).compContinuousLinearMap (fderiv ℝ (fun y => H (y, t)) x)) -
        (β (H (x, 0))).compContinuousLinearMap (fderiv ℝ (fun y => H (y, 0)) x) := by
  refine ⟨_, contDiffOn_timeIntegral (w := fun t => 1 - t) hU hW hUW (by fun_prop)
    (contDiffOn_pullback hW hH hHU hβ), fun x hx => ?_⟩
  rw [extDeriv_timeIntegral_mean hW hUW (contDiffOn_pullback hW hH hHU hβ)
    (fun p hp => extDeriv_pullback_eq_zero hW hU' hH hHU hβ hc hp) hx,
    slice_pullback hW hH (hUW x hx 0 (by simp))]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact slice_pullback hW hH (hUW x hx t (by simpa using ht))

end Homotopy

end FurtherNotions.DeligneWeight
