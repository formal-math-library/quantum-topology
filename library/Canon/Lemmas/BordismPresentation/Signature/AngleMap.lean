/-
The map of the half plane onto the quadrant which straightens a corner.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Straightening a corner

The closed half plane `h ≥ 0` is carried onto the closed quadrant by a map which keeps the
distance from the origin, is linear on every ray, and is the identity in the cone `4 |h| ≤ a`
around the positive axis and the quarter turn `(a, h) ↦ (h, -a)` in the cone `a ≤ -4 |h|` around
the negative one.  Away from the origin it is a diffeomorphism.  A ray of slope `1 / t` goes to
the ray of slope `exp (cornerSlope t)`.

## Main definitions

* `BordismPresentation.Signature.cornerSlope`: the logarithmic slope of the image of a ray.
* `BordismPresentation.Signature.cornerMap`, `BordismPresentation.Signature.cornerUnfold`: the
  map and its inverse.
* `BordismPresentation.Signature.cornerMapDomain`,
  `BordismPresentation.Signature.cornerUnfoldDomain`: open sets on which they are smooth; they
  contain the points other than the origin of the half plane and of the quadrant.

## Main results

* `cornerMap_of_le`, `cornerMap_of_le_neg`: the two cones.
* `cornerUnfold_cornerMap`, `cornerMap_cornerUnfold`: the maps are mutually inverse.
* `contDiffOn_cornerMap`, `contDiffOn_cornerUnfold`, `continuousOn_cornerMap`,
  `continuousOn_cornerUnfold`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Signature

/-! ### The slopes -/

/-- The logarithm of the slope of the image of the ray of slope `1 / t`: it is `-t / 4` for
`|t| ≤ 3` and `-log |t|`, with the sign of `t`, for `|t| ≥ 4`. -/
def cornerSlope (t : ℝ) : ℝ :=
  -(t / 4) + Real.smoothTransition (t - 3) * (t / 4 - Real.log t) +
    Real.smoothTransition (-t - 3) * (t / 4 + Real.log t)

theorem cornerSlope_neg (t : ℝ) : cornerSlope (-t) = -cornerSlope t := by
  simp only [cornerSlope, Real.log_neg_eq_log, neg_neg]
  ring

theorem cornerSlope_of_four_le {t : ℝ} (ht : 4 ≤ t) : cornerSlope t = -Real.log t := by
  rw [cornerSlope, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem cornerSlope_of_le_neg_four {t : ℝ} (ht : t ≤ -4) : cornerSlope t = Real.log t := by
  have h := cornerSlope_neg t
  rw [cornerSlope_of_four_le (by linarith : 4 ≤ -t), Real.log_neg_eq_log] at h
  linarith

theorem cornerSlope_eventuallyEq_linear {t : ℝ} (ht : |t| < 3) :
    cornerSlope =ᶠ[𝓝 t] fun s => -(s / 4) := by
  filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds (show t ∈ abs ⁻¹' Iio 3 from ht)]
    with s hs
  have hs' := abs_lt.1 (show |s| < 3 from hs)
  rw [cornerSlope, Real.smoothTransition.zero_of_nonpos (by linarith [hs'.2]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hs'.1])]
  ring

theorem contDiff_cornerSlope : ContDiff ℝ ∞ cornerSlope := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · exact ((contDiff_id.div_const 4).neg).contDiffAt.congr_of_eventuallyEq
      (cornerSlope_eventuallyEq_linear (by norm_num))
  · have hlog : ContDiffAt ℝ ∞ Real.log t := Real.contDiffAt_log.2 ht
    have hd : ContDiffAt ℝ ∞ (fun s : ℝ => s / 4) t := (contDiff_id.div_const 4).contDiffAt
    exact (hd.neg.add ((Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffAt.mul (hd.sub hlog))).add
        ((Real.smoothTransition.contDiff.comp
          (contDiff_id.neg.sub contDiff_const)).contDiffAt.mul (hd.add hlog))

theorem deriv_cornerSlope_neg (t : ℝ) : deriv cornerSlope t < 0 := by
  wlog ht : 0 ≤ t generalizing t with H
  · have h : deriv (fun s => cornerSlope (-s)) t = deriv (fun s => -cornerSlope s) t :=
      congrArg (deriv · t) (funext cornerSlope_neg)
    rw [deriv_comp_neg, deriv.fun_neg] at h
    linarith [H (-t) (by linarith [not_le.1 ht])]
  rcases lt_or_ge t 3 with h3 | h3
  · rw [(cornerSlope_eventuallyEq_linear (abs_lt.2 ⟨by linarith, h3⟩)).deriv_eq]
    norm_num [deriv.fun_neg]
  rcases lt_or_ge 4 t with h4 | h4
  · have he : cornerSlope =ᶠ[𝓝 t] fun s => -Real.log s :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h4) fun s hs => cornerSlope_of_four_le hs.le
    rw [he.deriv_eq, deriv.fun_neg, Real.deriv_log]
    exact neg_lt_zero.2 (inv_pos.2 (by linarith))
  have he : cornerSlope =ᶠ[𝓝 t]
      fun s => -(s / 4) + Real.smoothTransition (s - 3) * (s / 4 - Real.log s) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi 0 from lt_of_lt_of_le three_pos h3)]
      with s hs
    rw [cornerSlope,
      Real.smoothTransition.zero_of_nonpos (x := -s - 3) (by linarith [mem_Ioi.1 hs])]
    ring
  have hd4 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by
    simpa using (hasDerivAt_id t).div_const 4
  have hS : HasDerivAt (fun s => Real.smoothTransition (s - 3))
      (deriv Real.smoothTransition (t - 3)) t := by
    simpa using ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (t - 3)).hasDerivAt.comp_sub_const t 3
  rw [((hd4.neg.add (hS.mul (hd4.sub (Real.hasDerivAt_log (by linarith)))))
    |>.congr_of_eventuallyEq he).deriv]
  have hS0 : 0 ≤ deriv Real.smoothTransition (t - 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hlog : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  simp only [Pi.sub_apply]
  have h1 : deriv Real.smoothTransition (t - 3) * (t / 4 - Real.log t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hS0 (by linarith)
  have ht0 : (0 : ℝ) < t⁻¹ := inv_pos.2 (by linarith)
  have h2 := Real.smoothTransition.le_one (t - 3)
  have h3' := Real.smoothTransition.nonneg (t - 3)
  rcases eq_or_lt_of_le h2 with h | h
  · rw [h]
    linarith
  · nlinarith

theorem strictAnti_cornerSlope : StrictAnti cornerSlope :=
  strictAnti_of_deriv_neg deriv_cornerSlope_neg

theorem surjective_cornerSlope : Function.Surjective cornerSlope := by
  refine contDiff_cornerSlope.continuous.surjective' ?_ ?_
  · refine Tendsto.congr' ?_ ((Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop))
    filter_upwards [eventually_le_atBot (-4 : ℝ)] with s hs
    rw [cornerSlope_of_le_neg_four hs, Function.comp_apply, Real.log_neg_eq_log]
  · refine Tendsto.congr' ?_ (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
    rw [cornerSlope_of_four_le hs, Function.comp_apply]

/-- The homeomorphism `t ↦ cornerSlope (-t)` of the line. -/
def cornerSlopeHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun t => cornerSlope (-t))
    (fun _ _ h => strictAnti_cornerSlope (neg_lt_neg h))
    (surjective_cornerSlope.comp neg_surjective)).toHomeomorph

/-- The inverse of `BordismPresentation.Signature.cornerSlope`. -/
def cornerSlopeInv (y : ℝ) : ℝ := -cornerSlopeHomeomorph.symm y

@[simp]
theorem cornerSlope_cornerSlopeInv (y : ℝ) : cornerSlope (cornerSlopeInv y) = y :=
  cornerSlopeHomeomorph.apply_symm_apply y

@[simp]
theorem cornerSlopeInv_cornerSlope (t : ℝ) : cornerSlopeInv (cornerSlope t) = t :=
  strictAnti_cornerSlope.injective (cornerSlope_cornerSlopeInv _)

theorem contDiff_cornerSlopeInv : ContDiff ℝ ∞ cornerSlopeInv := by
  refine (cornerSlopeHomeomorph.contDiff_symm_deriv
    (f' := fun t => -deriv cornerSlope (-t)) (fun t => ?_) (fun t => ?_)
    (contDiff_cornerSlope.comp contDiff_neg)).neg
  · exact (neg_pos.2 (deriv_cornerSlope_neg (-t))).ne'
  · have h : HasDerivAt cornerSlope (deriv cornerSlope (-t)) (-t) :=
      (contDiff_cornerSlope.differentiable (by simp) (-t)).hasDerivAt
    exact (h.comp t (hasDerivAt_neg t)).congr_deriv (mul_neg_one _)

/-! ### The map and its inverse -/

/-- The map of the half plane onto the quadrant: it keeps the distance from the origin, and
sends the ray through `(t, 1)` to the ray through `(1, exp (cornerSlope t))`. -/
def cornerMap (z : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < z.2 then
    (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) /
        Real.sqrt (1 + Real.exp (cornerSlope (z.1 / z.2)) ^ 2),
      Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.exp (cornerSlope (z.1 / z.2)) /
        Real.sqrt (1 + Real.exp (cornerSlope (z.1 / z.2)) ^ 2))
  else if 0 ≤ z.1 then z else (z.2, -z.1)

/-- The inverse map, of the quadrant onto the half plane. -/
def cornerUnfold (w : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < w.1 ∧ 0 < w.2 then
    (Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * cornerSlopeInv (Real.log (w.2 / w.1)) /
        Real.sqrt (1 + cornerSlopeInv (Real.log (w.2 / w.1)) ^ 2),
      Real.sqrt (w.1 ^ 2 + w.2 ^ 2) /
        Real.sqrt (1 + cornerSlopeInv (Real.log (w.2 / w.1)) ^ 2))
  else if w.2 ≤ 0 then w else (-w.2, w.1)

/-- A square root which turns up when slopes are read on the unit circle. -/
theorem sqrt_one_add_div_sq {a h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 + (a / h) ^ 2) = Real.sqrt (a ^ 2 + h ^ 2) / h := by
  have h2 : 1 + (a / h) ^ 2 = (a ^ 2 + h ^ 2) / h ^ 2 := by
    field_simp
    ring
  rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]

theorem cornerMap_of_nonpos {z : ℝ × ℝ} (hz : z.2 ≤ 0) :
    cornerMap z = if 0 ≤ z.1 then z else (z.2, -z.1) :=
  if_neg hz.not_gt

/-- In the cone around the positive axis the map is the identity. -/
theorem cornerMap_of_le {z : ℝ × ℝ} (hz : 4 * |z.2| ≤ z.1) : cornerMap z = z := by
  obtain ⟨a, h⟩ := z
  have ha : 0 ≤ a := le_trans (by positivity) hz
  rcases le_or_gt h 0 with hh | hh
  · rw [cornerMap_of_nonpos hh, if_pos ha]
  have ha4 : 4 * h ≤ a := by rwa [abs_of_pos hh] at hz
  have hapos : 0 < a := by linarith
  have he : Real.exp (cornerSlope (a / h)) = h / a := by
    rw [cornerSlope_of_four_le ((le_div_iff₀ hh).2 ha4), Real.exp_neg,
      Real.exp_log (div_pos hapos hh), inv_div]
  have hr : Real.sqrt (a ^ 2 + h ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hapos 2) (sq_nonneg h))).ne'
  simp only [cornerMap, if_pos hh, he, sqrt_one_add_div_sq hapos, add_comm (h ^ 2) (a ^ 2)]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- In the cone around the negative axis the map is the quarter turn. -/
theorem cornerMap_of_le_neg {z : ℝ × ℝ} (hz : z.1 ≤ -(4 * |z.2|)) :
    cornerMap z = (z.2, -z.1) := by
  obtain ⟨a, h⟩ := z
  have ha : a ≤ 0 := hz.trans (neg_nonpos.2 (by positivity))
  rcases le_or_gt h 0 with hh | hh
  · rw [cornerMap_of_nonpos hh]
    split_ifs with ha'
    · have ha0 : a = 0 := le_antisymm ha ha'
      have hh0 : h = 0 := abs_eq_zero.1 (by
        have h1 : a ≤ -(4 * |h|) := hz
        linarith [abs_nonneg h])
      simp [ha0, hh0]
    · rfl
  have ha4 : a ≤ -(4 * h) := by rwa [abs_of_pos hh] at hz
  have hapos : 0 < -a := by linarith
  have he : Real.exp (cornerSlope (a / h)) = -a / h := by
    rw [cornerSlope_of_le_neg_four ((div_le_iff₀ hh).2 (by linarith)),
      ← Real.log_neg_eq_log, Real.exp_log (by rw [← neg_div]; exact div_pos hapos hh), neg_div]
  have hr : Real.sqrt (a ^ 2 + h ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg a) (pow_pos hh 2))).ne'
  simp only [cornerMap, if_pos hh, he, sqrt_one_add_div_sq hh, neg_sq]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- In the cone around the first axis the inverse is the identity. -/
theorem cornerUnfold_of_le {w : ℝ × ℝ} (hw : 4 * |w.2| ≤ w.1) : cornerUnfold w = w := by
  obtain ⟨s, t⟩ := w
  have hs : 0 ≤ s := le_trans (by positivity) hw
  rcases le_or_gt t 0 with ht | ht
  · exact (if_neg fun h => ht.not_gt h.2).trans (if_pos ht)
  have hs4 : 4 * t ≤ s := by rwa [abs_of_pos ht] at hw
  have hspos : 0 < s := by linarith
  have he : cornerSlopeInv (Real.log (t / s)) = s / t := by
    refine strictAnti_cornerSlope.injective ?_
    rw [cornerSlope_cornerSlopeInv, cornerSlope_of_four_le ((le_div_iff₀ ht).2 hs4),
      Real.log_div ht.ne' hspos.ne', Real.log_div hspos.ne' ht.ne', neg_sub]
  have hr : Real.sqrt (s ^ 2 + t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hspos 2) (sq_nonneg t))).ne'
  simp only [cornerUnfold, if_pos (And.intro hspos ht), he, sqrt_one_add_div_sq ht]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- In the cone around the second axis the inverse is the quarter turn back. -/
theorem cornerUnfold_of_le' {w : ℝ × ℝ} (hw : 4 * |w.1| ≤ w.2) :
    cornerUnfold w = (-w.2, w.1) := by
  obtain ⟨s, t⟩ := w
  have ht : 0 ≤ t := le_trans (by positivity) hw
  rcases le_or_gt s 0 with hs | hs
  · refine (if_neg fun h => hs.not_gt h.1).trans ?_
    split_ifs with ht'
    · have ht0 : t = 0 := le_antisymm ht' ht
      have hs0 : s = 0 := abs_eq_zero.1 (by
        have h1 : 4 * |s| ≤ t := hw
        linarith [abs_nonneg s])
      simp [ht0, hs0]
    · rfl
  have ht4 : 4 * s ≤ t := by rwa [abs_of_pos hs] at hw
  have htpos : 0 < t := by linarith
  have he : cornerSlopeInv (Real.log (t / s)) = -(t / s) := by
    refine strictAnti_cornerSlope.injective ?_
    rw [cornerSlope_cornerSlopeInv, cornerSlope_of_le_neg_four
      (neg_le_neg ((le_div_iff₀ hs).2 ht4)), Real.log_neg_eq_log]
  have hr : Real.sqrt (t ^ 2 + s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos htpos 2) (sq_nonneg s))).ne'
  simp only [cornerUnfold, if_pos (And.intro hs htpos), he, neg_sq, sqrt_one_add_div_sq hs,
    add_comm (s ^ 2) (t ^ 2)]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- The map carries the half plane into the quadrant. -/
theorem cornerMap_nonneg {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    0 ≤ (cornerMap z).1 ∧ 0 ≤ (cornerMap z).2 := by
  by_cases h : 0 < z.2
  · simp only [cornerMap, if_pos h]
    constructor <;> positivity
  · rw [cornerMap_of_nonpos (not_lt.1 h)]
    split_ifs with ha
    · exact ⟨ha, hz⟩
    · exact ⟨hz, (neg_pos.2 (not_le.1 ha)).le⟩

/-- The inverse carries the quadrant into the half plane. -/
theorem cornerUnfold_snd_nonneg {w : ℝ × ℝ} (hs : 0 ≤ w.1) (ht : 0 ≤ w.2) :
    0 ≤ (cornerUnfold w).2 := by
  by_cases h : 0 < w.1 ∧ 0 < w.2
  · simp only [cornerUnfold, if_pos h]
    positivity
  · simp only [cornerUnfold, if_neg h]
    split_ifs
    · exact ht
    · exact hs

/-- The map keeps the distance from the origin. -/
theorem sq_cornerMap (z : ℝ × ℝ) :
    (cornerMap z).1 ^ 2 + (cornerMap z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  by_cases h : 0 < z.2
  · simp only [cornerMap, if_pos h]
    set e := Real.exp (cornerSlope (z.1 / z.2))
    have he : (0 : ℝ) < 1 + e ^ 2 := by positivity
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt (by positivity)]
    field_simp
  · rw [cornerMap_of_nonpos (not_lt.1 h)]
    split_ifs
    · rfl
    · ring

/-- The inverse keeps the distance from the origin. -/
theorem sq_cornerUnfold (w : ℝ × ℝ) :
    (cornerUnfold w).1 ^ 2 + (cornerUnfold w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  by_cases h : 0 < w.1 ∧ 0 < w.2
  · simp only [cornerUnfold, if_pos h]
    set e := cornerSlopeInv (Real.log (w.2 / w.1))
    have he : (0 : ℝ) < 1 + e ^ 2 := by positivity
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · simp only [cornerUnfold, if_neg h]
    split_ifs
    · rfl
    · ring

/-- On the half plane the inverse undoes the map. -/
theorem cornerUnfold_cornerMap {z : ℝ × ℝ} (hz : 0 ≤ z.2) : cornerUnfold (cornerMap z) = z := by
  obtain ⟨a, h⟩ := z
  rcases (show (0 : ℝ) ≤ h from hz).eq_or_lt with hh | hh
  · subst hh
    rcases le_or_gt 0 a with ha | ha
    · rw [cornerMap_of_le (by simpa using ha), cornerUnfold_of_le (by simpa using ha)]
    · rw [cornerMap_of_le_neg (by simpa using ha.le), cornerUnfold_of_le' (by simpa using ha.le)]
      simp
  simp only [cornerMap, if_pos hh]
  set e := Real.exp (cornerSlope (a / h)) with hedef
  set r := Real.sqrt (a ^ 2 + h ^ 2) with hrdef
  set q := Real.sqrt (1 + e ^ 2) with hqdef
  have hr : 0 < r := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg a) (pow_pos hh 2))
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have he : 0 < e := Real.exp_pos _
  have hlog : Real.log (r * e / q / (r / q)) = cornerSlope (a / h) := by
    rw [show r * e / q / (r / q) = e by field_simp, hedef, Real.log_exp]
  have hrad : Real.sqrt ((r / q) ^ 2 + (r * e / q) ^ 2) = r := by
    rw [show (r / q) ^ 2 + (r * e / q) ^ 2 = r ^ 2 * ((1 + e ^ 2) / q ^ 2) by ring,
      show (1 + e ^ 2) / q ^ 2 = 1 by
        rw [hqdef, Real.sq_sqrt (by positivity), div_self (by positivity)],
      mul_one, Real.sqrt_sq hr.le]
  simp only [cornerUnfold, if_pos (And.intro (div_pos hr hq) (div_pos (mul_pos hr he) hq)), hlog,
    hrad, cornerSlopeInv_cornerSlope, sqrt_one_add_div_sq hh, ← hrdef]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- On the quadrant the map undoes the inverse. -/
theorem cornerMap_cornerUnfold {w : ℝ × ℝ} (hs : 0 ≤ w.1) (ht : 0 ≤ w.2) :
    cornerMap (cornerUnfold w) = w := by
  obtain ⟨s, t⟩ := w
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with h | h
  · subst h
    rw [cornerUnfold_of_le (by simpa using hs), cornerMap_of_le (by simpa using hs)]
  rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with h' | h'
  · subst h'
    rw [cornerUnfold_of_le' (by simpa using h.le), cornerMap_of_le_neg (by simpa using h.le)]
    simp
  simp only [cornerUnfold, if_pos (And.intro h' h)]
  set u := cornerSlopeInv (Real.log (t / s)) with hudef
  set r := Real.sqrt (s ^ 2 + t ^ 2) with hrdef
  set q := Real.sqrt (1 + u ^ 2) with hqdef
  have hr : 0 < r := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg s) (pow_pos h 2))
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hslope : cornerSlope (r * u / q / (r / q)) = Real.log (t / s) := by
    rw [show r * u / q / (r / q) = u by field_simp, hudef, cornerSlope_cornerSlopeInv]
  have hrad : Real.sqrt ((r * u / q) ^ 2 + (r / q) ^ 2) = r := by
    rw [show (r * u / q) ^ 2 + (r / q) ^ 2 = r ^ 2 * ((1 + u ^ 2) / q ^ 2) by ring,
      show (1 + u ^ 2) / q ^ 2 = 1 by
        rw [hqdef, Real.sq_sqrt (by positivity), div_self (by positivity)],
      mul_one, Real.sqrt_sq hr.le]
  simp only [cornerMap, if_pos (div_pos hr hq), hslope, hrad, Real.exp_log (div_pos h h'),
    sqrt_one_add_div_sq h', add_comm (t ^ 2) (s ^ 2), ← hrdef]
  refine Prod.ext ?_ ?_ <;> field_simp

/-! ### Smoothness -/

/-- An open set which contains the half plane without the origin and on which the map is
smooth. -/
def cornerMapDomain : Set (ℝ × ℝ) := {z | 0 < z.2 ∨ 4 * |z.2| < |z.1|}

/-- An open set which contains the quadrant without the origin and on which the inverse is
smooth. -/
def cornerUnfoldDomain : Set (ℝ × ℝ) :=
  {w | (0 < w.1 ∧ 0 < w.2) ∨ 4 * |w.2| < w.1 ∨ 4 * |w.1| < w.2}

theorem isOpen_cornerMapDomain : IsOpen cornerMapDomain :=
  (isOpen_lt continuous_const continuous_snd).union
    (isOpen_lt (continuous_snd.abs.const_mul 4) continuous_fst.abs)

theorem isOpen_cornerUnfoldDomain : IsOpen cornerUnfoldDomain :=
  ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)).union
      ((isOpen_lt (continuous_snd.abs.const_mul 4) continuous_fst).union
        (isOpen_lt (continuous_fst.abs.const_mul 4) continuous_snd))

theorem mem_cornerMapDomain {z : ℝ × ℝ} (hz : 0 ≤ z.2) (h0 : z ≠ 0) : z ∈ cornerMapDomain := by
  rcases hz.eq_or_lt with h | h
  · refine Or.inr ?_
    rw [← h, abs_zero, mul_zero, abs_pos]
    exact fun ha => h0 (Prod.ext ha h.symm)
  · exact Or.inl h

theorem mem_cornerUnfoldDomain {w : ℝ × ℝ} (hs : 0 ≤ w.1) (ht : 0 ≤ w.2) (h0 : w ≠ 0) :
    w ∈ cornerUnfoldDomain := by
  rcases hs.eq_or_lt with h | h
  · refine Or.inr (Or.inr ?_)
    rw [← h, abs_zero, mul_zero]
    exact ht.lt_of_ne fun h' => h0 (Prod.ext h.symm h'.symm)
  rcases ht.eq_or_lt with h' | h'
  · exact Or.inr (Or.inl (by rwa [← h', abs_zero, mul_zero]))
  · exact Or.inl ⟨h, h'⟩

/-- The origin is the only point at distance zero from itself. -/
theorem eq_zero_of_sq_add_sq {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 = 0) : z = 0 := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at h
  exact Prod.ext h.1 h.2

theorem cornerMap_ne_zero {z : ℝ × ℝ} (h0 : z ≠ 0) : cornerMap z ≠ 0 := fun h =>
  h0 (eq_zero_of_sq_add_sq (by simpa [h] using (sq_cornerMap z).symm))

theorem cornerUnfold_ne_zero {w : ℝ × ℝ} (h0 : w ≠ 0) : cornerUnfold w ≠ 0 := fun h =>
  h0 (eq_zero_of_sq_add_sq (by simpa [h] using (sq_cornerUnfold w).symm))

theorem contDiffOn_cornerMap : ContDiffOn ℝ ∞ cornerMap cornerMapDomain := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases hz with hz | hz
  · have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) z :=
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz 2)).ne'
    have he : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.exp (cornerSlope (p.1 / p.2))) z :=
      (contDiff_cornerSlope.contDiffAt.comp z
        (contDiffAt_fst.div contDiffAt_snd hz.ne')).exp
    have hq : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => Real.sqrt (1 + Real.exp (cornerSlope (p.1 / p.2)) ^ 2)) z :=
      (contDiffAt_const.add (he.pow 2)).sqrt (by positivity)
    refine ((hr.div hq (by positivity)).prodMk ((hr.mul he).div hq (by positivity))
      ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with p hp
    exact if_pos hp
  rcases le_or_gt 0 z.1 with ha | ha
  · rw [abs_of_nonneg ha] at hz
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_snd.abs.const_mul 4) continuous_fst).mem_nhds hz]
      with p hp
    exact cornerMap_of_le (le_of_lt hp)
  · rw [abs_of_neg ha] at hz
    refine (contDiffAt_snd.prodMk contDiffAt_fst.neg).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_snd.abs.const_mul 4) continuous_fst.neg).mem_nhds hz]
      with p hp
    exact cornerMap_of_le_neg (le_neg.1 (le_of_lt hp))

theorem contDiffOn_cornerUnfold : ContDiffOn ℝ ∞ cornerUnfold cornerUnfoldDomain := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  rcases hw with ⟨hs, ht⟩ | hw | hw
  · have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) w :=
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht 2)).ne'
    have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cornerSlopeInv (Real.log (p.2 / p.1))) w :=
      contDiff_cornerSlopeInv.contDiffAt.comp w
        ((contDiffAt_snd.div contDiffAt_fst hs.ne').log (div_pos ht hs).ne')
    have hq : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => Real.sqrt (1 + cornerSlopeInv (Real.log (p.2 / p.1)) ^ 2)) w :=
      (contDiffAt_const.add (hu.pow 2)).sqrt (by positivity)
    refine (((hr.mul hu).div hq (by positivity)).prodMk (hr.div hq (by positivity))
      ).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hs, ht⟩] with p hp
    exact if_pos hp
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_snd.abs.const_mul 4) continuous_fst).mem_nhds hw]
      with p hp
    exact cornerUnfold_of_le (le_of_lt hp)
  · refine (contDiffAt_snd.neg.prodMk contDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_fst.abs.const_mul 4) continuous_snd).mem_nhds hw]
      with p hp
    exact cornerUnfold_of_le' (le_of_lt hp)

/-- A map of the plane which keeps the distance from the origin is continuous at the origin. -/
theorem continuousAt_zero_of_sq_eq {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ z, (f z).1 ^ 2 + (f z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2) : ContinuousAt f 0 := by
  have h0 : f 0 = 0 := eq_zero_of_sq_add_sq (by simpa using hf 0)
  rw [ContinuousAt, h0]
  refine squeeze_zero_norm (a := fun z : ℝ × ℝ => 2 * ‖z‖) (fun z => ?_) ?_
  · have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    have hb : z.1 ^ 2 + z.2 ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2, norm_nonneg z]
    refine max_le (abs_le_of_sq_le_sq ?_ (by positivity))
      (abs_le_of_sq_le_sq ?_ (by positivity))
    · nlinarith [hf z, sq_nonneg (f z).2]
    · nlinarith [hf z, sq_nonneg (f z).1]
  · simpa using (continuous_norm.const_mul 2).tendsto (0 : ℝ × ℝ)

/-- The map is continuous on the half plane. -/
theorem continuousOn_cornerMap : ContinuousOn cornerMap {z | 0 ≤ z.2} := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact (continuousAt_zero_of_sq_eq sq_cornerMap).continuousWithinAt
  · exact (contDiffOn_cornerMap.continuousOn.continuousAt
      (isOpen_cornerMapDomain.mem_nhds (mem_cornerMapDomain hz h0))).continuousWithinAt

/-- The inverse is continuous on the quadrant. -/
theorem continuousOn_cornerUnfold : ContinuousOn cornerUnfold {w | 0 ≤ w.1 ∧ 0 ≤ w.2} := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | h0
  · exact (continuousAt_zero_of_sq_eq sq_cornerUnfold).continuousWithinAt
  · exact (contDiffOn_cornerUnfold.continuousOn.continuousAt
      (isOpen_cornerUnfoldDomain.mem_nhds (mem_cornerUnfoldDomain hw.1 hw.2 h0))).continuousWithinAt

end BordismPresentation.Signature

end
