/-
The squeezed diagonal: the middle curve of the surgery triangle in a torus.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The middle curve of the surgery triangle

In the torus with the meridian `v = 0` and the longitude `u = 0` the middle curve of the surgery
triangle lies next to the union of the two.  It is the image of the line `u + v = c` under the
square of a diffeomorphism of the circle `ℝ/ℤ` that squeezes all of it outside the short interval
about `1/2` into the `ε`-neighbourhood of `0`.  The image is the graph of one decreasing function.
Off the neighbourhood of the origin this function is `C¹`-small, so that the middle curve crosses
the lower circles once next to each of their crossings with the meridian and with the longitude.

## Main results

* `FloerAnalysis.Surgery.squeeze_of_abs_le`: the squeezed part.
* `FloerAnalysis.Surgery.strictMono_squeeze`, `FloerAnalysis.Surgery.squeezeHomeo`: the
  diffeomorphism.
* `FloerAnalysis.Surgery.diagonalHeight_small`: the curve is flat off the origin.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

/-- The step of width `2 η` about `1/2`. -/
def middleStep (η s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 1 / 2 + η) / (2 * η))

/-- The map of the line, commuting with `s ↦ s + 1`, that multiplies the points next to the
integers by `ε`. -/
def squeeze (η ε s : ℝ) : ℝ :=
  ε * s + (1 - ε) * (⌊s⌋ + middleStep η (Int.fract s))

variable {η ε : ℝ}

/-- Before the short interval the step is zero. -/
theorem middleStep_eq_zero (hη : 0 < η) {s : ℝ} (h : s ≤ 1 / 2 - η) : middleStep η s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- After the short interval the step is one. -/
theorem middleStep_eq_one (hη : 0 < η) {s : ℝ} (h : 1 / 2 + η ≤ s) : middleStep η s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step is smooth. -/
theorem contDiff_middleStep : ContDiff ℝ ∞ (middleStep η) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)

/-- The step does not fall. -/
theorem monotone_middleStep (hη : 0 < η) : Monotone (middleStep η) := fun x y h =>
  Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))

/-- Inside the short interval the step rises. -/
theorem deriv_middleStep_pos (hη : 0 < η) {s : ℝ} (h : |s - 1 / 2| < η) :
    0 < deriv (middleStep η) s := by
  rw [abs_lt] at h
  have hd : HasDerivAt (middleStep η)
      (deriv Real.smoothTransition ((s - 1 / 2 + η) / (2 * η)) * (1 / (2 * η))) s :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      _).hasDerivAt.comp s ((((hasDerivAt_id s).sub_const (1 / 2)).add_const η).div_const (2 * η))
  rw [hd.deriv]
  refine mul_pos (Real.deriv_smoothTransition_pos (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith))) (by positivity)

variable (hη : 0 < η) (hη' : η < 1 / 2)

include hη hη'

/-- The squeeze in the interval about `[m, m + 1]` that stops short of the next steps. -/
theorem squeeze_eq {s : ℝ} {m : ℤ} (h : s ∈ Ioo ((m : ℝ) - (1 / 2 - η)) (m + 1 + (1 / 2 - η))) :
    squeeze η ε s = ε * s + (1 - ε) * (m + middleStep η (s - m)) := by
  have h1 : m - 1 ≤ ⌊s⌋ := Int.le_floor.2 (by push_cast; linarith [h.1])
  have h2 : ⌊s⌋ ≤ m + 1 := Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; linarith [h.2]))
  have hfl := Int.floor_le s
  have hlt := Int.lt_floor_add_one s
  rw [squeeze]
  congr 2
  rcases (show ⌊s⌋ = m - 1 ∨ ⌊s⌋ = m ∨ ⌊s⌋ = m + 1 by omega) with e | e | e <;>
    simp only [Int.fract, e] at hfl hlt ⊢ <;> push_cast at hfl hlt ⊢
  · rw [middleStep_eq_one hη (by linarith [h.1]), middleStep_eq_zero hη (by linarith)]
    ring
  · rw [middleStep_eq_zero hη (by linarith [h.2]), middleStep_eq_one hη (by linarith)]
    ring

/-- Next to the integers the squeeze multiplies by `ε`. -/
theorem squeeze_of_abs_le {s : ℝ} {m : ℤ} (h : |s - m| < 1 / 2 - η) :
    squeeze η ε s = m + ε * (s - m) := by
  rw [abs_lt] at h
  rw [squeeze_eq hη hη' (m := m) ⟨by linarith, by linarith⟩, middleStep_eq_zero hη (by linarith)]
  ring

omit hη hη' in
/-- The squeeze commutes with translations by integers. -/
theorem squeeze_add_intCast (s : ℝ) (m : ℤ) : squeeze η ε (s + m) = squeeze η ε s + m := by
  simp only [squeeze, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ (squeeze η ε) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  have hG : ContDiff ℝ ∞ fun x => ε * x + (1 - ε) * (⌊s⌋ + middleStep η (x - ⌊s⌋)) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul
      (contDiff_const.add ((contDiff_middleStep (η := η)).comp (contDiff_id.sub contDiff_const))))
  refine hG.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds
    (show s ∈ Ioo ((⌊s⌋ : ℝ) - (1 / 2 - η)) (⌊s⌋ + 1 + (1 / 2 - η)) from
      ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩)] with x hx
  exact squeeze_eq hη hη' hx

/-- The derivative of the squeeze in the interval about `[m, m + 1]`. -/
theorem hasDerivAt_squeeze {s : ℝ} {m : ℤ}
    (h : s ∈ Ioo ((m : ℝ) - (1 / 2 - η)) (m + 1 + (1 / 2 - η))) :
    HasDerivAt (squeeze η ε) (ε + (1 - ε) * deriv (middleStep η) (s - m)) s := by
  have h₁ : HasDerivAt (fun x => x - (m : ℝ)) 1 s := (hasDerivAt_id' s).sub_const _
  have h₂ : HasDerivAt (middleStep η) (deriv (middleStep η) (s - m)) (s - m) :=
    ((contDiff_middleStep (η := η)).differentiable (by simp) (s - m)).hasDerivAt
  have hd : HasDerivAt (middleStep η ∘ fun x => x - (m : ℝ))
      (deriv (middleStep η) (s - m) * 1) s :=
    h₂.comp s h₁
  have := ((hasDerivAt_id s).const_mul ε).add ((hd.const_add (m : ℝ)).const_mul (1 - ε))
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds h] with x hx
  exact squeeze_eq hη hη' hx

/-- The slope of the squeeze is at least `ε`. -/
theorem le_deriv_squeeze (hε : ε ≤ 1) (s : ℝ) : ε ≤ deriv (squeeze η ε) s := by
  rw [(hasDerivAt_squeeze hη hη' (m := ⌊s⌋) ⟨by linarith [Int.floor_le s],
    by linarith [Int.lt_floor_add_one s]⟩).deriv]
  exact le_add_of_nonneg_right
    (mul_nonneg (by linarith) (monotone_middleStep hη).deriv_nonneg)

/-- The squeeze is strictly increasing. -/
theorem strictMono_squeeze (hε : 0 < ε) (hε' : ε ≤ 1) : StrictMono (squeeze η ε) :=
  strictMono_of_deriv_pos fun s => hε.trans_le (le_deriv_squeeze hη hη' hε' s)

/-- The squeeze takes every value. -/
theorem surjective_squeeze : Function.Surjective (squeeze η ε) := fun y => by
  have h0 : ∀ m : ℤ, squeeze η ε m = m := fun m => by
    rw [squeeze_of_abs_le hη hη' (m := m) (by simp; linarith)]
    simp
  exact intermediate_value_univ (⌊y⌋ : ℝ) ((⌊y⌋ + 1 : ℤ) : ℝ)
    (contDiff_squeeze hη hη').continuous
    ⟨(h0 _).trans_le (Int.floor_le y),
      (le_of_lt (by push_cast; exact Int.lt_floor_add_one y)).trans_eq (h0 _).symm⟩

omit hη hη' in
/-- The squeeze as a homeomorphism of the line. -/
def squeezeHomeo (hη : 0 < η) (hη' : η < 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) : ℝ ≃ₜ ℝ :=
  ((strictMono_squeeze hη hη' hε hε').orderIsoOfSurjective _
    (surjective_squeeze hη hη')).toHomeomorph

/-- The homeomorphism is the squeeze. -/
theorem squeezeHomeo_apply (hε : 0 < ε) (hε' : ε ≤ 1) (s : ℝ) :
    squeezeHomeo hη hη' hε hε' s = squeeze η ε s :=
  rfl

/-- The inverse of the squeeze is smooth. -/
theorem contDiff_squeezeHomeo_symm (hε : 0 < ε) (hε' : ε ≤ 1) :
    ContDiff ℝ ∞ (squeezeHomeo hη hη' hε hε').symm :=
  Homeomorph.contDiff_symm_deriv (squeezeHomeo hη hη' hε hε')
    (fun s => (hε.trans_le (le_deriv_squeeze hη hη' hε' s)).ne')
    (fun s => ((contDiff_squeeze hη hη').differentiable (by simp) s).hasDerivAt)
    (contDiff_squeeze hη hη')

/-- The inverse commutes with translations by integers. -/
theorem squeezeHomeo_symm_add_intCast (hε : 0 < ε) (hε' : ε ≤ 1) (u : ℝ) (m : ℤ) :
    (squeezeHomeo hη hη' hε hε').symm (u + m) = (squeezeHomeo hη hη' hε hε').symm u + m := by
  apply (squeezeHomeo hη hη' hε hε').injective
  rw [squeezeHomeo_apply hη hη' hε hε' (_ + _), squeeze_add_intCast,
    ← squeezeHomeo_apply hη hη' hε hε',
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

omit hη hη' in
/-- The middle curve as a graph over the meridian: the squeezed line `u + v = c` is
`v = diagonalHeight u`. -/
def diagonalHeight (hη : 0 < η) (hη' : η < 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) (c u : ℝ) : ℝ :=
  squeeze η ε (c - (squeezeHomeo hη hη' hε hε').symm u)

variable (hε : 0 < ε) (hε' : ε ≤ 1) (c : ℝ)

/-- The squeezed line is the graph. -/
theorem diagonalHeight_squeeze (s : ℝ) :
    diagonalHeight hη hη' hε hε' c (squeeze η ε s) = squeeze η ε (c - s) := by
  rw [diagonalHeight, ← squeezeHomeo_apply hη hη' hε hε' s, Homeomorph.symm_apply_apply]

/-- The middle curve is smooth. -/
theorem contDiff_diagonalHeight : ContDiff ℝ ∞ (diagonalHeight hη hη' hε hε' c) :=
  (contDiff_squeeze hη hη').comp (contDiff_const.sub (contDiff_squeezeHomeo_symm hη hη' hε hε'))

/-- Along the meridian once the middle curve goes backwards once along the longitude. -/
theorem diagonalHeight_add_intCast (u : ℝ) (m : ℤ) :
    diagonalHeight hη hη' hε hε' c (u + m) = diagonalHeight hη hη' hε hε' c u - m := by
  rw [diagonalHeight, squeezeHomeo_symm_add_intCast, sub_add_eq_sub_sub,
    sub_eq_add_neg (c - _) (m : ℝ), ← Int.cast_neg, squeeze_add_intCast, diagonalHeight]
  push_cast
  ring

/-- The graph is its own inverse: the middle curve looks alike over the longitude. -/
theorem diagonalHeight_diagonalHeight (u : ℝ) :
    diagonalHeight hη hη' hε hε' c (diagonalHeight hη hη' hε hε' c u) = u := by
  simp only [diagonalHeight, ← squeezeHomeo_apply hη hη' hε hε', Homeomorph.symm_apply_apply,
    sub_sub_cancel, Homeomorph.apply_symm_apply]

omit hε hε' in
/-- **Off the origin the middle curve is flat.**  For `r > 0` and small `ε` it has, over
`[r, 1 - r]`, height and slope as small as wished, and there its parameter is in the short
interval. -/
theorem diagonalHeight_small {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 2 * η < c)
    (hc' : c < 1 / 2 - η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ u ∈ Icc r (1 - r),
      |(squeezeHomeo hη hη' hε hε').symm u - 1 / 2| < η ∧
      |diagonalHeight hη hη' hε hε' c u| < δ ∧
      |deriv (diagonalHeight hη hη' hε hε' c) u| < δ := by
  set K := Icc (0 : ℝ) 1 ∩ middleStep η ⁻¹' Icc (r / 2) (1 - r / 2)
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_Icc.preimage contDiff_middleStep.continuous)
  have hKη : ∀ s ∈ K, |s - 1 / 2| < η := by
    rintro s ⟨-, h1, h2⟩
    rw [abs_lt]
    constructor <;> by_contra! hs
    · rw [middleStep_eq_zero hη (by linarith)] at h1
      linarith
    · rw [middleStep_eq_one hη (by linarith)] at h2
      linarith
  obtain ⟨M, hM, hMK⟩ := hK.exists_forall_le' (a := 0)
    (contDiff_middleStep.continuous_deriv (by simp)).continuousOn
    fun s hs => deriv_middleStep_pos hη (hKη s hs)
  refine ⟨min (min (r / 2) δ) (δ * (M / 2)), lt_min (lt_min (half_pos hr) hδ) (by positivity),
    fun ε hε hε' hlt u hu => ?_⟩
  have hεr : ε < r / 2 := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεδ : ε < δ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεM : ε < δ * (M / 2) := hlt.trans_le (min_le_right _ _)
  set s := (squeezeHomeo hη hη' hε hε').symm u with hs
  have hsu : squeeze η ε s = u := (squeezeHomeo hη hη' hε hε').apply_symm_apply u
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := by
    have hm := strictMono_squeeze hη hη' hε hε'
    refine ⟨hm.lt_iff_lt.1 ?_, hm.lt_iff_lt.1 ?_⟩
    · rw [hsu, squeeze_of_abs_le hη hη' (m := 0) (by simp; linarith)]
      simpa using hr.trans_le hu.1
    · rw [hsu, squeeze_of_abs_le hη hη' (m := 1) (by simp; linarith)]
      push_cast
      linarith [hu.2]
  have hsI : s ∈ Ioo (((0 : ℤ) : ℝ) - (1 / 2 - η)) ((0 : ℤ) + 1 + (1 / 2 - η)) :=
    ⟨by push_cast; linarith [hs01.1], by push_cast; linarith [hs01.2]⟩
  rw [squeeze_eq hη hη' hsI] at hsu
  push_cast at hsu
  rw [zero_add, sub_zero] at hsu
  have hstep : 0 ≤ middleStep η s ∧ middleStep η s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsK : s ∈ K := ⟨Ioo_subset_Icc_self hs01,
    by nlinarith [hu.1, hs01.2], by nlinarith [hu.2, hs01.1]⟩
  have hsη := hKη s hsK
  have hslope : M / 2 ≤ ε + (1 - ε) * deriv (middleStep η) (s - (0 : ℤ)) := by
    push_cast
    rw [sub_zero]
    have hr2 : r ≤ 1 / 2 := by linarith [hu.1, hu.2]
    nlinarith [hMK s hsK]
  have hpos : 0 < ε + (1 - ε) * deriv (middleStep η) (s - (0 : ℤ)) :=
    (half_pos hM).trans_le hslope
  have hsη' := abs_lt.1 hsη
  have hcs : |c - s - (0 : ℤ)| < 1 / 2 - η := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  have hcsI : c - s ∈ Ioo (((0 : ℤ) : ℝ) - (1 / 2 - η)) ((0 : ℤ) + 1 + (1 / 2 - η)) :=
    ⟨by linarith [(abs_lt.1 hcs).1], by push_cast at hcs ⊢; linarith [(abs_lt.1 hcs).2]⟩
  refine ⟨hsη, ?_, ?_⟩
  · rw [diagonalHeight, ← hs, squeeze_of_abs_le hη hη' hcs]
    push_cast at hcs ⊢
    rw [zero_add, sub_zero, abs_mul, abs_of_pos hε]
    rw [sub_zero] at hcs
    nlinarith [abs_nonneg (c - s)]
  · have d1 : HasDerivAt (squeezeHomeo hη hη' hε hε').symm
        (ε + (1 - ε) * deriv (middleStep η) (s - (0 : ℤ)))⁻¹ u :=
      HasDerivAt.of_local_left_inverse
        (squeezeHomeo hη hη' hε hε').symm.continuous.continuousAt
        (hs ▸ hasDerivAt_squeeze hη hη' hsI) hpos.ne'
        (Filter.Eventually.of_forall fun y => (squeezeHomeo hη hη' hε hε').apply_symm_apply y)
    have d2 := (hasDerivAt_squeeze hη hη' hcsI (ε := ε)).comp u (d1.const_sub c)
    rw [show deriv (diagonalHeight hη hη' hε hε' c) u = _ from d2.deriv]
    have hflat : deriv (middleStep η) (c - s - (0 : ℤ)) = 0 := by
      refine Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_ |>.trans (deriv_const _ _)
      filter_upwards [isOpen_Iio.mem_nhds (show c - s - ((0 : ℤ) : ℝ) < 1 / 2 - η from
        (abs_lt.1 hcs).2)] with x hx
      exact middleStep_eq_zero hη hx.le
    rw [hflat, mul_zero, add_zero, mul_neg, abs_neg, abs_of_nonneg
      (mul_nonneg hε.le (inv_nonneg.2 hpos.le))]
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    exact hεM.trans_le (mul_le_mul_of_nonneg_left hslope hδ.le)

end FloerAnalysis.Surgery
