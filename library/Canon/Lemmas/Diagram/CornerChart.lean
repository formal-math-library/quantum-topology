/-
Smooth corners: a smoothing of the positive part, the corner curves at a transversal double point
of plane curves, and the gluing of a smooth function into a periodic one.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Diagram.DoublePoints

/-!
# Corner curves at a transversal double point

Let `u` and `v` be smooth plane curves with `u 0 = v 0` and linearly independent velocities
there.  Near the origin the map `(x, y) ↦ u x + v y - u 0` is a chart of the plane in which `u`
and `v` are the coordinate axes.  The corner curve `Diagram.PlaneCurve.corner ε u v` follows `u`
up to the parameter `-ε`, follows `v` from the parameter `ε` on, and in between stays on one side
of both curves.  It is the curve that replaces the two branches of a crossing when the crossing
is smoothed.  The file also provides the two analytic tools of this construction: a smooth
function that rounds the corner of the positive part, and the closing up of a smooth curve that
repeats itself into a periodic one.

## Main definitions and results

* `Real.softPos`: a smooth function that agrees with the positive part `t ↦ max t 0` outside
  the interval `(-ε, ε)` and lies strictly above it inside, with
  `softPos ε t - softPos ε (-t) = t`.
* `Diagram.PlaneCurve.IsChart u v ε₀`: the map `(x, y) ↦ u x + v y` is injective on the square
  `[-ε₀, ε₀]²`.
* `Diagram.PlaneCurve.exists_isChart`: transversal curves have such a square, on which the
  velocities of `u` and `v` are linearly independent.
* `Diagram.PlaneCurve.corner`: the corner curve.
* `Diagram.PlaneCurve.corner_of_le`, `Diagram.PlaneCurve.corner_of_ge`: it follows `u`, then `v`.
* `Diagram.PlaneCurve.deriv_corner_ne_zero`: it is immersed.
* `Diagram.PlaneCurve.IsChart.corner_injective`, `Diagram.PlaneCurve.IsChart.corner_ne_corner`:
  it has no double points and does not meet the corner curve from `v` to `u`.
* `Function.exists_contDiff_periodic_eqOn`: a smooth function `F` on the line with
  `F (t + T) = F t` for `t` near `0` agrees on a neighbourhood of `[0, T]` with a `T`-periodic
  smooth function.
-/

open Set Filter Topology

open scoped ContDiff

/-! ### A smoothing of the positive part -/

namespace Real

/-- The smooth function `χ * (t + 2 ε (1 - χ))`, where `χ` is the smooth transition from `0` at
`t = -ε` to `1` at `t = ε`: it vanishes for `t ≤ -ε`, equals `t` for `t ≥ ε`, and is larger than
`0` and than `t` in between. -/
noncomputable def softPos (ε t : ℝ) : ℝ :=
  smoothTransition ((t + ε) / (2 * ε)) * (t + 2 * ε * (1 - smoothTransition ((t + ε) / (2 * ε))))

/-- The function `softPos ε` is smooth. -/
theorem contDiff_softPos (ε : ℝ) : ContDiff ℝ ∞ (softPos ε) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothTransition ((t + ε) / (2 * ε)) :=
    smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  exact h1.mul (contDiff_id.add (contDiff_const.mul (contDiff_const.sub h1)))

/-- The function `softPos ε` vanishes on the half-line `t ≤ -ε`. -/
theorem softPos_of_le {ε t : ℝ} (hε : 0 < ε) (h : t ≤ -ε) : softPos ε t = 0 := by
  have h1 : (t + ε) / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [softPos, smoothTransition.zero_of_nonpos h1, zero_mul]

/-- The function `softPos ε` is the identity on the half-line `t ≥ ε`. -/
theorem softPos_of_ge {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t) : softPos ε t = t := by
  have h1 : 1 ≤ (t + ε) / (2 * ε) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [softPos, smoothTransition.one_of_one_le h1]
  ring

/-- The smooth transition of `softPos` at `-t` is the complement of the one at `t`. -/
theorem smoothTransition_softPos_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    smoothTransition ((-t + ε) / (2 * ε)) = 1 - smoothTransition ((t + ε) / (2 * ε)) := by
  rw [← smoothTransition_one_sub]
  congr 1
  field_simp
  ring

/-- The odd part of `softPos ε` is half the identity: `softPos ε t - softPos ε (-t) = t`, as for
the positive part. -/
theorem softPos_sub_softPos_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    softPos ε t - softPos ε (-t) = t := by
  rw [softPos, softPos, smoothTransition_softPos_neg hε]
  ring

/-- The function `softPos ε` is positive on the half-line `t > -ε`. -/
theorem softPos_pos {ε t : ℝ} (hε : 0 < ε) (h : -ε < t) : 0 < softPos ε t := by
  have hx : 0 < (t + ε) / (2 * ε) := div_pos (by linarith) (by linarith)
  have h1 : 0 < smoothTransition ((t + ε) / (2 * ε)) := smoothTransition.pos_of_pos hx
  have h2 : smoothTransition ((t + ε) / (2 * ε)) ≤ 1 := smoothTransition.le_one _
  refine mul_pos h1 ?_
  rcases lt_or_ge 0 t with ht | ht
  · have : 0 ≤ 2 * ε * (1 - smoothTransition ((t + ε) / (2 * ε))) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have h3 : smoothTransition ((t + ε) / (2 * ε)) ≤ 1 / 2 := by
      rcases ht.eq_or_lt with rfl | ht'
      · have : ((0 : ℝ) + ε) / (2 * ε) = 1 / 2 := by
          rw [zero_add]
          field_simp
        rw [this, smoothTransition_half]
      · refine (smoothTransition_lt_half ?_).le
        rw [div_lt_iff₀ (by linarith)]
        linarith
    nlinarith

/-- The function `softPos ε` is nonnegative. -/
theorem softPos_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ softPos ε t := by
  rcases le_or_gt t (-ε) with h | h
  · rw [softPos_of_le hε h]
  · exact (softPos_pos hε h).le

/-- The function `softPos ε` lies strictly above the identity on the half-line `t < ε`. -/
theorem lt_softPos {ε t : ℝ} (hε : 0 < ε) (h : t < ε) : t < softPos ε t := by
  have h1 := softPos_pos hε (t := -t) (by linarith)
  have h2 := softPos_sub_softPos_neg hε t
  linarith

/-- The function `softPos ε` lies above the identity. -/
theorem le_softPos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : t ≤ softPos ε t := by
  have h1 := softPos_nonneg hε (-t)
  have h2 := softPos_sub_softPos_neg hε t
  linarith

/-- Up to the parameter `ε` the function `softPos ε` is at most `3 ε`. -/
theorem softPos_le {ε t : ℝ} (hε : 0 < ε) (h : t ≤ ε) : softPos ε t ≤ 3 * ε := by
  rcases le_or_gt t (-ε) with h' | h'
  · rw [softPos_of_le hε h']
    linarith
  · have h0 : 0 ≤ smoothTransition ((t + ε) / (2 * ε)) := smoothTransition.nonneg _
    have h1 : smoothTransition ((t + ε) / (2 * ε)) ≤ 1 := smoothTransition.le_one _
    have h2 := softPos_pos hε h'
    rw [softPos] at h2 ⊢
    have h3 : 0 < t + 2 * ε * (1 - smoothTransition ((t + ε) / (2 * ε))) := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos h0 (not_lt.1 hneg)
      linarith
    have h4 : t + 2 * ε * (1 - smoothTransition ((t + ε) / (2 * ε))) ≤ 3 * ε := by nlinarith
    calc smoothTransition ((t + ε) / (2 * ε)) *
          (t + 2 * ε * (1 - smoothTransition ((t + ε) / (2 * ε))))
        ≤ 1 * (t + 2 * ε * (1 - smoothTransition ((t + ε) / (2 * ε)))) :=
          mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ 3 * ε := by linarith

/-- The function `softPos` is differentiable. -/
theorem hasDerivAt_softPos (ε t : ℝ) : HasDerivAt (softPos ε) (deriv (softPos ε) t) t :=
  ((contDiff_softPos ε).differentiable (by simp)).differentiableAt.hasDerivAt

/-- The function `t ↦ t - softPos ε t` vanishes for `t ≥ ε`, equals `t` for `t ≤ -ε`, and is
negative in between. -/
theorem sub_softPos_eq_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : t - softPos ε t = -softPos ε (-t) := by
  have := softPos_sub_softPos_neg hε t
  linarith

/-- The derivative of `softPos ε` vanishes on the half-line `t ≤ -ε`, where the function is
`0`. -/
theorem deriv_softPos_of_le {ε t : ℝ} (hε : 0 < ε) (h : t ≤ -ε) : deriv (softPos ε) t = 0 := by
  have hmin : IsLocalMin (softPos ε) t := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [softPos_of_le hε h]
    exact softPos_nonneg hε y
  exact hmin.deriv_eq_zero

/-- The derivative of `softPos ε` is `1` on the half-line `t ≥ ε`, where the function is the
identity. -/
theorem deriv_softPos_of_ge {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t) : deriv (softPos ε) t = 1 := by
  have hmin : IsLocalMin (fun s => softPos ε s - s) t := by
    refine Filter.Eventually.of_forall fun y => ?_
    show softPos ε t - t ≤ softPos ε y - y
    rw [softPos_of_ge hε h, sub_self]
    exact sub_nonneg.2 (le_softPos hε y)
  have hd : HasDerivAt (fun s => softPos ε s - s) (deriv (softPos ε) t - 1) t :=
    (hasDerivAt_softPos ε t).sub (hasDerivAt_id t)
  have h0 := hmin.hasDerivAt_eq_zero hd
  linarith

end Real

/-! ### The chart of two transversal curves and the corner curves -/

namespace Diagram

namespace PlaneCurve

variable {u v : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The map `(x, y) ↦ u x + v y` is injective on the square `[-ε₀, ε₀]²`. -/
def IsChart (u v : ℝ → EuclideanSpace ℝ (Fin 2)) (ε₀ : ℝ) : Prop :=
  ∀ x y x' y' : ℝ, |x| ≤ ε₀ → |y| ≤ ε₀ → |x'| ≤ ε₀ → |y'| ≤ ε₀ → u x + v y = u x' + v y' →
    x = x' ∧ y = y'

/-- The two curves of a chart may be exchanged. -/
theorem IsChart.symm {ε₀ : ℝ} (h : IsChart u v ε₀) : IsChart v u ε₀ := by
  intro x y x' y' hx hy hx' hy' he
  have := h y x y' x' hy hx hy' hx' (by rw [add_comm, he, add_comm])
  exact ⟨this.2, this.1⟩

/-- Two smooth plane curves with linearly independent velocities at the parameter `0` span a
chart: on a small square `(x, y) ↦ u x + v y` is injective and the velocities of `u` at `x` and
of `v` at `y` are linearly independent. -/
theorem exists_isChart (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hli : LinearIndependent ℝ ![deriv u 0, deriv v 0]) :
    ∃ ε₀ > 0, IsChart u v ε₀ ∧
      ∀ x y : ℝ, |x| ≤ ε₀ → |y| ≤ ε₀ → LinearIndependent ℝ ![deriv u x, deriv v y] := by
  have hsu : HasStrictDerivAt u (deriv u 0) 0 := hu.hasStrictDerivAt (by simp)
  have hsv : HasStrictDerivAt v (deriv v 0) 0 := hv.hasStrictDerivAt (by simp)
  have h1 := hsu.hasStrictFDerivAt.comp ((0 : ℝ), (0 : ℝ))
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h2 := hsv.hasStrictFDerivAt.comp ((0 : ℝ), (0 : ℝ))
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h3 := h1.add h2
  have hinj : Function.Injective (ContinuousLinearMap.toSpanSingleton ℝ (deriv u 0) ∘L
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.toSpanSingleton ℝ (deriv v 0) ∘L
      ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h4 : a • deriv u 0 + b • deriv v 0 = 0 := by simpa using hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hli a b h4
    rw [ha, hb]
    rfl
  obtain ⟨s, hs, hsinj⟩ := exists_injOn_nhds_of_injective_fderiv h3 hinj
  -- the velocities stay independent near the origin
  have hdu : Continuous (deriv u) := hu.continuous_deriv (by simp)
  have hdv : Continuous (deriv v) := hv.continuous_deriv (by simp)
  have hcont : Continuous fun z : ℝ × ℝ =>
      deriv u z.1 0 * deriv v z.2 1 - deriv u z.1 1 * deriv v z.2 0 := by
    have e0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 0 := by fun_prop
    have e1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 := by fun_prop
    exact ((e0.comp (hdu.comp continuous_fst)).mul (e1.comp (hdv.comp continuous_snd))).sub
      ((e1.comp (hdu.comp continuous_fst)).mul (e0.comp (hdv.comp continuous_snd)))
  have ht : {z : ℝ × ℝ | deriv u z.1 0 * deriv v z.2 1 - deriv u z.1 1 * deriv v z.2 0 ≠ 0} ∈
      𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_ne_fun hcont continuous_const).mem_nhds (linearIndependent_pair_iff.1 hli)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs ht)
  have hmem : ∀ x y : ℝ, |x| ≤ r / 2 → |y| ≤ r / 2 → (x, y) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    intro x y hx hy
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  refine ⟨r / 2, by positivity, ?_, ?_⟩
  · intro x y x' y' hx hy hx' hy' he
    have := hsinj (hball (hmem x y hx hy)).1 (hball (hmem x' y' hx' hy')).1 he
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro x y hx hy
    exact linearIndependent_pair_iff.2 (hball (hmem x y hx hy)).2

/-- The corner curve from `u` to `v`: the point `u (t - ρ t) + v (ρ t) - u 0`, where `ρ` is the
smoothing `Real.softPos ε` of the positive part.  It is `u t` for `t ≤ -ε` and `v t` for
`t ≥ ε`. -/
noncomputable def corner (ε : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  u (t - Real.softPos ε t) + v (Real.softPos ε t) - u 0

/-- Up to the parameter `-ε` the corner curve follows `u`. -/
theorem corner_of_le {ε t : ℝ} (hε : 0 < ε) (h0 : u 0 = v 0) (ht : t ≤ -ε) :
    corner ε u v t = u t := by
  rw [corner, Real.softPos_of_le hε ht, sub_zero, ← h0, add_sub_cancel_right]

/-- From the parameter `ε` on the corner curve follows `v`. -/
theorem corner_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : corner ε u v t = v t := by
  rw [corner, Real.softPos_of_ge hε ht, sub_self, add_sub_cancel_left]

/-- The corner curve of two smooth curves is smooth. -/
theorem contDiff_corner (ε : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (corner ε u v) :=
  ((hu.comp (contDiff_id.sub (Real.contDiff_softPos ε))).add
    (hv.comp (Real.contDiff_softPos ε))).sub contDiff_const

/-- The velocity of the corner curve is a combination of the velocities of `u` and `v` whose
coefficients add up to `1`. -/
theorem hasDerivAt_corner (ε : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    HasDerivAt (corner ε u v)
      ((1 - deriv (Real.softPos ε) t) • deriv u (t - Real.softPos ε t) +
        deriv (Real.softPos ε) t • deriv v (Real.softPos ε t)) t := by
  have hρ := Real.hasDerivAt_softPos ε t
  have hu' : HasDerivAt u (deriv u (t - Real.softPos ε t)) (t - Real.softPos ε t) :=
    (hu.differentiable (by simp)).differentiableAt.hasDerivAt
  have hv' : HasDerivAt v (deriv v (Real.softPos ε t)) (Real.softPos ε t) :=
    (hv.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => s - Real.softPos ε s) (1 - deriv (Real.softPos ε) t) t :=
    (hasDerivAt_id t).sub hρ
  have h2 := hu'.scomp t h1
  have h3 := hv'.scomp t hρ
  exact (h2.add h3).sub_const (u 0)

/-- Before the corner the velocity of the corner curve is the velocity of `u`. -/
theorem deriv_corner_of_le {ε t : ℝ} (hε : 0 < ε) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (ht : t ≤ -ε) : deriv (corner ε u v) t = deriv u t := by
  rw [(hasDerivAt_corner ε hu hv t).deriv, Real.deriv_softPos_of_le hε ht,
    Real.softPos_of_le hε ht, sub_zero, sub_zero, one_smul, zero_smul, add_zero]

/-- After the corner the velocity of the corner curve is the velocity of `v`. -/
theorem deriv_corner_of_ge {ε t : ℝ} (hε : 0 < ε) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (ht : ε ≤ t) : deriv (corner ε u v) t = deriv v t := by
  rw [(hasDerivAt_corner ε hu hv t).deriv, Real.deriv_softPos_of_ge hε ht,
    Real.softPos_of_ge hε ht, sub_self, zero_smul, one_smul, zero_add]

/-- The corner curve is immersed wherever the velocities of `u` and `v` at its two parameters are
linearly independent. -/
theorem deriv_corner_ne_zero (ε : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hli : LinearIndependent ℝ ![deriv u (t - Real.softPos ε t), deriv v (Real.softPos ε t)]) :
    deriv (corner ε u v) t ≠ 0 := by
  rw [(hasDerivAt_corner ε hu hv t).deriv]
  intro h0
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ h0
  rw [h2] at h1
  norm_num at h1

/-- The two parameters of the corner curve stay in the square `[-ε₀, ε₀]²` while `|t| ≤ ε₀`,
if `3 ε ≤ ε₀`. -/
theorem abs_softPos_le {ε ε₀ t : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ ε₀) (ht : |t| ≤ ε₀) :
    |t - Real.softPos ε t| ≤ ε₀ ∧ |Real.softPos ε t| ≤ ε₀ := by
  have hn := Real.softPos_nonneg hε t
  have hle := Real.le_softPos hε t
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  rcases le_or_gt t (-ε) with h | h
  · rw [Real.softPos_of_le hε h, sub_zero, abs_zero]
    exact ⟨ht, by linarith⟩
  rcases le_or_gt ε t with h' | h'
  · rw [Real.softPos_of_ge hε h', sub_self, abs_zero]
    exact ⟨by linarith, ht⟩
  have hb := Real.softPos_le hε h'.le
  have hb' := Real.softPos_le hε (t := -t) (by linarith)
  have hs := Real.softPos_sub_softPos_neg hε t
  have hn' := Real.softPos_nonneg hε (-t)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The value of `Real.softPos` is never half its argument. -/
theorem two_mul_softPos_ne {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 2 * Real.softPos ε t ≠ t := by
  have hn := Real.softPos_nonneg hε t
  have hle := Real.le_softPos hε t
  rcases le_or_gt t (-ε) with h | h
  · rw [Real.softPos_of_le hε h]
    intro h0
    linarith
  · have := Real.softPos_pos hε h
    intro h0
    linarith

variable {ε ε₀ : ℝ}

/-- Inside the chart the corner curve has no double points. -/
theorem IsChart.corner_injective (hc : IsChart u v ε₀) (hε : 0 < ε) (h3 : 3 * ε ≤ ε₀) {t t' : ℝ}
    (ht : |t| ≤ ε₀) (ht' : |t'| ≤ ε₀) (h : corner ε u v t = corner ε u v t') : t = t' := by
  obtain ⟨a1, a2⟩ := abs_softPos_le hε h3 ht
  obtain ⟨b1, b2⟩ := abs_softPos_le hε h3 ht'
  have h' : u (t - Real.softPos ε t) + v (Real.softPos ε t) =
      u (t' - Real.softPos ε t') + v (Real.softPos ε t') := by
    simpa [corner] using h
  obtain ⟨e1, e2⟩ := hc _ _ _ _ a1 a2 b1 b2 h'
  linarith

/-- Inside the chart the corner curve from `u` to `v` does not meet the corner curve from `v` to
`u`. -/
theorem IsChart.corner_ne_corner (hc : IsChart u v ε₀) (hε : 0 < ε) (h3 : 3 * ε ≤ ε₀)
    (h0 : u 0 = v 0) {t t' : ℝ} (ht : |t| ≤ ε₀) (ht' : |t'| ≤ ε₀) :
    corner ε u v t ≠ corner ε v u t' := by
  intro h
  obtain ⟨a1, a2⟩ := abs_softPos_le hε h3 ht
  obtain ⟨b1, b2⟩ := abs_softPos_le hε h3 ht'
  have h' : u (t - Real.softPos ε t) + v (Real.softPos ε t) =
      u (Real.softPos ε t') + v (t' - Real.softPos ε t') := by
    have : u (t - Real.softPos ε t) + v (Real.softPos ε t) - u 0 =
        v (t' - Real.softPos ε t') + u (Real.softPos ε t') - v 0 := h
    rw [← h0] at this
    rw [add_comm (u (Real.softPos ε t'))]
    exact sub_left_injective this
  obtain ⟨e1, e2⟩ := hc _ _ _ _ a1 a2 b2 b1 h'
  have e3 : t = t' := by linarith
  subst e3
  exact two_mul_softPos_ne hε t (by linarith)

end PlaneCurve

end Diagram

/-! ### Gluing a periodic smooth function -/

namespace Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gluing a periodic function.**  Let `F` be a smooth function on the real line and let
`0 < η < T` be such that `F (t + T) = F t` for all `t` with `|t| ≤ η`.  Then there is a smooth
function with period `T` that agrees with `F` on the interval `[-η, T + η]`. -/
theorem exists_contDiff_periodic_eqOn {F : ℝ → E} (hF : ContDiff ℝ ∞ F) {T η : ℝ} (hη : 0 < η)
    (hηT : η < T) (h : ∀ t, |t| ≤ η → F (t + T) = F t) :
    ∃ C : ℝ → E, ContDiff ℝ ∞ C ∧ Periodic C T ∧ ∀ t ∈ Icc (-η) (T + η), C t = F t := by
  have hT : 0 < T := hη.trans hηT
  have hfl : ∀ (t : ℝ) (m : ℤ), m * T ≤ t → t < (m + 1) * T → ⌊t / T⌋ = m := by
    intro t m hm1 hm2
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hT).2 hm1, (div_lt_iff₀ hT).2 hm2⟩
  -- on every translate of the enlarged period the function is a translate of `F`
  have key : ∀ (k : ℤ) (t : ℝ), -η ≤ t - k * T → t - k * T ≤ T + η →
      F (t - ⌊t / T⌋ * T) = F (t - k * T) := by
    intro k t h1 h2
    rcases lt_or_ge (t - k * T) 0 with hc1 | hc1
    · rw [hfl t (k - 1) (by push_cast; linarith) (by push_cast; linarith)]
      rw [← h (t - k * T) (abs_le.2 ⟨h1, by linarith⟩)]
      push_cast
      congr 1
      ring
    · rcases lt_or_ge (t - k * T) T with hc2 | hc2
      · rw [hfl t k (by linarith) (by linarith)]
      · rw [hfl t (k + 1) (by push_cast; linarith) (by push_cast; linarith)]
        have h3 := h (t - k * T - T) (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [sub_add_cancel] at h3
        rw [h3]
        push_cast
        congr 1
        ring
  refine ⟨fun t => F (t - ⌊t / T⌋ * T), ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t₀
    have hmem : 0 ≤ t₀ - ⌊t₀ / T⌋ * T ∧ t₀ - ⌊t₀ / T⌋ * T < T := by
      constructor
      · have h3 : (⌊t₀ / T⌋ : ℝ) * T ≤ t₀ / T * T :=
          mul_le_mul_of_nonneg_right (Int.floor_le (t₀ / T)) hT.le
        rw [div_mul_cancel₀ t₀ hT.ne'] at h3
        linarith
      · have h3 : t₀ / T * T < ((⌊t₀ / T⌋ : ℝ) + 1) * T :=
          mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t₀ / T)) hT
        rw [div_mul_cancel₀ t₀ hT.ne'] at h3
        linarith
    have hsm : ContDiffAt ℝ ∞ (fun t : ℝ => F (t - ⌊t₀ / T⌋ * T)) t₀ :=
      (hF.comp (contDiff_id.sub contDiff_const)).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    have hball : Ioo (t₀ - η) (t₀ + η) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hball] with t ht
    exact key ⌊t₀ / T⌋ t (by linarith [ht.1, hmem.1]) (by linarith [ht.2, hmem.2])
  · intro t
    show F (t + T - ⌊(t + T) / T⌋ * T) = F (t - ⌊t / T⌋ * T)
    have h1 : (t + T) / T = t / T + 1 := by field_simp
    rw [h1, Int.floor_add_one]
    push_cast
    congr 1
    ring
  · intro t ht
    have := key 0 t (by simpa using ht.1) (by simpa using ht.2)
    simpa using this

end Function
