/-
The kink, lifted to space, and the two links that smooth its crossing.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Diagram.KinkCube.Profile
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The three links at the crossing of the kink

With `u = 2 sin τ` and `q = roundSign (cos τ)` the figure-eight `(u, u q)` runs along the two
diagonals of the plane near the origin and closes up in two lobes.  Lifted to the height
`roundAbs u * q` it is a knot with one crossing in its vertical projection.  Exchanging and
rounding the coordinates gives the knot and the two-component link of the two smoothings; all
three are the same set over `2/9 ≤ u ^ 2`, where their heights are `±` the second coordinate.

## Main definitions

* `Diagram.KinkCube.crossKnot`: the lifted figure-eight.
* `Diagram.KinkCube.oneKnot`: the knot that turns the crossing into a band joining the lobes.
* `Diagram.KinkCube.zeroLink`: the link of the two rounded lobes, both run counterclockwise.
-/

open Set Real

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

namespace KinkCube

/-- The first coordinate `2 sin τ` of the figure-eight. -/
def kinkU (τ : ℝ) : ℝ := 2 * sin τ

/-- The rounded sign of the cosine. -/
def kinkQ (τ : ℝ) : ℝ := roundSign (cos τ)

/-- Half a period changes the sign of `u`. -/
@[simp] theorem kinkU_add_pi (τ : ℝ) : kinkU (τ + π) = -kinkU τ := by simp [kinkU]

/-- Half a period changes the sign of `q`. -/
@[simp] theorem kinkQ_add_pi (τ : ℝ) : kinkQ (τ + π) = -kinkQ τ := by simp [kinkQ]

/-- The coordinate `u` is odd. -/
@[simp] theorem kinkU_neg (τ : ℝ) : kinkU (-τ) = -kinkU τ := by simp [kinkU]

/-- The rounded sign of the cosine is even. -/
@[simp] theorem kinkQ_neg (τ : ℝ) : kinkQ (-τ) = kinkQ τ := by simp [kinkQ]

/-- The coordinate `u` is smooth. -/
theorem contDiff_kinkU : ContDiff ℝ ∞ kinkU := contDiff_const.mul contDiff_sin

/-- The rounded sign of the cosine is smooth. -/
theorem contDiff_kinkQ : ContDiff ℝ ∞ kinkQ := contDiff_roundSign.comp contDiff_cos

/-- The derivative of `u` is `2 cos`. -/
theorem hasDerivAt_kinkU (τ : ℝ) : HasDerivAt kinkU (2 * cos τ) τ := (hasDerivAt_sin τ).const_mul 2

/-- The square of the cosine in terms of the first coordinate. -/
theorem cos_sq_eq (τ : ℝ) : cos τ ^ 2 = 1 - kinkU τ ^ 2 / 4 := by
  have := sin_sq_add_cos_sq τ
  rw [kinkU]
  linarith

/-- Where `u ^ 2 ≤ 28/9` the rounded sign of the cosine is `±1`. -/
theorem kinkQ_sq {τ : ℝ} (h : kinkU τ ^ 2 ≤ 28 / 9) : kinkQ τ ^ 2 = 1 :=
  roundSign_sq (by rw [cos_sq_eq]; linarith)

/-- The coordinate `u` is at most `2` in absolute value. -/
theorem kinkU_sq_le (τ : ℝ) : kinkU τ ^ 2 ≤ 4 := by
  have := sin_sq_le_one τ
  rw [kinkU]
  linarith

/-- Where the cosine is above `√2/3` the rounded sign is locally constant. -/
theorem hasDerivAt_kinkQ_of_lt {τ : ℝ} (h : 2 / 9 < cos τ ^ 2) : HasDerivAt kinkQ 0 τ := by
  have hev : ∀ᶠ t in 𝓝 τ, 2 / 9 < cos t ^ 2 :=
    continuousAt_const.eventually_lt (continuous_cos.pow 2).continuousAt h
  have hne : cos τ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
  refine (hasDerivAt_const τ (kinkQ τ)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hne with hc | hc
  · filter_upwards [hev, continuous_cos.continuousAt.eventually_lt continuousAt_const hc] with t ht hct
    rw [kinkQ, kinkQ, roundSign_of_neg ht.le hct, roundSign_of_neg h.le hc]
  · filter_upwards [hev, continuousAt_const.eventually_lt continuous_cos.continuousAt hc] with t ht hct
    rw [kinkQ, kinkQ, roundSign_of_pos ht.le hct, roundSign_of_pos h.le hc]

/-- At a zero of the cosine the rounded sign has the derivative `-3 sin τ`. -/
theorem hasDerivAt_kinkQ_of_cos_eq_zero {τ : ℝ} (h : cos τ = 0) :
    HasDerivAt kinkQ (3 * -sin τ) τ := by
  have hq : HasDerivAt roundSign 3 (cos τ) := h ▸ hasDerivAt_roundSign_zero
  exact hq.comp τ (hasDerivAt_cos τ)

/-- The sine and the cosine have no common zero. -/
theorem sin_ne_zero_of_cos_eq_zero {τ : ℝ} (h : cos τ = 0) : sin τ ≠ 0 := by
  intro h0
  have h1 := sin_sq_add_cos_sq τ
  rw [h, h0] at h1
  norm_num at h1

/-- Parameters with the same `u` and the same `q` differ by a multiple of `2π`. -/
theorem exists_int_of_eq {s t : ℝ} (hu : kinkU s = kinkU t) (hq : kinkQ s = kinkQ t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hs : sin s = sin t := by
    simp only [kinkU] at hu
    linarith
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (eq_of_roundSign_eq ?_ hq) hs
  rw [cos_sq_eq, cos_sq_eq, hu]

/-- If the rounded absolute value of `u` and the product `u q` agree at two parameters, the
parameters differ by a multiple of `π`. -/
theorem exists_int_of_zero_eq {s t : ℝ} (hg : roundAbs (kinkU s) = roundAbs (kinkU t))
    (huq : kinkU s * kinkQ s = kinkU t * kinkQ t) : ∃ k : ℤ, s - t = k * π := by
  have hsq : kinkU s ^ 2 = kinkU t ^ 2 := by
    by_cases hs : kinkU s ^ 2 ≤ 28 / 9
    · by_cases ht : kinkU t ^ 2 ≤ 28 / 9
      · have h := congrArg (· ^ 2) huq
        simp only [mul_pow, kinkQ_sq hs, kinkQ_sq ht, mul_one] at h
        exact h
      · have h1 := roundAbs_sq (kinkU t)
        have h2 := roundAbs_sq (kinkU s)
        rw [blend_of_le (by linarith)] at h1
        rw [hg, h1] at h2
        rcases lt_or_ge (kinkU s ^ 2) (2 / 9) with h3 | h3
        · have := blend_lt_third (a := kinkU s ^ 2) (by linarith)
          linarith
        · rw [blend_of_le h3] at h2
          exact h2.symm
    · have h1 := roundAbs_sq (kinkU s)
      have h2 := roundAbs_sq (kinkU t)
      rw [blend_of_le (by linarith)] at h1
      rw [← hg, h1] at h2
      rcases lt_or_ge (kinkU t ^ 2) (2 / 9) with h3 | h3
      · have := blend_lt_third (a := kinkU t ^ 2) (by linarith)
        linarith
      · rw [blend_of_le h3] at h2
        exact h2
  have hcs : cos s ^ 2 = cos t ^ 2 := by rw [cos_sq_eq, cos_sq_eq, hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hu | hu
  · by_cases h0 : kinkU t = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcs with hc | hc
      · obtain ⟨k, hk⟩ := exists_int_of_eq hu (congrArg roundSign hc)
        exact ⟨2 * k, by push_cast; linarith⟩
      · obtain ⟨k, hk⟩ := exists_int_of_eq (s := s + π) (t := t)
          (by rw [kinkU_add_pi, hu, h0, neg_zero])
          (by rw [kinkQ_add_pi, kinkQ, kinkQ, hc, roundSign_neg, neg_neg])
        exact ⟨2 * k - 1, by push_cast; linarith⟩
    · rw [hu] at huq
      obtain ⟨k, hk⟩ := exists_int_of_eq hu (mul_left_cancel₀ h0 huq)
      exact ⟨2 * k, by push_cast; linarith⟩
  · by_cases h0 : kinkU t = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcs with hc | hc
      · obtain ⟨k, hk⟩ := exists_int_of_eq (by rw [hu, h0, neg_zero]) (congrArg roundSign hc)
        exact ⟨2 * k, by push_cast; linarith⟩
      · obtain ⟨k, hk⟩ := exists_int_of_eq (s := s + π) (t := t)
          (by rw [kinkU_add_pi, hu, neg_neg])
          (by rw [kinkQ_add_pi, kinkQ, kinkQ, hc, roundSign_neg, neg_neg])
        exact ⟨2 * k - 1, by push_cast; linarith⟩
    · have hq : -kinkQ s = kinkQ t :=
        mul_left_cancel₀ h0 (by rw [← huq, hu, neg_mul, mul_neg])
      obtain ⟨k, hk⟩ := exists_int_of_eq (s := s + π) (t := t)
        (by rw [kinkU_add_pi, hu, neg_neg]) (by rw [kinkQ_add_pi, hq])
      exact ⟨2 * k - 1, by push_cast; linarith⟩

/-! ### The curves -/

/-- The lifted figure-eight. -/
def crossCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[kinkU t, kinkU t * kinkQ t, roundAbs (kinkU t) * kinkQ t]

/-- The band that joins the two lobes across the crossing. -/
def oneCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-kinkU t, roundAbs (kinkU t) * kinkQ t, -(kinkU t * kinkQ t)]

/-- The sign of a lobe: `1` for the right and `-1` for the left one. -/
def lobeSign (j : Fin 2) : ℝ := ![1, -1] j

/-- The sign of a lobe squares to `1`. -/
theorem lobeSign_sq (j : Fin 2) : lobeSign j ^ 2 = 1 := by fin_cases j <;> norm_num [lobeSign]

/-- The sign of a lobe is not zero. -/
theorem lobeSign_ne_zero (j : Fin 2) : lobeSign j ≠ 0 := by fin_cases j <;> norm_num [lobeSign]

/-- The two rounded lobes, run with half speed in the angle. -/
def zeroCurve (j : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[lobeSign j * roundAbs (kinkU (t / 2)), -(lobeSign j * (kinkU (t / 2) * kinkQ (t / 2))),
    -(kinkU (t / 2) * kinkQ (t / 2))]

/-- The coordinates of the kink. -/
theorem crossCurve_apply (t : ℝ) : crossCurve t 0 = kinkU t ∧
    crossCurve t 1 = kinkU t * kinkQ t ∧ crossCurve t 2 = roundAbs (kinkU t) * kinkQ t :=
  ⟨rfl, rfl, rfl⟩

/-- The coordinates of the band. -/
theorem oneCurve_apply (t : ℝ) : oneCurve t 0 = -kinkU t ∧
    oneCurve t 1 = roundAbs (kinkU t) * kinkQ t ∧ oneCurve t 2 = -(kinkU t * kinkQ t) :=
  ⟨rfl, rfl, rfl⟩

/-- The coordinates of the two lobes. -/
theorem zeroCurve_apply (j : Fin 2) (t : ℝ) :
    zeroCurve j t 0 = lobeSign j * roundAbs (kinkU (t / 2)) ∧
      zeroCurve j t 1 = -(lobeSign j * (kinkU (t / 2) * kinkQ (t / 2))) ∧
      zeroCurve j t 2 = -(kinkU (t / 2) * kinkQ (t / 2)) :=
  ⟨rfl, rfl, rfl⟩

/-- The coordinate `u` has period `2π`. -/
theorem periodic_kinkU : Function.Periodic kinkU (2 * π) := fun t => by simp [kinkU]

/-- The rounded sign of the cosine has period `2π`. -/
theorem periodic_kinkQ : Function.Periodic kinkQ (2 * π) := fun t => by simp [kinkQ]

/-- The kink has period `2π`. -/
theorem periodic_crossCurve : Function.Periodic crossCurve (2 * π) := fun t => by
  rw [crossCurve, crossCurve, periodic_kinkU t, periodic_kinkQ t]

/-- The band has period `2π`. -/
theorem periodic_oneCurve : Function.Periodic oneCurve (2 * π) := fun t => by
  rw [oneCurve, oneCurve, periodic_kinkU t, periodic_kinkQ t]

/-- Each lobe has period `2π`. -/
theorem periodic_zeroCurve (j : Fin 2) : Function.Periodic (zeroCurve j) (2 * π) := fun t => by
  rw [zeroCurve, zeroCurve, show (t + 2 * π) / 2 = t / 2 + π by ring]
  simp

/-- The kink is smooth. -/
theorem contDiff_crossCurve : ContDiff ℝ ∞ crossCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_kinkU
  · exact contDiff_kinkU.mul contDiff_kinkQ
  · exact (contDiff_roundAbs.comp contDiff_kinkU).mul contDiff_kinkQ

/-- The band is smooth. -/
theorem contDiff_oneCurve : ContDiff ℝ ∞ oneCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_kinkU.neg
  · exact (contDiff_roundAbs.comp contDiff_kinkU).mul contDiff_kinkQ
  · exact (contDiff_kinkU.mul contDiff_kinkQ).neg

/-- The lobes are smooth. -/
theorem contDiff_zeroCurve (j : Fin 2) : ContDiff ℝ ∞ (zeroCurve j) := by
  have hu := contDiff_kinkU.comp ((contDiff_id (E := ℝ) (n := ∞)).div_const 2)
  have hq := contDiff_kinkQ.comp ((contDiff_id (E := ℝ) (n := ∞)).div_const 2)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_roundAbs.comp hu)
  · exact (contDiff_const.mul (hu.mul hq)).neg
  · exact (hu.mul hq).neg

/-- A component of the velocity of the projection of a smooth space curve. -/
theorem deriv_vertProj_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) {t a : ℝ}
    (i : Fin 2) (k : Fin 3) (hk : ∀ s, vertProj (γ s) i = γ s k)
    (h : HasDerivAt (fun s => γ s k) a t) : deriv (fun s => vertProj (γ s)) t i = a := by
  have hd : HasDerivAt (fun s => vertProj (γ s)) (deriv (fun s => vertProj (γ s)) t) t :=
    ((contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_euclidean.1 hγ 0
      · exact contDiff_euclidean.1 hγ 1).differentiable (n := ∞) (by simp) t).hasDerivAt
  have h1 := (Knot.hasDerivAt_euclidean_iff.1 hd i)
  simp only [hk] at h1
  exact h1.unique h

/-- The first component of the velocity of the projected kink. -/
theorem deriv_cross_apply_zero (t : ℝ) :
    deriv (fun s => vertProj (crossCurve s)) t 0 = 2 * cos t :=
  deriv_vertProj_apply contDiff_crossCurve 0 0 (fun _ => rfl) (hasDerivAt_kinkU t)

/-- The second component of the velocity of the projected kink. -/
theorem deriv_cross_apply_one {t q : ℝ} (h : HasDerivAt kinkQ q t) :
    deriv (fun s => vertProj (crossCurve s)) t 1 = 2 * cos t * kinkQ t + kinkU t * q :=
  deriv_vertProj_apply contDiff_crossCurve 1 1 (fun _ => rfl) ((hasDerivAt_kinkU t).mul h)

/-- The projection of the lifted figure-eight has no cusp. -/
theorem deriv_vertProj_crossCurve_ne_zero (t : ℝ) :
    deriv (fun s => vertProj (crossCurve s)) t ≠ 0 := by
  intro h
  by_cases hc : cos t = 0
  · have h1 := deriv_cross_apply_one (hasDerivAt_kinkQ_of_cos_eq_zero hc)
    rw [h, hc] at h1
    simp [kinkQ, hc, kinkU, sin_ne_zero_of_cos_eq_zero hc] at h1
  · have h1 := deriv_cross_apply_zero t
    rw [h] at h1
    simp [hc] at h1

/-- The projection of the band has no cusp. -/
theorem deriv_vertProj_oneCurve_ne_zero (t : ℝ) :
    deriv (fun s => vertProj (oneCurve s)) t ≠ 0 := by
  intro h
  by_cases hc : cos t = 0
  · have hu : kinkU t ^ 2 = 4 := by
      have := cos_sq_eq t
      rw [hc] at this
      linarith
    have hg : HasDerivAt (fun s => roundAbs (kinkU s))
        (deriv roundAbs (kinkU t) * (2 * cos t)) t :=
      ((contDiff_roundAbs.differentiable (by simp) _).hasDerivAt).comp t (hasDerivAt_kinkU t)
    have h1 := deriv_vertProj_apply contDiff_oneCurve 1 1 (fun _ => rfl)
      (hg.mul (hasDerivAt_kinkQ_of_cos_eq_zero hc))
    rw [h, hc] at h1
    simp [(roundAbs_pos (kinkU t)).ne', sin_ne_zero_of_cos_eq_zero hc] at h1
  · have h1 := deriv_vertProj_apply contDiff_oneCurve 0 0 (fun _ => rfl) (hasDerivAt_kinkU t).neg
    rw [h] at h1
    simp [hc] at h1

/-- The projections of the lobes have no cusps. -/
theorem deriv_vertProj_zeroCurve_ne_zero (j : Fin 2) (t : ℝ) :
    deriv (fun s => vertProj (zeroCurve j s)) t ≠ 0 := by
  intro h
  have hτ : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hu : HasDerivAt (fun s => kinkU (s / 2)) (2 * cos (t / 2) * (1 / 2)) t :=
    HasDerivAt.comp (h₂ := kinkU) t (hasDerivAt_kinkU (t / 2)) hτ
  by_cases hc : cos (t / 2) = 0
  · have hq : HasDerivAt (fun s => kinkQ (s / 2)) (3 * -sin (t / 2) * (1 / 2)) t :=
      HasDerivAt.comp (h₂ := kinkQ) t (hasDerivAt_kinkQ_of_cos_eq_zero hc) hτ
    have h1 := deriv_vertProj_apply (contDiff_zeroCurve j) 1 1 (fun _ => rfl)
      ((hu.mul hq).const_mul (lobeSign j)).neg
    rw [h, hc] at h1
    simp [kinkQ, hc, kinkU, sin_ne_zero_of_cos_eq_zero hc, lobeSign_ne_zero] at h1
  · by_cases hlt : 2 / 9 < cos (t / 2) ^ 2
    · have hq : HasDerivAt (fun s => kinkQ (s / 2)) (0 * (1 / 2)) t :=
        HasDerivAt.comp (h₂ := kinkQ) t (hasDerivAt_kinkQ_of_lt hlt) hτ
      have h1 := deriv_vertProj_apply (contDiff_zeroCurve j) 1 1 (fun _ => rfl)
        ((hu.mul hq).const_mul (lobeSign j)).neg
      have hne : kinkQ (t / 2) ≠ 0 := fun h0 => hc (roundSign_eq_zero h0)
      rw [h] at h1
      simp [hc, hne, lobeSign_ne_zero] at h1
    · have hbig : 2 / 9 < kinkU (t / 2) ^ 2 := by
        have := cos_sq_eq (t / 2)
        linarith
      have hne : kinkU (t / 2) ≠ 0 := fun h0 => by rw [h0] at hbig; norm_num at hbig
      have hev : (fun s => roundAbs (kinkU (s / 2))) =ᶠ[𝓝 t] fun s => |kinkU (s / 2)| := by
        filter_upwards [continuousAt_const.eventually_lt (hu.continuousAt.pow 2) hbig] with s hs
        exact roundAbs_of_le hs.le
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hev' : (fun s => roundAbs (kinkU (s / 2))) =ᶠ[𝓝 t] fun s => -kinkU (s / 2) := by
          filter_upwards [hev, hu.continuousAt.eventually_lt continuousAt_const hlt'] with s h1 h2
          rw [h1, abs_of_neg h2]
        have h1 := deriv_vertProj_apply (contDiff_zeroCurve j) 0 0 (fun _ => rfl)
          ((hu.neg.congr_of_eventuallyEq hev').const_mul (lobeSign j))
        rw [h] at h1
        simp [hc, lobeSign_ne_zero] at h1
      · have hev' : (fun s => roundAbs (kinkU (s / 2))) =ᶠ[𝓝 t] fun s => kinkU (s / 2) := by
          filter_upwards [hev, continuousAt_const.eventually_lt hu.continuousAt hgt'] with s h1 h2
          rw [h1, abs_of_pos h2]
        have h1 := deriv_vertProj_apply (contDiff_zeroCurve j) 0 0 (fun _ => rfl)
          ((hu.congr_of_eventuallyEq hev').const_mul (lobeSign j))
        rw [h] at h1
        simp [hc, lobeSign_ne_zero] at h1

/-- A space curve whose projection has no cusp has nowhere vanishing velocity. -/
theorem deriv_ne_zero_of_vertProj {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, deriv (fun s => vertProj (γ s)) t ≠ 0) (t : ℝ) : deriv γ t ≠ 0 := by
  intro h0
  apply h t
  rw [deriv_vertProj_comp (hγ.differentiable (by simp) t), h0]
  ext k
  fin_cases k <;> rfl

/-- The lifted figure-eight is injective modulo its period. -/
theorem crossCurve_injective {s t : ℝ} (h : crossCurve s = crossCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hu : kinkU s = kinkU t := congrFun (congrArg WithLp.ofLp h) 0
  have hg : roundAbs (kinkU s) * kinkQ s = roundAbs (kinkU t) * kinkQ t :=
    congrFun (congrArg WithLp.ofLp h) 2
  rw [hu] at hg
  exact exists_int_of_eq hu (mul_left_cancel₀ (roundAbs_pos _).ne' hg)

/-- The projection of the band is injective modulo its period. -/
theorem vertProj_oneCurve_injective {s t : ℝ}
    (h : vertProj (oneCurve s) = vertProj (oneCurve t)) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hu : -kinkU s = -kinkU t := congrFun (congrArg WithLp.ofLp h) 0
  have hu' : kinkU s = kinkU t := neg_inj.1 hu
  have hg : roundAbs (kinkU s) * kinkQ s = roundAbs (kinkU t) * kinkQ t :=
    congrFun (congrArg WithLp.ofLp h) 1
  rw [hu'] at hg
  exact exists_int_of_eq hu' (mul_left_cancel₀ (roundAbs_pos _).ne' hg)

/-- The projections of the lobes are injective modulo their periods and do not meet. -/
theorem vertProj_zeroCurve_injective {i j : Fin 2} {s t : ℝ}
    (h : vertProj (zeroCurve i s) = vertProj (zeroCurve j t)) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : lobeSign i * roundAbs (kinkU (s / 2)) = lobeSign j * roundAbs (kinkU (t / 2)) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have hij : i = j := by
    have := roundAbs_pos (kinkU (s / 2))
    have := roundAbs_pos (kinkU (t / 2))
    fin_cases i <;> fin_cases j <;> simp [lobeSign] at h0 ⊢ <;> linarith
  subst hij
  have hg := mul_left_cancel₀ (lobeSign_ne_zero i) h0
  have h1 : -(lobeSign i * (kinkU (s / 2) * kinkQ (s / 2))) =
      -(lobeSign i * (kinkU (t / 2) * kinkQ (t / 2))) := congrFun (congrArg WithLp.ofLp h) 1
  obtain ⟨k, hk⟩ := exists_int_of_zero_eq hg
    (mul_left_cancel₀ (lobeSign_ne_zero i) (neg_inj.1 h1))
  exact ⟨rfl, k, by linarith⟩

/-- The knot over the kink. -/
def crossKnot : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => crossCurve) (fun _ => contDiff_crossCurve)
    (fun _ => periodic_crossCurve)
    (fun _ => deriv_ne_zero_of_vertProj contDiff_crossCurve deriv_vertProj_crossCurve_ne_zero)
    fun i j _ _ h => ⟨Subsingleton.elim i j, crossCurve_injective h⟩

/-- The knot over the band. -/
def oneKnot : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => oneCurve) (fun _ => contDiff_oneCurve)
    (fun _ => periodic_oneCurve)
    (fun _ => deriv_ne_zero_of_vertProj contDiff_oneCurve deriv_vertProj_oneCurve_ne_zero)
    fun i j _ _ h => ⟨Subsingleton.elim i j, vertProj_oneCurve_injective (congrArg vertProj h)⟩

/-- The link over the two rounded lobes. -/
def zeroLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff zeroCurve contDiff_zeroCurve periodic_zeroCurve
    (fun j => deriv_ne_zero_of_vertProj (contDiff_zeroCurve j) (deriv_vertProj_zeroCurve_ne_zero j))
    fun _ _ _ _ h => vertProj_zeroCurve_injective (congrArg vertProj h)

end KinkCube

end Diagram
