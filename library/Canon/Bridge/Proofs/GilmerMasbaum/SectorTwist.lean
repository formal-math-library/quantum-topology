/-
A twist of the plane which sends holes on the positive axis into thin sectors.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A twist which sends the holes into thin sectors

On each circle about the origin the twist is a Moebius map of the circle towards the positive
axis followed by a rotation, both depending on the radius.  A point of radius `r` near a hole of
centre `c > 1` is given by `u = -c sin θ` and `v = (r ^ 2 - c ^ 2 + 1) / (2 r)`: in these
coordinates the hole is the unit disc, and the lines of constant `u` are rays, which the twist
sends to rays of a thin sector.

## Main definitions

* `GilmerMasbaum.squeezeCircle b z`: the Moebius map with the parameter `b` on the circle of `z`.
* `GilmerMasbaum.holePoint c r u`: the point of radius `r` with the coordinate `u`.
* `GilmerMasbaum.holeAngle k c u`: its angle after the Moebius map with `(1 - b) / (1 + b) = k`.

## Main results

* `GilmerMasbaum.norm_holePoint_sub_le_iff`: the hole is the unit disc.
* `GilmerMasbaum.squeezeCircle_holePoint`: the rays go to rays.
* `GilmerMasbaum.exists_twist`: the twist of space.
-/

noncomputable section

open Set Function Complex Filter Topology
open scoped Manifold ContDiff Real

namespace GilmerMasbaum

open Canon (planeCoord planeCoord_apply)

/-- The Moebius map with real parameter `b` towards the positive axis on the circle of `z`. -/
def squeezeCircle (b : ℝ) (z : ℂ) : ℂ := ‖z‖ * (z + b * ‖z‖) / (‖z‖ + b * z)

private theorem norm_add_mul_norm (b : ℝ) (z : ℂ) :
    ‖z + b * (‖z‖ : ℂ)‖ = ‖(‖z‖ : ℂ) + b * z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have h : z.re * z.re + z.im * z.im = ‖z‖ * ‖z‖ := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  linear_combination (1 - b ^ 2) * h

private theorem norm_add_ne_zero {b : ℝ} (hb : |b| < 1) {z : ℂ} (hz : z ≠ 0) :
    (‖z‖ : ℂ) + b * z ≠ 0 := fun h => by
  have h1 : ‖(‖z‖ : ℂ)‖ = ‖(b : ℂ) * z‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  rw [norm_real, norm_norm, norm_mul, norm_real, Real.norm_eq_abs] at h1
  nlinarith [norm_pos_iff.2 hz]

/-- The squeeze of the circle keeps the radius. -/
theorem norm_squeezeCircle {b : ℝ} (hb : |b| < 1) (z : ℂ) : ‖squeezeCircle b z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [squeezeCircle]
  · rw [squeezeCircle, norm_div, norm_mul, norm_real, norm_norm, norm_add_mul_norm,
      mul_div_assoc, div_self (norm_ne_zero_iff.2 (norm_add_ne_zero hb hz)), mul_one]

/-- The opposite parameter gives the inverse. -/
theorem squeezeCircle_neg {b : ℝ} (hb : |b| < 1) (z : ℂ) :
    squeezeCircle (-b) (squeezeCircle b z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [squeezeCircle]
  · have hm := norm_squeezeCircle hb z
    have he : squeezeCircle b z * (‖z‖ + b * z) = ‖z‖ * (z + b * ‖z‖) :=
      div_mul_cancel₀ _ (norm_add_ne_zero hb hz)
    have hne := norm_add_ne_zero (b := -b) (by rwa [abs_neg]) (z := squeezeCircle b z)
      (norm_ne_zero_iff.1 (hm.symm ▸ norm_ne_zero_iff.2 hz))
    rw [hm] at hne
    rw [squeezeCircle, hm, div_eq_iff hne]
    push_cast
    linear_combination he

/-- The squeeze of circles is smooth off the origin. -/
theorem contDiffAt_squeezeCircle {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hlt : ∀ t, |b t| < 1)
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z => squeezeCircle (b ‖z‖) z) z := by
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have hbn : ContDiffAt ℝ ∞ (fun z : ℂ => (b ‖z‖ : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (hb.contDiffAt.comp z (contDiffAt_norm ℝ hz))
  simp only [squeezeCircle, div_eq_mul_inv]
  exact (hn.mul (contDiffAt_id.add (hbn.mul hn))).mul
    ((contDiffAt_inv ℝ (norm_add_ne_zero (hlt _) hz)).comp z (hn.add (hbn.mul contDiffAt_id)))

/-- The point of radius `r` with the coordinate `u` beside the hole of centre `c`. -/
def holePoint (c r u : ℝ) : ℂ := r * (√(c ^ 2 - u ^ 2) / c : ℝ) + r * (-u / c : ℝ) * I

/-- The angle after the squeeze, with the factor `k` on the tangents of the half angles. -/
def holeAngle (k c u : ℝ) : ℝ := -(2 * Real.arctan (k * (u / (c + √(c ^ 2 - u ^ 2)))))

theorem holePoint_re (c r u : ℝ) : (holePoint c r u).re = r * (√(c ^ 2 - u ^ 2) / c) := by
  simp [holePoint]

theorem holePoint_im (c r u : ℝ) : (holePoint c r u).im = r * (-u / c) := by simp [holePoint]

/-- The radius of a point is `r`. -/
theorem norm_holePoint {c r u : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hu : |u| ≤ c) :
    ‖holePoint c r u‖ = r := by
  have h : 0 ≤ c ^ 2 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply, holePoint_re,
    holePoint_im]
  field_simp
  rw [Real.sq_sqrt h]
  ring

/-- **The hole is the unit disc** in the coordinates `u` and `(r ^ 2 - c ^ 2 + 1) / (2 r)`. -/
theorem norm_holePoint_sub_le_iff {c r u : ℝ} (hc : 1 < c) (hr : 0 < r) (hu : |u| ≤ c) :
    ‖holePoint c r u - c‖ ≤ 1 ↔ u ^ 2 + ((r ^ 2 - (c ^ 2 - 1)) / (2 * r)) ^ 2 ≤ 1 := by
  have h : 0 ≤ c ^ 2 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have h0 : 0 < c ^ 2 - 1 := by nlinarith
  set s := √(c ^ 2 - u ^ 2)
  set v := (r ^ 2 - (c ^ 2 - 1)) / (2 * r) with hv
  set w := (r ^ 2 + (c ^ 2 - 1)) / (2 * r) with hw
  have hw0 : 0 < w := div_pos (by positivity) (by positivity)
  have hwv : w ^ 2 = v ^ 2 + (c ^ 2 - 1) := by rw [hw, hv]; field_simp; ring
  have hs : s ^ 2 = c ^ 2 - u ^ 2 := Real.sq_sqrt h
  have key : ‖holePoint c r u - c‖ ^ 2 - 1 = 2 * r * (w - s) := by
    rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, holePoint_re, holePoint_im,
      ofReal_re, ofReal_im, hw]
    field_simp
    linear_combination (r ^ 2) * hs
  have e : ‖holePoint c r u - c‖ ≤ 1 ↔ w ≤ s := by
    rw [← sq_le_one_iff₀ (norm_nonneg _)]
    constructor <;> intro hh
    · by_contra hne
      have := mul_pos (mul_pos two_pos hr) (sub_pos.2 (not_le.1 hne))
      linarith
    · nlinarith
  rw [e]
  constructor <;> intro hh
  · nlinarith [pow_le_pow_left₀ hw0.le hh 2]
  · exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) (by rw [hwv, hs]; linarith)

/-- A point of the hole has a coordinate `u` with `|u| ≤ 1`. -/
theorem exists_holePoint_eq {c : ℝ} (hc : 1 < c) {z : ℂ} (hz : ‖z - c‖ ≤ 1) :
    0 < ‖z‖ ∧ ∃ u, |u| ≤ 1 ∧ holePoint c ‖z‖ u = z := by
  have hz' := (sq_le_one_iff₀ (norm_nonneg _)).2 hz
  rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    at hz'
  have hre : 0 < z.re := by nlinarith [mul_self_nonneg z.im]
  have hr : 0 < ‖z‖ := hre.trans_le (re_le_norm z)
  have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  set u := -c * z.im / ‖z‖ with hu
  have hu1 : u ^ 2 ≤ 1 := by
    rw [hu, div_pow, div_le_one (by positivity), hn]
    nlinarith [sq_nonneg (c * z.re - (c ^ 2 - 1)),
      mul_le_mul_of_nonneg_left hz' (by nlinarith : (0 : ℝ) ≤ c ^ 2 - 1)]
  have huc : |u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  refine ⟨hr, u, huc, ?_⟩
  have hs : √(c ^ 2 - u ^ 2) = c * z.re / ‖z‖ := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity), hu]
    field_simp
    linear_combination hn
  apply Complex.ext
  · rw [holePoint_re, hs]; field_simp
  · rw [holePoint_im, hu]; field_simp

/-- The squeeze sends the point to its radius at the angle `holeAngle`. -/
theorem squeezeCircle_holePoint {k c r u : ℝ} (hk : 0 < k) (hc : 0 < c) (hr : 0 < r)
    (hu : |u| < c) :
    squeezeCircle ((1 - k) / (1 + k)) (holePoint c r u) = r * exp (holeAngle k c u * I) := by
  have hsq : 0 < c ^ 2 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  set s := √(c ^ 2 - u ^ 2) with hs'
  have hs : s ^ 2 = c ^ 2 - u ^ 2 := Real.sq_sqrt hsq.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hsq
  set x := k * (u / (c + s)) with hx
  have hb : |(1 - k) / (1 + k)| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.2 (by linarith)), abs_of_pos (a := 1 + k) (by linarith),
      abs_lt]
    constructor <;> linarith
  set t := Real.arctan x
  have hc1 : Real.cos (-(2 * t)) = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [Real.cos_neg, Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have hs1 : Real.sin (-(2 * t)) = -(2 * x) / (1 + x ^ 2) := by
    rw [Real.sin_neg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    generalize √(1 + x ^ 2) = q at hq ⊢
    rw [← hq]
    field_simp
  have hne := norm_add_ne_zero hb (z := holePoint c r u) fun h => by
    have := congrArg Complex.re h
    rw [holePoint_re, zero_re] at this
    rw [← hs'] at this
    nlinarith [mul_pos hr (div_pos hs0 hc)]
  rw [squeezeCircle, norm_holePoint hc hr.le hu.le, div_eq_iff (by
    simpa [norm_holePoint hc hr.le hu.le] using hne)]
  set T := u / (c + s)
  have e1 : s / c = (1 - T ^ 2) / (1 + T ^ 2) := by
    simp only [T]
    field_simp
    linear_combination (c + s) * hs
  have e2 : -u / c = -(2 * T) / (1 + T ^ 2) := by
    simp only [T]
    field_simp
    linear_combination (-u) * hs
  have hkT : (1 : ℝ) + (k * T) ^ 2 ≠ 0 := by positivity
  apply Complex.ext
  all_goals
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, holePoint_re, holePoint_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, holeAngle, ← hs']
  all_goals
    simp only [show Real.arctan (k * (u / (c + s))) = t from rfl, hc1, hs1, e1, e2, hx]
    field_simp
    ring

/-- The angle of a point is within `2 k` of the axis, and decreases strictly. -/
theorem abs_holeAngle_le {k c u : ℝ} (hk : 0 ≤ k) (hc : 0 < c) :
    |holeAngle k c u| ≤ 2 * k * (|u| / c) := by
  have hs := Real.sqrt_nonneg (c ^ 2 - u ^ 2)
  have habs : ∀ x, |Real.arctan x| ≤ |x| := fun x => by
    have key : ∀ y, 0 ≤ y → |Real.arctan y| ≤ y := fun y hy => by
      rw [abs_of_nonneg (Real.arctan_nonneg.2 hy)]
      calc Real.arctan y ≤ Real.tan (Real.arctan y) :=
            Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
        _ = y := Real.tan_arctan y
    rcases le_total 0 x with hx | hx
    · exact (key x hx).trans (le_abs_self x)
    · simpa [Real.arctan_neg, abs_of_nonpos hx] using key (-x) (neg_nonneg.2 hx)
  rw [holeAngle, abs_neg, abs_mul, abs_two]
  have h := habs (k * (u / (c + √(c ^ 2 - u ^ 2))))
  rw [abs_mul, abs_div, abs_of_nonneg hk, abs_of_pos (a := c + √(c ^ 2 - u ^ 2)) (by linarith)] at h
  have : |u| / (c + √(c ^ 2 - u ^ 2)) ≤ |u| / c :=
    div_le_div_of_nonneg_left (abs_nonneg u) hc (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left this hk]

/-- The angle of the coordinate has a negative derivative. -/
theorem exists_hasDerivAt_holeAngle {k c u : ℝ} (hk : 0 < k) (hu : |u| < c) :
    ∃ D, HasDerivAt (holeAngle k c) D u ∧ D < 0 := by
  have hsq : 0 < c ^ 2 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  set s := √(c ^ 2 - u ^ 2) with hs'
  have hs0 : 0 < s := Real.sqrt_pos.2 hsq
  have hc : 0 < c := (abs_nonneg u).trans_lt hu
  have h1 : HasDerivAt (fun u => c + √(c ^ 2 - u ^ 2)) (-(2 * u) / (2 * s)) u :=
    (((hasDerivAt_pow 2 u).const_sub (c ^ 2)).sqrt hsq.ne').const_add c |>.congr_deriv (by
      simp [hs'])
  have h2 := (((hasDerivAt_id u).div h1 (by positivity)).const_mul k).arctan.const_mul 2 |>.neg
  refine ⟨_, h2, ?_⟩
  simp only [id, one_mul, Left.neg_neg_iff]
  have : 0 < (c + √(c ^ 2 - u ^ 2)) - u * (-(2 * u) / (2 * s)) := by
    have : u * (-(2 * u) / (2 * s)) ≤ 0 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith [Real.sqrt_nonneg (c ^ 2 - u ^ 2)]
  positivity

/-- The angle of the coordinate decreases strictly. -/
theorem strictAntiOn_holeAngle {k c : ℝ} (hk : 0 < k) : StrictAntiOn (holeAngle k c) (Ioo (-c) c) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun u hu => by
      obtain ⟨D, hD, -⟩ := exists_hasDerivAt_holeAngle hk (abs_lt.2 hu)
      exact hD.continuousAt.continuousWithinAt)
    fun u hu => by
      obtain ⟨D, hD, hD0⟩ := exists_hasDerivAt_holeAngle hk (abs_lt.2 (show u ∈ Ioo (-c) c from interior_subset hu))
      rwa [hD.deriv]

/-- **The twist of space**: a squeeze and a rotation of each circle about the axis, trivial near
the axis. -/
theorem exists_twist {b α : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hα : ContDiff ℝ ∞ α)
    (hlt : ∀ t, |b t| < 1) {δ : ℝ} (hδ : 0 < δ) (hb0 : ∀ t ≤ δ, b t = 0)
    (hα0 : ∀ t ≤ δ, α t = 0) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) T ∧
      ∀ v, planeCoord (T v) =
          exp (α ‖planeCoord v‖ * I) * squeezeCircle (b ‖planeCoord v‖) (planeCoord v) ∧
        ‖planeCoord (T v)‖ = ‖planeCoord v‖ ∧ T v 2 = v 2 := by
  let F : ℂ → ℂ := fun z => exp (α ‖z‖ * I) * squeezeCircle (b ‖z‖) z
  let G : ℂ → ℂ := fun z => squeezeCircle (-b ‖z‖) (exp (-α ‖z‖ * I) * z)
  have hFn : ∀ z, ‖F z‖ = ‖z‖ := fun z => by
    simp [F, norm_squeezeCircle (hlt _), norm_exp_ofReal_mul_I]
  have hlt' : ∀ t, |-b t| < 1 := fun t => by rw [abs_neg]; exact hlt t
  have hexp : ∀ t : ℝ, ‖exp (-(t : ℂ) * I)‖ = 1 := fun t => by
    rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have hGn : ∀ z, ‖G z‖ = ‖z‖ := fun z => by
    simp only [G, norm_squeezeCircle (hlt' _), norm_mul, hexp, one_mul]
  have hee : ∀ t : ℝ, exp (-(t : ℂ) * I) * exp (t * I) = 1 := fun t => by
    rw [← exp_add]; simp
  have hGF : ∀ z, G (F z) = z := fun z => by
    show squeezeCircle (-b ‖F z‖) _ = z
    rw [hFn, ← mul_assoc, hee, one_mul, squeezeCircle_neg (hlt _)]
  have hFG : ∀ z, F (G z) = z := fun z => by
    show exp _ * squeezeCircle (b ‖G z‖) (squeezeCircle (-b ‖z‖) _) = z
    rw [hGn]
    have h := squeezeCircle_neg (hlt' ‖z‖) (exp (-α ‖z‖ * I) * z)
    rw [neg_neg] at h
    rw [h, ← mul_assoc, mul_comm (exp _), hee, one_mul]
  have hnear : ∀ z : ℂ, ‖z‖ ≤ δ → F z = z ∧ G z = z := fun z hz => by
    have : squeezeCircle 0 z = z := by
      rcases eq_or_ne z 0 with rfl | hne
      · simp [squeezeCircle]
      · have : (‖z‖ : ℂ) ≠ 0 := by simpa using hne
        simp [squeezeCircle, mul_div_cancel_left₀, this]
    simp [F, G, hb0 _ hz, hα0 _ hz, this]
  have hsm : ∀ H : ℂ → ℂ, (∀ z, ‖z‖ ≤ δ → H z = z) → (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) →
      ContDiff ℝ ∞ H := fun H h1 h2 => contDiff_iff_contDiffAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
        (eventually_le_nhds hδ)] with y hy using h1 y hy
    · exact h2 z hz
  have hrot : ∀ (β : ℝ → ℝ), ContDiff ℝ ∞ β → ∀ z : ℂ, z ≠ 0 →
      ContDiffAt ℝ ∞ (fun z : ℂ => exp (β ‖z‖ * I)) z := fun β hβ z hz =>
    ((ofRealCLM.contDiff.contDiffAt.comp z
      (hβ.contDiffAt.comp z (contDiffAt_norm ℝ hz))).mul contDiffAt_const).cexp
  have hF : ContDiff ℝ ∞ F := hsm F (fun z hz => (hnear z hz).1) fun z hz =>
    (hrot α hα z hz).mul (contDiffAt_squeezeCircle hb hlt hz)
  have hG : ContDiff ℝ ∞ G := hsm G (fun z hz => (hnear z hz).2) fun z hz => by
    have hne : exp (-(α ‖z‖ : ℂ) * I) * z ≠ 0 := mul_ne_zero (exp_ne_zero _) hz
    have hr : ContDiffAt ℝ ∞ (fun y : ℂ => exp (-(α ‖y‖ : ℂ) * I) * y) z := by
      have h' := (hrot (fun t => -α t) hα.neg z hz).mul contDiffAt_id
      simpa [Pi.mul_def] using h'
    have h := ContDiffAt.comp (f := fun y : ℂ => exp (-(α ‖y‖ : ℂ) * I) * y) z
      (contDiffAt_squeezeCircle (b := fun t => -b t) hb.neg hlt' hne) hr
    refine h.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [G, comp_apply, norm_mul, hexp, one_mul]
  let lift : (ℂ → ℂ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun f v => !₂[(f (planeCoord v)).re, (f (planeCoord v)).im, v 2]
  have hlift : ∀ f v, planeCoord (lift f v) = f (planeCoord v) ∧ lift f v 2 = v 2 := fun f v =>
    ⟨by rw [planeCoord_apply]; apply Complex.ext <;> simp [lift], by simp [lift]⟩
  have hext : ∀ v w : EuclideanSpace ℝ (Fin 3), planeCoord v = planeCoord w → v 2 = w 2 → v = w :=
    fun v w h h2 => by
    rw [planeCoord_apply, planeCoord_apply] at h
    ext i
    fin_cases i
    exacts [congrArg Complex.re h, congrArg Complex.im h, h2]
  have hliftc : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (lift f) := fun f hf => by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact reCLM.contDiff.comp (hf.comp planeCoord.contDiff)
    · exact imCLM.contDiff.comp (hf.comp planeCoord.contDiff)
    · exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  let T : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := lift F
      invFun := lift G
      left_inv := fun v => hext _ _ (by simp [hlift, hGF]) (by simp [hlift])
      right_inv := fun v => hext _ _ (by simp [hlift, hFG]) (by simp [hlift])
      contMDiff_toFun := (hliftc _ hF).contMDiff
      contMDiff_invFun := (hliftc _ hG).contMDiff }
  refine ⟨T, fun v => ?_, fun v => ⟨(hlift F v).1, (congrArg _ (hlift F v).1).trans (hFn _),
    (hlift F v).2⟩⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ (fun y _ => T.isLocalDiffeomorph y)
    (x₀ := 0) (mem_univ _) ?_ (mem_univ v)
  refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
  filter_upwards [(planeCoord.continuous.norm.tendsto' 0 0 (by simp)).eventually
    (eventually_le_nhds hδ)] with y hy
  exact (hext _ _ ((hlift F y).1.trans (hnear _ hy).1) (hlift F y).2).symm

end GilmerMasbaum

end
