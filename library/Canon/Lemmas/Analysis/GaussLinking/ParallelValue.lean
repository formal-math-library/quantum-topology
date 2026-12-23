/-
The Gauss linking integral of the plane unit circle and a curve that winds around it.
-/
import Canon.Lemmas.Analysis.GaussLinking.Covering

/-!
# The Gauss linking integral of a circle and its twisted parallels

The curve `t ↦ (cos t, sin t, cos (k t)) / (√2 - sin (k t))` is the stereographic image of the
curve `t ↦ (e^{it}, e^{ikt}) / √2` of the 3-sphere; it runs once along the plane unit circle while
winding `k` times around it.  Its Gauss linking integral with the plane unit circle is `-k` times
that of the two circles of the Hopf link (`GaussLinking.gaussLinking_planeCircle_parallelCurve`).

The proof deforms the curve, in the complement of the unit circle, to a circle in the plane
`y = 0` run `k` times, and this circle to the second circle of the Hopf link run backwards.
-/

open Real

noncomputable section

namespace GaussLinking

/-- The plane unit circle `s ↦ (cos s, sin s, 0)`. -/
def planeCircle (s : ℝ) : ℝ × ℝ × ℝ := (cos s, sin s, 0)

/-- The curve `t ↦ (cos t, sin t, cos (k t)) / (√2 - sin (k t))`. -/
def parallelCurve (k : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (cos t / (√2 - sin (k * t)), sin t / (√2 - sin (k * t)), cos (k * t) / (√2 - sin (k * t)))

/-- The circle `τ ↦ (1, 0, cos τ) / (√2 - sin τ)` of the plane `y = 0`. -/
def meridianCurve (τ : ℝ) : ℝ × ℝ × ℝ := (1 / (√2 - sin τ), 0, cos τ / (√2 - sin τ))

/-- The denominator `√2 - sin x` is positive. -/
theorem sqrt_two_sub_sin_pos (x : ℝ) : 0 < √2 - sin x := by
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [sin_le_one x]

/-- Where the sine vanishes, so does the sine of every integer multiple. -/
theorem sin_int_mul_eq_zero {t : ℝ} (h : sin t = 0) (k : ℤ) : sin (k * t) = 0 := by
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 h
  have : (k : ℝ) * (n * π) = ((k * n : ℤ) : ℝ) * π := by push_cast; ring
  rw [this, Real.sin_int_mul_pi]

/-- The plane unit circle is a smooth curve. -/
theorem contDiff_planeCircle {n : WithTop ℕ∞} : ContDiff ℝ n planeCircle :=
  contDiff_cos.prodMk (contDiff_sin.prodMk contDiff_const)

/-- The plane unit circle has period `2π`. -/
theorem periodic_planeCircle : Function.Periodic planeCircle (2 * π) := fun s => by
  simp [planeCircle]

/-! ### First deformation: unwinding the curve along the circle -/

/-- The parameter of the deformations: it is `0` at `u = 0`, `1` at `u = π / 2`, and stays in
`[0, 1]`. -/
def param (u : ℝ) : ℝ := sin u ^ 2

/-- The parameter of the deformations is nonnegative. -/
theorem param_nonneg (u : ℝ) : 0 ≤ param u := sq_nonneg _

/-- The parameter of the deformations is at most `1`. -/
theorem param_le_one (u : ℝ) : param u ≤ 1 := by
  unfold param
  nlinarith [sin_sq_add_cos_sq u, sq_nonneg (cos u)]

/-- The parameter of the deformations is `0` at `u = 0`. -/
theorem param_zero : param 0 = 0 := by simp [param]

/-- The parameter of the deformations is `1` at `u = π / 2`. -/
theorem param_pi_div_two : param (π / 2) = 1 := by simp [param]

/-- First coordinate of the first deformation, before normalisation. -/
def zeta (u t : ℝ) : ℝ := (1 - param u) * cos t + param u

/-- Second coordinate of the first deformation, before normalisation. -/
def eta (u t : ℝ) : ℝ := (1 - param u) * sin t

/-- The squared length of the horizontal part of the first deformation. -/
theorem zeta_sq_add_eta_sq (u t : ℝ) :
    zeta u t ^ 2 + eta u t ^ 2 = 1 - 2 * param u * (1 - param u) * (1 - cos t) := by
  unfold zeta eta
  linear_combination (1 - param u) ^ 2 * sin_sq_add_cos_sq t

/-- The horizontal part of the first deformation has length at most `1`. -/
theorem zeta_sq_add_eta_sq_le_one (u t : ℝ) : zeta u t ^ 2 + eta u t ^ 2 ≤ 1 := by
  rw [zeta_sq_add_eta_sq]
  have h := mul_nonneg (mul_nonneg (param_nonneg u) (sub_nonneg.2 (param_le_one u)))
    (sub_nonneg.2 (cos_le_one t))
  linarith

/-- The height factor `√(2 - ζ² - η²)` of the first deformation. -/
def height (u t : ℝ) : ℝ := √(2 - zeta u t ^ 2 - eta u t ^ 2)

/-- The square of the height factor. -/
theorem height_sq (u t : ℝ) : height u t ^ 2 = 2 - zeta u t ^ 2 - eta u t ^ 2 := by
  unfold height
  rw [Real.sq_sqrt]
  linarith [zeta_sq_add_eta_sq_le_one u t]

/-- The height factor is at least `1`. -/
theorem one_le_height (u t : ℝ) : 1 ≤ height u t := by
  unfold height
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_le_sqrt (by linarith [zeta_sq_add_eta_sq_le_one u t])

/-- The height factor is at most `√2`. -/
theorem height_le (u t : ℝ) : height u t ≤ √2 := by
  unfold height
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (zeta u t), sq_nonneg (eta u t)])

/-- The denominator of the first deformation. -/
def denom (k : ℤ) (u t : ℝ) : ℝ := √2 - height u t * sin (k * t)

/-- The denominator of the first deformation does not vanish. -/
theorem denom_ne_zero (k : ℤ) (u t : ℝ) : denom k u t ≠ 0 := by
  intro h
  have hB1 := one_le_height u t
  have hB2 := height_le u t
  have hs := sin_le_one ((k : ℝ) * t)
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  unfold denom at h
  -- the product is at most `height`, hence equality everywhere
  have hsin : sin ((k : ℝ) * t) = 1 := by
    by_contra hne
    have hlt : sin ((k : ℝ) * t) < 1 := lt_of_le_of_ne hs hne
    nlinarith
  have hB : height u t = √2 := by
    rw [hsin] at h
    linarith
  have hsq : zeta u t ^ 2 + eta u t ^ 2 = 0 := by
    have := height_sq u t
    rw [hB, Real.sq_sqrt (by norm_num)] at this
    linarith
  have hζ : zeta u t = 0 := by nlinarith [sq_nonneg (zeta u t), sq_nonneg (eta u t)]
  have hη : eta u t = 0 := by nlinarith [sq_nonneg (zeta u t), sq_nonneg (eta u t)]
  unfold eta at hη
  rcases mul_eq_zero.1 hη with hp | ht
  · unfold zeta at hζ
    rw [hp, zero_mul, zero_add] at hζ
    linarith
  · rw [sin_int_mul_eq_zero ht k] at hsin
    exact zero_ne_one hsin

/-- The first deformation: at `u = 0` it is the curve `parallelCurve k`, at `u = π / 2` it is the
circle `meridianCurve` run `k` times. -/
def unwind (k : ℤ) (u t : ℝ) : ℝ × ℝ × ℝ :=
  (zeta u t / denom k u t, eta u t / denom k u t, height u t * cos (k * t) / denom k u t)

/-- The first deformation starts at the curve `parallelCurve k`. -/
theorem unwind_zero (k : ℤ) : unwind k 0 = parallelCurve k := by
  funext t
  have hz : zeta 0 t = cos t := by simp [zeta, param_zero]
  have he : eta 0 t = sin t := by simp [eta, param_zero]
  have hh : height 0 t = 1 := by
    unfold height
    rw [hz, he]
    have : 2 - cos t ^ 2 - sin t ^ 2 = 1 := by linarith [sin_sq_add_cos_sq t]
    rw [this, Real.sqrt_one]
  simp [unwind, parallelCurve, denom, hz, he, hh]

/-- The first deformation ends at the circle `meridianCurve` run `k` times. -/
theorem unwind_pi_div_two (k : ℤ) : unwind k (π / 2) = fun t => meridianCurve (k * t) := by
  funext t
  have hz : zeta (π / 2) t = 1 := by simp [zeta, param_pi_div_two]
  have he : eta (π / 2) t = 0 := by simp [eta, param_pi_div_two]
  have hh : height (π / 2) t = 1 := by
    unfold height
    rw [hz, he]
    norm_num
  simp [unwind, meridianCurve, denom, hz, he, hh]

/-- The parameter of the deformations is a smooth function. -/
theorem contDiff_param {n : WithTop ℕ∞} : ContDiff ℝ n param := contDiff_sin.pow 2

/-- The first deformation is jointly smooth. -/
theorem contDiff_unwind (k : ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ => unwind k p.1 p.2 := by
  have hp : ContDiff ℝ n fun p : ℝ × ℝ => param p.1 := contDiff_param.comp contDiff_fst
  have hc : ContDiff ℝ n fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ n fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hkt : ContDiff ℝ n fun p : ℝ × ℝ => (k : ℝ) * p.2 := contDiff_const.mul contDiff_snd
  have hz : ContDiff ℝ n fun p : ℝ × ℝ => zeta p.1 p.2 :=
    ((contDiff_const.sub hp).mul hc).add hp
  have he : ContDiff ℝ n fun p : ℝ × ℝ => eta p.1 p.2 := (contDiff_const.sub hp).mul hs
  have hh : ContDiff ℝ n fun p : ℝ × ℝ => height p.1 p.2 := by
    refine ContDiff.sqrt ((contDiff_const.sub (hz.pow 2)).sub (he.pow 2)) fun p => ?_
    have := zeta_sq_add_eta_sq_le_one p.1 p.2
    intro h0
    linarith
  have hd : ContDiff ℝ n fun p : ℝ × ℝ => denom k p.1 p.2 :=
    contDiff_const.sub (hh.mul (contDiff_sin.comp hkt))
  have hd0 : ∀ p : ℝ × ℝ, denom k p.1 p.2 ≠ 0 := fun p => denom_ne_zero k p.1 p.2
  exact (hz.div hd hd0).prodMk ((he.div hd hd0).prodMk
    ((hh.mul (contDiff_cos.comp hkt)).div hd hd0))

/-- The curves of the first deformation have period `2π`. -/
theorem unwind_periodic (k : ℤ) (u t : ℝ) : unwind k u (t + 2 * π) = unwind k u t := by
  have h1 : (k : ℝ) * (t + 2 * π) = k * t + k * (2 * π) := by ring
  simp only [unwind, denom, height, zeta, eta, cos_add_two_pi, sin_add_two_pi, h1,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The curves of the first deformation do not meet the plane unit circle. -/
theorem planeCircle_ne_unwind (k : ℤ) (u s t : ℝ) : planeCircle s ≠ unwind k u t := by
  intro h
  have hD := denom_ne_zero k u t
  have hB1 := one_le_height u t
  simp only [planeCircle, unwind, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  -- the third coordinate vanishes, so `cos (k t) = 0`
  have hc : cos ((k : ℝ) * t) = 0 := by
    have := (div_eq_zero_iff.1 h3.symm).resolve_right hD
    rcases mul_eq_zero.1 this with hB | hc
    · linarith
    · exact hc
  have hσ : sin ((k : ℝ) * t) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq ((k : ℝ) * t)
    rw [hc] at this
    linarith
  -- the first two coordinates lie on the unit circle
  have hz : zeta u t = cos s * denom k u t := by rw [h1]; field_simp
  have he : eta u t = sin s * denom k u t := by rw [h2]; field_simp
  have hsq : zeta u t ^ 2 + eta u t ^ 2 = denom k u t ^ 2 := by
    rw [hz, he]
    nlinarith [sin_sq_add_cos_sq s]
  have hB := height_sq u t
  have h22 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  -- hence `height = √2 * sin (k t)` and the denominator vanishes
  have key : height u t = √2 * sin ((k : ℝ) * t) := by
    have : height u t * (height u t - √2 * sin ((k : ℝ) * t)) = 0 := by
      unfold denom at hsq
      nlinarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  apply hD
  unfold denom
  rw [key]
  linear_combination (-√2) * hσ

/-! ### Second deformation: moving the circle onto the circle of the Hopf link -/

/-- The second deformation: at `u = 0` it is the circle `meridianCurve`, at `u = π / 2` it is the
circle `τ ↦ (1 + sin τ, 0, cos τ)`. -/
def slide (u τ : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - param u) / (√2 - sin τ) + param u * (1 + sin τ), 0,
    (1 - param u) * cos τ / (√2 - sin τ) + param u * cos τ)

/-- The second deformation starts at the circle `meridianCurve`. -/
theorem slide_zero : slide 0 = meridianCurve := by
  funext τ
  simp [slide, meridianCurve, param_zero]

/-- The second deformation ends at the circle `τ ↦ (1 + sin τ, 0, cos τ)`. -/
theorem slide_pi_div_two : slide (π / 2) = fun τ => (1 + sin τ, 0, cos τ) := by
  funext τ
  simp [slide, param_pi_div_two]

/-- The second deformation is jointly smooth. -/
theorem contDiff_slide {n : WithTop ℕ∞} : ContDiff ℝ n fun p : ℝ × ℝ => slide p.1 p.2 := by
  have hp : ContDiff ℝ n fun p : ℝ × ℝ => param p.1 := contDiff_param.comp contDiff_fst
  have hc : ContDiff ℝ n fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ n fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hd : ContDiff ℝ n fun p : ℝ × ℝ => √2 - sin p.2 := contDiff_const.sub hs
  have hd0 : ∀ p : ℝ × ℝ, √2 - sin p.2 ≠ 0 := fun p => (sqrt_two_sub_sin_pos p.2).ne'
  exact (((contDiff_const.sub hp).div hd hd0).add (hp.mul (contDiff_const.add hs))).prodMk
    (contDiff_const.prodMk ((((contDiff_const.sub hp).mul hc).div hd hd0).add (hp.mul hc)))

/-- The curves of the second deformation have period `2π`. -/
theorem slide_periodic (u τ : ℝ) : slide u (τ + 2 * π) = slide u τ := by
  simp [slide]

/-- The curves of the second deformation do not meet the plane unit circle. -/
theorem planeCircle_ne_slide (u s τ : ℝ) : planeCircle s ≠ slide u τ := by
  intro h
  have hp0 := param_nonneg u
  have hp1 := param_le_one u
  have hd := sqrt_two_sub_sin_pos τ
  have h2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h22 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [planeCircle, slide, Prod.mk.injEq] at h
  obtain ⟨h1, h2', h3⟩ := h
  -- the bracket multiplying `cos τ` in the third coordinate is positive
  have hbr : 0 < (1 - param u) / (√2 - sin τ) + param u := by
    rcases eq_or_lt_of_le hp1 with hp | hp
    · rw [hp]; norm_num
    · have : 0 < (1 - param u) / (√2 - sin τ) := div_pos (by linarith) hd
      linarith
  have hc : cos τ = 0 := by
    have : cos τ * ((1 - param u) / (√2 - sin τ) + param u) = 0 := by
      rw [h3]; ring
    exact (mul_eq_zero.1 this).resolve_right hbr.ne'
  have hσ : sin τ ^ 2 = 1 := by
    have := sin_sq_add_cos_sq τ
    rw [hc] at this
    linarith
  -- the first coordinate is `cos s = ± 1`
  have hcs : cos s ^ 2 = 1 := by
    have := sin_sq_add_cos_sq s
    rw [h2'] at this
    linarith
  have hx : cos s * (√2 - sin τ) = (1 - param u) + param u * (1 + sin τ) * (√2 - sin τ) := by
    rw [h1]; field_simp
  have hσ' : sin τ = 1 ∨ sin τ = -1 := by
    have : (sin τ - 1) * (sin τ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hcs' : cos s = 1 ∨ cos s = -1 := by
    have : (cos s - 1) * (cos s + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hσ' with hσ1 | hσ1 <;> rcases hcs' with hc1 | hc1 <;> rw [hσ1, hc1] at hx <;>
    nlinarith

/-! ### The value -/

/-- The circle `meridianCurve` is a smooth curve. -/
theorem contDiff_meridianCurve {n : WithTop ℕ∞} : ContDiff ℝ n meridianCurve := by
  rw [← slide_zero]
  exact ContDiff.comp (g := fun p : ℝ × ℝ => slide p.1 p.2) (f := fun τ : ℝ => ((0 : ℝ), τ))
    contDiff_slide (contDiff_const.prodMk contDiff_id)

/-- The circle `meridianCurve` has period `2π`. -/
theorem periodic_meridianCurve : Function.Periodic meridianCurve (2 * π) := fun τ => by
  rw [← slide_zero]
  exact slide_periodic 0 τ

/-- The circle `meridianCurve` does not meet the plane unit circle. -/
theorem planeCircle_ne_meridianCurve (s τ : ℝ) : planeCircle s ≠ meridianCurve τ := by
  rw [← slide_zero]
  exact planeCircle_ne_slide 0 s τ

/-- The curve `parallelCurve k` is periodic. -/
theorem periodic_parallelCurve (k : ℤ) : Function.Periodic (parallelCurve k) (2 * π) := fun t => by
  rw [← unwind_zero]
  exact unwind_periodic k 0 t

/-- The curve `parallelCurve k` is smooth. -/
theorem contDiff_parallelCurve (k : ℤ) {n : WithTop ℕ∞} : ContDiff ℝ n (parallelCurve k) := by
  rw [← unwind_zero]
  exact ContDiff.comp (g := fun p : ℝ × ℝ => unwind k p.1 p.2) (f := fun t : ℝ => ((0 : ℝ), t))
    (contDiff_unwind k) (contDiff_const.prodMk contDiff_id)

/-- The curve `parallelCurve k` does not meet the plane unit circle. -/
theorem planeCircle_ne_parallelCurve (k : ℤ) (s t : ℝ) : planeCircle s ≠ parallelCurve k t := by
  rw [← unwind_zero]
  exact planeCircle_ne_unwind k 0 s t

/-- The Gauss linking integral of the plane unit circle and the curve
`t ↦ (cos t, sin t, cos (k t)) / (√2 - sin (k t))`, which winds `k` times around it, is `-k` times
the Gauss linking integral of the two circles of the Hopf link. -/
theorem gaussLinking_planeCircle_parallelCurve (k : ℤ) :
    gaussLinking (2 * π) planeCircle (parallelCurve k) =
      -k * gaussLinking (2 * π) planeCircle (fun t => (1 + cos t, 0, sin t)) := by
  have h1 : gaussLinking (2 * π) planeCircle (parallelCurve k) =
      gaussLinking (2 * π) planeCircle (fun t => meridianCurve (k * t)) := by
    have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => planeCircle p.2 :=
      contDiff_planeCircle.comp contDiff_snd
    have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => unwind k p.1 p.2 := contDiff_unwind k
    have h := gaussLinking_eq_of_smooth_family (g₁ := fun _ s => planeCircle s)
      (g₂ := fun u t => unwind k u t) (T := 2 * π) hc hu (fun _ s => periodic_planeCircle s)
      (unwind_periodic k) (fun u s t => planeCircle_ne_unwind k u s t) 0 (π / 2)
    have e0 : (fun t => unwind k 0 t) = parallelCurve k := unwind_zero k
    have e1 : (fun t => unwind k (π / 2) t) = fun t => meridianCurve (k * t) :=
      unwind_pi_div_two k
    rwa [e0, e1] at h
  have h2 : gaussLinking (2 * π) planeCircle (fun t => meridianCurve (k * t)) =
      k * gaussLinking (2 * π) planeCircle meridianCurve :=
    gaussLinking_comp_int_mul_right contDiff_planeCircle contDiff_meridianCurve
      periodic_meridianCurve planeCircle_ne_meridianCurve k
  have h3 : gaussLinking (2 * π) planeCircle meridianCurve =
      gaussLinking (2 * π) planeCircle (fun τ => (1 + sin τ, 0, cos τ)) := by
    have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => planeCircle p.2 :=
      contDiff_planeCircle.comp contDiff_snd
    have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => slide p.1 p.2 := contDiff_slide
    have h := gaussLinking_eq_of_smooth_family (g₁ := fun _ s => planeCircle s)
      (g₂ := fun u t => slide u t) (T := 2 * π) hc hu (fun _ s => periodic_planeCircle s)
      slide_periodic (fun u s t => planeCircle_ne_slide u s t) 0 (π / 2)
    have e0 : (fun t => slide 0 t) = meridianCurve := slide_zero
    have e1 : (fun t => slide (π / 2) t) = fun τ => (1 + sin τ, 0, cos τ) := slide_pi_div_two
    rwa [e0, e1] at h
  have h4 : gaussLinking (2 * π) planeCircle (fun τ => (1 + sin τ, 0, cos τ)) =
      -gaussLinking (2 * π) planeCircle (fun t => (1 + cos t, 0, sin t)) := by
    set H : ℝ → ℝ × ℝ × ℝ := fun t => (1 + cos t, 0, sin t) with hH
    have hHp : Function.Periodic H (2 * π) := fun t => by simp [hH]
    have hHp' : Function.Periodic (fun t => H (t + π / 2)) (2 * π) := fun t => by
      show H (t + 2 * π + π / 2) = H (t + π / 2)
      rw [show t + 2 * π + π / 2 = (t + π / 2) + 2 * π by ring]
      exact hHp _
    have e : (fun τ : ℝ => ((1 + sin τ, 0, cos τ) : ℝ × ℝ × ℝ)) =
        fun τ => (fun t => H (t + π / 2)) (-τ) := by
      funext τ
      have : -τ + π / 2 = π / 2 - τ := by ring
      simp [hH, this, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [e, gaussLinking_comp_neg_right _ hHp', gaussLinking_comp_add_right _ hHp]
  rw [h1, h2, h3, h4]
  ring

end GaussLinking
