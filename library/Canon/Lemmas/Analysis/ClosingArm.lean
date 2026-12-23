/-
The arm of a closing band: a band germ leaving a wall is continued to a straight flat band.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.PlanePartials

/-!
# The arm of a closing band

Let `H : ℝ × ℝ → ℝ × ℝ × ℝ` be a smooth band germ along its centre line `s ↦ H (s, 0)`, which
at `s = 0` leaves the wall `x = x₀` with increasing first coordinate.  The arm
`ClosingBand.arm H u` is a smooth map of the plane which is `H` for `s ≤ u` and, for `6 * u ≤ s`,
the straight flat band `(s, t) ↦ (c + M * s, y₀ + a * t, z₀)` with `a ≠ 0`; it is immersed along
its centre line, whose first coordinate increases.  Nothing is estimated: the transverse
derivative is sheared along the centre line until it has no first component, the centre line is
then damped to the straight line through the port, and the transverse derivative is frozen and
moved to a multiple of the second basis vector.

## Main definitions

* `ClosingBand.IsPortZone H κ u`: the hypotheses on the scale `u`.
* `ClosingBand.arm H u`: the arm.

## Main results

* `ClosingBand.eventually_isPortZone`: small scales satisfy the hypotheses.
* `ClosingBand.arm_of_le`, `ClosingBand.arm_of_ge`: the two ends of the arm.
* `ClosingBand.IsPortZone.injective_fderiv_arm`: the arm is immersed along its centre line.
* `ClosingBand.IsPortZone.strictMonoOn_armFst`: the first coordinate of the centre line increases.
* `ClosingBand.IsPortZone.abs_armCore_lt`: the other two coordinates of the centre line stay
  near those of the port.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace ClosingBand

open SmoothReparam

variable (H : ℝ × ℝ → ℝ × ℝ × ℝ)

/-- The velocity of the centre line of the germ `H`. -/
def tang (s : ℝ) : ℝ × ℝ × ℝ := fderiv ℝ H (s, 0) (1, 0)

/-- The transverse derivative of the germ `H` along its centre line. -/
def nrm (s : ℝ) : ℝ × ℝ × ℝ := fderiv ℝ H (s, 0) (0, 1)

/-- The transverse derivative sheared along the centre line: a combination of the transverse
derivative and the velocity with vanishing first component. -/
def shear (s : ℝ) : ℝ × ℝ × ℝ := (tang H s).1 • nrm H s - (nrm H s).1 • tang H s

/-- The parameter `s` frozen at `3 * u`: it is `s` for `s ≤ 3 * u` and `3 * u` for `4 * u ≤ s`. -/
def freeze (u s : ℝ) : ℝ := (1 - step (3 * u) (4 * u) s) * s + step (3 * u) (4 * u) s * (3 * u)

/-- The first coordinate of the centre line of the arm. -/
def armFst (u s : ℝ) : ℝ := (H (freeze u s, 0)).1 + 2 * (tang H 0).1 * (s - freeze u s)

/-- The centre line of the arm: the centre line of the germ, frozen, pushed on along the first
coordinate and damped to the line through the port. -/
def armCore (u s : ℝ) : ℝ × ℝ × ℝ :=
  (armFst H u s,
    (H (0, 0)).2.1 + (1 - step (3 * u) (4 * u) s) * ((H (freeze u s, 0)).2.1 - (H (0, 0)).2.1),
    (H (0, 0)).2.2 + (1 - step (3 * u) (4 * u) s) * ((H (freeze u s, 0)).2.2 - (H (0, 0)).2.2))

/-- The transverse coefficient of the straight end of the arm. -/
def armCoef (u : ℝ) : ℝ := (shear H (3 * u)).2.1 + if (shear H (3 * u)).2.1 = 0 then 1 else 0

/-- The transverse derivative of the arm: the sheared transverse derivative of the germ, frozen
and moved to a multiple of the second basis vector. -/
def armNormal (u s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - step (5 * u) (6 * u) s) • shear H (freeze u s) +
    step (5 * u) (6 * u) s • ((0 : ℝ), armCoef H u, (0 : ℝ))

/-- The arm of the germ `H` at the scale `u`. -/
def arm (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - step u (2 * u) q.1) • H q +
    step u (2 * u) q.1 • (armCore H u q.1 + q.2 • armNormal H u q.1)

/-- The scale `u` is small for the germ `H`: on `[0, 4 * u]` the first coordinate of the centre
line increases, with less than twice its initial speed, the germ is immersed along the centre
line, and the other two coordinates of the centre line stay within `κ` of their initial values. -/
def IsPortZone (κ u : ℝ) : Prop :=
  0 < u ∧ ContDiff ℝ ∞ H ∧ ∀ σ ∈ Icc 0 (4 * u), 0 < (tang H σ).1 ∧
    (tang H σ).1 < 2 * (tang H 0).1 ∧ Injective (fderiv ℝ H (σ, 0)) ∧
    |(H (σ, 0)).2.1 - (H (0, 0)).2.1| < κ ∧ |(H (σ, 0)).2.2 - (H (0, 0)).2.2| < κ

variable {H}

/-- The velocity of the centre line of a smooth germ is a smooth function of the parameter. -/
theorem contDiff_tang (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (tang H) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The transverse derivative of a smooth germ is a smooth function of the parameter. -/
theorem contDiff_nrm (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (nrm H) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The sheared transverse derivative of a smooth germ is a smooth function of the parameter. -/
theorem contDiff_shear (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (shear H) :=
  ((contDiff_fst.comp (contDiff_tang hH)).smul (contDiff_nrm hH)).sub
    ((contDiff_fst.comp (contDiff_nrm hH)).smul (contDiff_tang hH))

/-- The frozen parameter is a smooth function of the parameter. -/
theorem contDiff_freeze (u : ℝ) : ContDiff ℝ ∞ (freeze u) :=
  ((contDiff_const.sub (contDiff_step _ _)).mul contDiff_id).add
    ((contDiff_step _ _).mul contDiff_const)

/-- The first coordinate of the centre line of the arm of a smooth germ is smooth. -/
theorem contDiff_armFst (hH : ContDiff ℝ ∞ H) (u : ℝ) : ContDiff ℝ ∞ (armFst H u) := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => H (freeze u s, 0) :=
    hH.comp ((contDiff_freeze u).prodMk contDiff_const)
  exact (contDiff_fst.comp h1).add (contDiff_const.mul (contDiff_id.sub (contDiff_freeze u)))

/-- The centre line of the arm of a smooth germ is smooth. -/
theorem contDiff_armCore (hH : ContDiff ℝ ∞ H) (u : ℝ) : ContDiff ℝ ∞ (armCore H u) := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => H (freeze u s, 0) :=
    hH.comp ((contDiff_freeze u).prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ fun s : ℝ => 1 - step (3 * u) (4 * u) s :=
    contDiff_const.sub (contDiff_step _ _)
  exact (contDiff_armFst hH u).prodMk
    ((contDiff_const.add (h2.mul ((contDiff_fst.comp (contDiff_snd.comp h1)).sub
      contDiff_const))).prodMk
    (contDiff_const.add (h2.mul ((contDiff_snd.comp (contDiff_snd.comp h1)).sub contDiff_const))))

/-- The transverse derivative of the arm of a smooth germ is a smooth function of the parameter. -/
theorem contDiff_armNormal (hH : ContDiff ℝ ∞ H) (u : ℝ) : ContDiff ℝ ∞ (armNormal H u) :=
  ((contDiff_const.sub (contDiff_step _ _)).smul ((contDiff_shear hH).comp (contDiff_freeze u))).add
    ((contDiff_step _ _).smul contDiff_const)

/-- The arm is smooth. -/
theorem contDiff_arm (hH : ContDiff ℝ ∞ H) (u : ℝ) : ContDiff ℝ ∞ (arm H u) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => step u (2 * u) q.1 :=
    (contDiff_step _ _).comp contDiff_fst
  exact ((contDiff_const.sub h1).smul hH).add (h1.smul
    (((contDiff_armCore hH u).comp contDiff_fst).add
      (contDiff_snd.smul ((contDiff_armNormal hH u).comp contDiff_fst))))

/-- The velocity of the centre line of a smooth germ. -/
theorem hasDerivAt_core (hH : ContDiff ℝ ∞ H) (s : ℝ) :
    HasDerivAt (fun σ => H (σ, 0)) (tang H s) s :=
  (hH.differentiable (by simp) (s, 0)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))

/-- The transverse derivative of a smooth germ. -/
theorem hasDerivAt_transverse (hH : ContDiff ℝ ∞ H) (s : ℝ) :
    HasDerivAt (fun t => H (s, t)) (nrm H s) 0 :=
  (hH.differentiable (by simp) (s, 0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))

/-- Up to `3 * u` the frozen parameter is the parameter. -/
theorem freeze_of_le {u s : ℝ} (hu : 0 < u) (hs : s ≤ 3 * u) : freeze u s = s := by
  rw [freeze, step_of_le (by linarith) hs]
  ring

/-- From `4 * u` on the frozen parameter is `3 * u`. -/
theorem freeze_of_ge {u s : ℝ} (hu : 0 < u) (hs : 4 * u ≤ s) : freeze u s = 3 * u := by
  rw [freeze, step_of_ge (by linarith) hs]
  ring

/-- The frozen parameter of a nonnegative parameter lies in `[0, 4 * u]`. -/
theorem freeze_mem {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) : freeze u s ∈ Icc 0 (4 * u) := by
  rcases le_total s (3 * u) with h | h
  · rw [freeze_of_le hu h]
    exact ⟨hs, by linarith⟩
  · rcases le_total (4 * u) s with h' | h'
    · rw [freeze_of_ge hu h']
      exact ⟨by linarith, by linarith⟩
    · have h0 := step_nonneg (3 * u) (4 * u) s
      have h1 := step_le_one (3 * u) (4 * u) s
      rw [freeze]
      constructor <;> nlinarith

/-- The derivative of the frozen parameter. -/
theorem hasDerivAt_freeze (u s : ℝ) :
    HasDerivAt (freeze u) (1 - step (3 * u) (4 * u) s -
      deriv (step (3 * u) (4 * u)) s * (s - 3 * u)) s := by
  have h := hasDerivAt_step (3 * u) (4 * u) s
  exact ((((hasDerivAt_const s (1 : ℝ)).sub h).mul (hasDerivAt_id s)).add
    (h.mul_const (3 * u))).congr_deriv (by simp; ring)

/-- The derivative of the frozen parameter is at most `1`. -/
theorem deriv_freeze_le_one {u : ℝ} (hu : 0 < u) (s : ℝ) :
    1 - step (3 * u) (4 * u) s - deriv (step (3 * u) (4 * u)) s * (s - 3 * u) ≤ 1 := by
  have h0 := step_nonneg (3 * u) (4 * u) s
  have h1 := deriv_step_nonneg (a := 3 * u) (b := 4 * u) (by linarith) s
  rcases le_total s (3 * u) with h | h
  · rw [deriv_step_of_le (by linarith) h]
    linarith
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 h)]

/-- A differentiable map of the plane whose two partial derivatives at a point are linearly
independent has injective derivative at this point. -/
theorem injective_fderiv_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ × ℝ → F} {τ s : ℝ} {A B : F} (hh : DifferentiableAt ℝ h (τ, s))
    (hA : HasDerivAt (fun t => h (t, s)) A τ) (hB : HasDerivAt (fun t => h (τ, t)) B s)
    (hAB : ∀ x y : ℝ, x • A + y • B = 0 → x = 0 ∧ y = 0) :
    Injective (fderiv ℝ h (τ, s)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨α, β⟩ hv
  have e : ((α, β) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, fderiv_apply_one_zero hh hA,
    fderiv_apply_zero_one hh hB] at hv
  obtain ⟨h1, h2⟩ := hAB α β hv
  rw [h1, h2]
  rfl

/-- The velocity and the transverse derivative of a germ are linearly independent where the germ
is immersed. -/
theorem eq_zero_of_smul_tang_add_smul_nrm {s : ℝ} (h : Injective (fderiv ℝ H (s, 0))) {x y : ℝ}
    (hxy : x • tang H s + y • nrm H s = 0) : x = 0 ∧ y = 0 := by
  have e : fderiv ℝ H (s, 0) (x, y) = 0 := by
    have : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    exact hxy
  have := (injective_iff_map_eq_zero _).1 h _ e
  exact Prod.mk_eq_zero.1 this

/-- The sheared transverse derivative has no first component. -/
theorem shear_fst (H : ℝ × ℝ → ℝ × ℝ × ℝ) (s : ℝ) : (shear H s).1 = 0 := by
  simp only [shear, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
  ring

/-- Up to `u` the arm is the germ. -/
theorem arm_of_le {u s : ℝ} (hu : 0 < u) (hs : s ≤ u) (t : ℝ) : arm H u (s, t) = H (s, t) := by
  simp [arm, step_of_le (by linarith : u < 2 * u) hs]

/-- From `6 * u` on the arm is a straight flat band. -/
theorem arm_of_ge {u s : ℝ} (hu : 0 < u) (hs : 6 * u ≤ s) (t : ℝ) :
    arm H u (s, t) = ((H (3 * u, 0)).1 + 2 * (tang H 0).1 * (s - 3 * u),
      (H (0, 0)).2.1 + t * armCoef H u, (H (0, 0)).2.2) := by
  have h1 : step u (2 * u) s = 1 := step_of_ge (by linarith) (by linarith)
  have h2 : step (3 * u) (4 * u) s = 1 := step_of_ge (by linarith) (by linarith)
  have h3 : step (5 * u) (6 * u) s = 1 := step_of_ge (by linarith) hs
  have h4 : freeze u s = 3 * u := freeze_of_ge hu (by linarith)
  simp only [arm, armCore, armFst, armNormal, h1, h2, h3, h4, sub_self, zero_smul, one_smul,
    zero_add, zero_mul, add_zero, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk]

/-- Up to `3 * u` the centre line of the arm is the centre line of the germ. -/
theorem armCore_of_le {u s : ℝ} (hu : 0 < u) (hs : s ≤ 3 * u) : armCore H u s = H (s, 0) := by
  have h2 : step (3 * u) (4 * u) s = 0 := step_of_le (by linarith) hs
  simp [armCore, armFst, h2, freeze_of_le hu hs]

/-- The centre line of the arm. -/
theorem arm_zero {u : ℝ} (hu : 0 < u) (s : ℝ) : arm H u (s, 0) = armCore H u s := by
  rcases le_total s (3 * u) with h | h
  · rw [armCore_of_le hu h]
    simp only [arm, armCore_of_le hu h, zero_smul, add_zero]
    rw [← add_smul]
    simp
  · have h1 : step u (2 * u) s = 1 := step_of_ge (by linarith) (by linarith)
    simp [arm, h1]

/-- The derivative of the first coordinate of a curve of space. -/
theorem hasDerivAt_fst_comp {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun σ => (f σ).1) f'.1 s :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := f s)).comp_hasDerivAt s h

/-- The derivative of the first coordinate of the centre line of the arm. -/
theorem hasDerivAt_armFst (hH : ContDiff ℝ ∞ H) (u s : ℝ) :
    HasDerivAt (armFst H u) ((tang H (freeze u s)).1 * (1 - step (3 * u) (4 * u) s -
      deriv (step (3 * u) (4 * u)) s * (s - 3 * u)) + 2 * (tang H 0).1 *
        (1 - (1 - step (3 * u) (4 * u) s - deriv (step (3 * u) (4 * u)) s * (s - 3 * u)))) s := by
  have h1 : HasDerivAt (fun σ => (H (σ, 0)).1) (tang H (freeze u s)).1 (freeze u s) :=
    hasDerivAt_fst_comp (hasDerivAt_core hH (freeze u s))
  have h2 := hasDerivAt_freeze u s
  exact (h1.comp s h2).add (((hasDerivAt_id s).sub h2).const_mul _)

namespace IsPortZone

variable {κ u : ℝ}

/-- At a small scale the first coordinate of the centre line of the arm has positive derivative
at every nonnegative parameter. -/
theorem deriv_armFst_pos (h : IsPortZone H κ u) {s : ℝ} (hs : 0 ≤ s) :
    0 < deriv (armFst H u) s := by
  obtain ⟨hu, hH, hz⟩ := h
  obtain ⟨h1, h2, -⟩ := hz _ (freeze_mem hu hs)
  rw [(hasDerivAt_armFst hH u s).deriv]
  have h3 := deriv_freeze_le_one hu s
  nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h3)]

/-- The first coordinate of the centre line of the arm increases. -/
theorem strictMonoOn_armFst (h : IsPortZone H κ u) : StrictMonoOn (armFst H u) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_armFst h.2.1 u).continuous.continuousOn
    fun _ hx => h.deriv_armFst_pos (interior_subset hx)

/-- At a small scale the sheared transverse derivative does not vanish on `[0, 4 * u]`. -/
theorem shear_ne_zero (h : IsPortZone H κ u) {σ : ℝ} (hσ : σ ∈ Icc 0 (4 * u)) :
    shear H σ ≠ 0 := by
  obtain ⟨h1, -, h3, -⟩ := h.2.2 σ hσ
  intro h0
  have : (-(nrm H σ).1) • tang H σ + (tang H σ).1 • nrm H σ = 0 := by
    rw [← h0, shear]
    module
  exact h1.ne' (eq_zero_of_smul_tang_add_smul_nrm h3 this).2

/-- The transverse coefficient of the straight end of the arm is not zero. -/
theorem armCoef_ne_zero (H : ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) : armCoef H u ≠ 0 := by
  rw [armCoef]
  split_ifs with h
  · rw [h]
    norm_num
  · simpa using h

/-- The transverse derivative of the arm has no first component. -/
theorem armNormal_fst (H : ℝ × ℝ → ℝ × ℝ × ℝ) (u s : ℝ) : (armNormal H u s).1 = 0 := by
  simp [armNormal, shear_fst]

/-- At a small scale the transverse derivative of the arm does not vanish at a nonnegative
parameter. -/
theorem armNormal_ne_zero (h : IsPortZone H κ u) {s : ℝ} (hs : 0 ≤ s) :
    armNormal H u s ≠ 0 := by
  have hu := h.1
  rcases le_total s (5 * u) with h5 | h5
  · have h3 : step (5 * u) (6 * u) s = 0 := step_of_le (by linarith) h5
    simp only [armNormal, h3, sub_zero, one_smul, zero_smul, add_zero]
    exact h.shear_ne_zero (freeze_mem hu hs)
  · have h4 : freeze u s = 3 * u := freeze_of_ge hu (by linarith)
    have hne := h.shear_ne_zero (σ := 3 * u) ⟨by linarith, by linarith⟩
    have hf := shear_fst H (3 * u)
    intro h0
    rw [armNormal, h4] at h0
    have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h0
    have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h0
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_zero,
      add_zero, Prod.snd_zero, Prod.fst_zero] at e1 e2
    apply hne
    by_cases hb : (shear H (3 * u)).2.1 = 0
    · have ha : armCoef H u = 1 := by simp [armCoef, hb]
      rw [hb, ha] at e1
      have h3 : step (5 * u) (6 * u) s = 0 := by linarith
      rw [h3] at e2
      have hz : (shear H (3 * u)).2.2 = 0 := by linarith
      exact Prod.ext hf (Prod.ext hb hz)
    · have ha : armCoef H u = (shear H (3 * u)).2.1 := by simp [armCoef, hb]
      rw [ha] at e1
      exact absurd (by linarith) hb

/-- The arm is immersed along its centre line. -/
theorem injective_fderiv_arm (h : IsPortZone H κ u) {s : ℝ} (hs : 0 ≤ s) :
    Injective (fderiv ℝ (arm H u) (s, 0)) := by
  obtain ⟨hu, hH, hz⟩ := h
  have hd : DifferentiableAt ℝ (arm H u) (s, 0) := (contDiff_arm hH u).differentiable (by simp) _
  have hB : HasDerivAt (fun t => arm H u (s, t))
      ((1 - step u (2 * u) s) • nrm H s + step u (2 * u) s • armNormal H u s) 0 := by
    have h1 := (hasDerivAt_transverse hH s).const_smul (1 - step u (2 * u) s)
    have h2 := ((hasDerivAt_const (0 : ℝ) (armCore H u s)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (armNormal H u s))).const_smul (step u (2 * u) s)
    exact (h1.add h2).congr_deriv (by simp)
  have hA₀ : HasDerivAt (fun σ => arm H u (σ, 0)) (deriv (armCore H u) s) s := by
    have e : (fun σ => arm H u (σ, 0)) = armCore H u := funext fun σ => arm_zero hu σ
    rw [e]
    exact ((contDiff_armCore hH u).differentiable (by simp) s).hasDerivAt
  rcases lt_or_ge s (3 * u) with h3 | h3
  · -- the germ with its transverse derivative sheared
    obtain ⟨h1, -, hinj, -⟩ := hz s ⟨hs, by linarith⟩
    have hA : HasDerivAt (fun σ => arm H u (σ, 0)) (tang H s) s := by
      refine (hasDerivAt_core hH s).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h3] with σ hσ
      rw [arm_zero hu, armCore_of_le hu (le_of_lt hσ)]
    refine injective_fderiv_of_hasDerivAt hd hA hB fun x y hxy => ?_
    have hN : armNormal H u s = shear H s := by
      have h5 : step (5 * u) (6 * u) s = 0 := step_of_le (by linarith) (by linarith)
      simp [armNormal, h5, freeze_of_le hu h3.le]
    have h0 := step_nonneg u (2 * u) s
    have h1' := step_le_one u (2 * u) s
    have key : (x - y * (step u (2 * u) s * (nrm H s).1)) • tang H s +
        (y * (1 - step u (2 * u) s + step u (2 * u) s * (tang H s).1)) • nrm H s = 0 := by
      rw [← hxy, hN, shear]
      module
    obtain ⟨e1, e2⟩ := eq_zero_of_smul_tang_add_smul_nrm hinj key
    have hy : y = 0 := by
      rcases mul_eq_zero.1 e2 with hy | hy
      · exact hy
      · nlinarith [mul_nonneg h0 h1.le]
    rw [hy] at e1
    exact ⟨by linarith, hy⟩
  · -- the straightened band: the centre line moves forward, the transverse derivative has no
    -- first component
    have hχ : step u (2 * u) s = 1 := step_of_ge (by linarith) (by linarith)
    rw [hχ, sub_self, zero_smul, zero_add, one_smul] at hB
    have hpos : 0 < (deriv (armCore H u) s).1 := by
      have e : (deriv (armCore H u) s).1 = deriv (armFst H u) s :=
        (hasDerivAt_fst_comp
          ((contDiff_armCore hH u).differentiable (by simp) s).hasDerivAt).deriv.symm
      rw [e]
      exact IsPortZone.deriv_armFst_pos ⟨hu, hH, hz⟩ hs
    refine injective_fderiv_of_hasDerivAt hd hA₀ hB fun x y hxy => ?_
    have e1 := congrArg Prod.fst hxy
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, armNormal_fst, mul_zero, add_zero,
      Prod.fst_zero] at e1
    have hx : x = 0 := (mul_eq_zero.1 e1).resolve_right hpos.ne'
    rw [hx, zero_smul, zero_add] at hxy
    exact ⟨hx, (smul_eq_zero.1 hxy).resolve_right
      (IsPortZone.armNormal_ne_zero ⟨hu, hH, hz⟩ hs)⟩

/-- The centre line of the arm stays near the line through the port. -/
theorem abs_armCore_lt (h : IsPortZone H κ u) {s : ℝ} (hs : 0 ≤ s) :
    |(armCore H u s).2.1 - (H (0, 0)).2.1| < κ ∧ |(armCore H u s).2.2 - (H (0, 0)).2.2| < κ := by
  obtain ⟨hu, -, hz⟩ := h
  obtain ⟨-, -, -, h4, h5⟩ := hz _ (freeze_mem hu hs)
  have h0 := step_nonneg (3 * u) (4 * u) s
  have h1 := step_le_one (3 * u) (4 * u) s
  simp only [armCore, add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  constructor
  · nlinarith [abs_nonneg ((H (freeze u s, 0)).2.1 - (H (0, 0)).2.1)]
  · nlinarith [abs_nonneg ((H (freeze u s, 0)).2.2 - (H (0, 0)).2.2)]

end IsPortZone

/-- Every small scale satisfies the hypotheses on the arm. -/
theorem eventually_isPortZone (hH : ContDiff ℝ ∞ H) (hout : 0 < (fderiv ℝ H (0, 0) (1, 0)).1)
    (himm : Injective (fderiv ℝ H (0, 0))) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), IsPortZone H κ u := by
  have hc : Continuous fun σ : ℝ => fderiv ℝ H (σ, 0) :=
    (hH.continuous_fderiv (by simp)).comp (by fun_prop)
  have hcore : Continuous fun σ : ℝ => H (σ, 0) := hH.continuous.comp (by fun_prop)
  have ht : Continuous fun σ : ℝ => (tang H σ).1 := (contDiff_tang hH).continuous.fst
  have e1 : ∀ᶠ σ in 𝓝 (0 : ℝ), 0 < (tang H σ).1 := ht.continuousAt.eventually (lt_mem_nhds hout)
  have e2 : ∀ᶠ σ in 𝓝 (0 : ℝ), (tang H σ).1 < 2 * (tang H 0).1 := by
    have h0 : (tang H 0).1 < 2 * (tang H 0).1 := by
      have h1 : 0 < (tang H 0).1 := hout
      linarith
    exact ht.continuousAt.eventually (gt_mem_nhds h0)
  have e3 : ∀ᶠ σ in 𝓝 (0 : ℝ), Injective (fderiv ℝ H (σ, 0)) :=
    hc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds himm)
  have e4 : ∀ᶠ σ in 𝓝 (0 : ℝ), |(H (σ, 0)).2.1 - (H (0, 0)).2.1| < κ := by
    have : ContinuousAt (fun σ : ℝ => |(H (σ, 0)).2.1 - (H (0, 0)).2.1|) 0 :=
      ((hcore.snd.fst.sub continuous_const).abs).continuousAt
    exact this.eventually (gt_mem_nhds (by simpa using hκ))
  have e5 : ∀ᶠ σ in 𝓝 (0 : ℝ), |(H (σ, 0)).2.2 - (H (0, 0)).2.2| < κ := by
    have : ContinuousAt (fun σ : ℝ => |(H (σ, 0)).2.2 - (H (0, 0)).2.2|) 0 :=
      ((hcore.snd.snd.sub continuous_const).abs).continuousAt
    exact this.eventually (gt_mem_nhds (by simpa using hκ))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and (e4.and e5))))
  have hmem : Ioo (0 : ℝ) (ε / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with u hu
  refine ⟨hu.1, hH, fun σ hσ => ?_⟩
  have hσ' : dist σ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    linarith [hσ.2, hu.2]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hball hσ'
  exact ⟨h1, h2, h3, h4, h5⟩

end ClosingBand
