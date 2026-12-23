/-
The closed 3-ball folded onto its upper half.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The ball and the half-ball

A point `y` of the closed unit ball of `ℝ³` lies on the upper half of the unit sphere of `ℝ⁴` at
`(2 y, 1 - |y|²) / (1 + |y|²)`; the inversion in the unit sphere of `ℝ³` changes the sign of the
last coordinate.  Writing the last two coordinates in polar coordinates `(ρ, ψ)` and replacing
them by the height `ρ (1 - ψ / π)` gives a bijection of the ball onto the half-ball `0 ≤ z` which
is the identity on the upper hemisphere and the vertical projection of the lower hemisphere onto
the equatorial disc, and which turns the inversion near the lower hemisphere into the reflection
`z ↦ -z`.  This file gives both maps by formulas.

## Main definitions

* `BordismB.HalfBall.unfold`: the half-ball mapped onto the ball, defined everywhere.
* `BordismB.HalfBall.fold`: its inverse off the lower hemisphere.
* `BordismB.HalfBall.seam`: the two-sided radial collar `(τ, s) ↦ fold (exp τ • s)` of the lower
  hemisphere, continued by reflection, as one formula.
-/

open Real Set

open scoped ContDiff

noncomputable section

namespace BordismB.HalfBall

/-- The square of the radius of a point of `ℝ³`. -/
def normSq (y : ℝ × ℝ × ℝ) : ℝ := y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2

/-- The closed unit ball. -/
def ball : Set (ℝ × ℝ × ℝ) := {y | normSq y ≤ 1}

/-- The closed upper half of the unit ball. -/
def half : Set (ℝ × ℝ × ℝ) := {q | normSq q ≤ 1 ∧ 0 ≤ q.2.2}

/-- The radius `√(1 - x²)` of the half-circle over a point of the equatorial plane. -/
def rad (q : ℝ × ℝ × ℝ) : ℝ := √(1 - q.1 ^ 2 - q.2.1 ^ 2)

/-- The angle of a point of the half-ball on the half-circle over its projection. -/
def angle (q : ℝ × ℝ × ℝ) : ℝ := π * (1 - q.2.2 / rad q)

/-- The half-ball onto the ball. -/
def unfold (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 / (1 + rad q * sin (angle q)), q.2.1 / (1 + rad q * sin (angle q)),
    rad q * cos (angle q) / (1 + rad q * sin (angle q)))

/-- The projection `2 y / (1 + |y|²)` to the equatorial ball. -/
def proj (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * y.1 / (1 + normSq y), 2 * y.2.1 / (1 + normSq y), 2 * y.2.2 / (1 + normSq y))

/-- The last coordinate `(1 - |y|²) / (1 + |y|²)`, which the inversion negates. -/
def height (y : ℝ × ℝ × ℝ) : ℝ := (1 - normSq y) / (1 + normSq y)

/-- The radius of the half-circle through the image of a point of the ball. -/
def polarRad (y : ℝ × ℝ × ℝ) : ℝ := √((proj y).2.2 ^ 2 + height y ^ 2)

/-- The half-ball coordinates of a point of the ball off the lower hemisphere. -/
def fold (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((proj y).1, (proj y).2.1,
    polarRad y * (1 - 2 * arctan (height y / (polarRad y + (proj y).2.2)) / π))

/-- The two-sided collar of the lower hemisphere, folded: one formula for both halves. -/
def seam (τ : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 / cosh τ, s.2.1 / cosh τ,
    √((s.2.2 / cosh τ) ^ 2 + (sinh τ / cosh τ) ^ 2) / π * arctan (sinh τ / s.2.2))

/-- The inverse of `seam` near the equatorial disc. -/
def seamInv (q : ℝ × ℝ × ℝ) : ℝ × (ℝ × ℝ × ℝ) :=
  (log √((1 - rad q * sin (angle q)) / (1 + rad q * sin (angle q))),
    (q.1 / √(1 - (rad q * sin (angle q)) ^ 2), q.2.1 / √(1 - (rad q * sin (angle q)) ^ 2),
      rad q * cos (angle q) / √(1 - (rad q * sin (angle q)) ^ 2)))

theorem normSq_nonneg (y : ℝ × ℝ × ℝ) : 0 ≤ normSq y := by unfold normSq; positivity

theorem one_add_normSq_pos (y : ℝ × ℝ × ℝ) : 0 < 1 + normSq y := by
  have := normSq_nonneg y
  linarith

theorem proj_sq_add_height_sq (y : ℝ × ℝ × ℝ) :
    normSq (proj y) + height y ^ 2 = 1 := by
  have h := (one_add_normSq_pos y).ne'
  simp only [normSq, proj, height] at h ⊢
  field_simp
  ring

theorem cos_two_arctan_half {c s r : ℝ} (hr : r ^ 2 = c ^ 2 + s ^ 2) (h : 0 < r + c) :
    cos (2 * arctan (s / (r + c))) = c / r := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg c, sq_nonneg s]
  rw [cos_two_mul, cos_sq_arctan]
  field_simp
  linear_combination (c + r) * hr

theorem sin_two_arctan_half {c s r : ℝ} (hr : r ^ 2 = c ^ 2 + s ^ 2) (h : 0 < r + c) :
    sin (2 * arctan (s / (r + c))) = s / r := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg c, sq_nonneg s]
  have h1 := (cos_sq_arctan (s / (r + c)))
  have h2 : sin (arctan (s / (r + c))) = s / (r + c) * cos (arctan (s / (r + c))) := by
    rw [sin_arctan, cos_arctan]; ring
  rw [sin_two_mul, h2, mul_comm 2, mul_assoc, mul_assoc, mul_comm (2 : ℝ),
    ← mul_assoc (cos _), ← sq, h1]
  field_simp
  linear_combination s * hr

theorem polarRad_sq (y : ℝ × ℝ × ℝ) : polarRad y ^ 2 = (proj y).2.2 ^ 2 + height y ^ 2 :=
  sq_sqrt (by positivity)

/-- Where the fold is defined: off the closed lower hemisphere and its continuation. -/
def foldDomain : Set (ℝ × ℝ × ℝ) := {y | 0 < polarRad y + (proj y).2.2}

theorem rad_fold (y : ℝ × ℝ × ℝ) : rad (fold y) = polarRad y := by
  have h := proj_sq_add_height_sq y
  simp only [rad, fold, polarRad, normSq] at h ⊢
  congr 1
  linarith

theorem polarRad_pos {y : ℝ × ℝ × ℝ} (hy : y ∈ foldDomain) : 0 < polarRad y := by
  rcases (sqrt_nonneg ((proj y).2.2 ^ 2 + height y ^ 2)).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 : polarRad y = 0 := h.symm
    have h2 := polarRad_sq y
    have h1 : 0 < polarRad y + (proj y).2.2 := hy
    nlinarith [sq_nonneg (height y)]

theorem angle_fold {y : ℝ × ℝ × ℝ} (hy : y ∈ foldDomain) :
    angle (fold y) = 2 * arctan (height y / (polarRad y + (proj y).2.2)) := by
  have := (polarRad_pos hy).ne'
  rw [angle, rad_fold]
  simp only [fold]
  field_simp
  ring

theorem unfold_fold {y : ℝ × ℝ × ℝ} (hy : y ∈ foldDomain) : unfold (fold y) = y := by
  have hr := (polarRad_pos hy).ne'
  simp only [unfold, rad_fold, angle_fold hy, cos_two_arctan_half (polarRad_sq y) hy,
    sin_two_arctan_half (polarRad_sq y) hy]
  have h := (one_add_normSq_pos y).ne'
  have h2 : 1 + height y = 2 / (1 + normSq y) := by
    rw [height]; field_simp; ring
  simp only [mul_div_cancel₀ _ hr, h2]
  simp only [fold, proj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp

/-! ### The unfolding of the half-ball -/

theorem sq_le_of_mem_half {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : q.2.2 ≤ rad q := by
  refine le_sqrt_of_sq_le ?_
  have := hq.1
  simp only [normSq] at this
  linarith

theorem one_sub_nonneg {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : 0 ≤ 1 - q.1 ^ 2 - q.2.1 ^ 2 := by
  have := hq.1
  simp only [normSq] at this
  nlinarith [sq_nonneg q.2.2]

theorem rad_sq {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : rad q ^ 2 = 1 - q.1 ^ 2 - q.2.1 ^ 2 :=
  sq_sqrt (one_sub_nonneg hq)

theorem angle_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : angle q ∈ Icc 0 π := by
  have h1 : 0 ≤ q.2.2 / rad q := div_nonneg hq.2 (sqrt_nonneg _)
  have h2 : q.2.2 / rad q ≤ 1 := div_le_one_of_le₀ (sq_le_of_mem_half hq) (sqrt_nonneg _)
  constructor <;> · simp only [angle]; nlinarith [pi_pos]

theorem rad_mul_sin_nonneg {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : 0 ≤ rad q * sin (angle q) :=
  mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_mem_Icc (angle_mem hq))

theorem one_add_pos {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : 0 < 1 + rad q * sin (angle q) := by
  linarith [rad_mul_sin_nonneg hq]

theorem normSq_unfold {q : ℝ × ℝ × ℝ} (hq : q ∈ half) :
    normSq (unfold q) = (1 - rad q * sin (angle q)) / (1 + rad q * sin (angle q)) := by
  have h := (one_add_pos hq).ne'
  have h2 := rad_sq hq
  simp only [normSq, unfold]
  field_simp
  linear_combination rad q ^ 2 * sin_sq_add_cos_sq (angle q) + h2

theorem unfold_mem_ball {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : unfold q ∈ ball := by
  show normSq (unfold q) ≤ 1
  rw [normSq_unfold hq, div_le_one (one_add_pos hq)]
  linarith [rad_mul_sin_nonneg hq]

theorem proj_unfold {q : ℝ × ℝ × ℝ} (hq : q ∈ half) :
    proj (unfold q) = (q.1, q.2.1, rad q * cos (angle q)) ∧
      height (unfold q) = rad q * sin (angle q) := by
  have h := (one_add_pos hq).ne'
  simp only [proj, height, normSq_unfold hq]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), ?_⟩ <;> (try simp only [unfold]) <;> field_simp <;> ring

theorem injOn_unfold : InjOn unfold half := by
  intro q hq q' hq' h
  obtain ⟨h1, h2⟩ := proj_unfold hq
  obtain ⟨h1', h2'⟩ := proj_unfold hq'
  rw [h, h1'] at h1
  rw [h, h2'] at h2
  obtain ⟨e1, e2, e3⟩ : q'.1 = q.1 ∧ q'.2.1 = q.2.1 ∧
      rad q' * cos (angle q') = rad q * cos (angle q) :=
    by simpa only [Prod.ext_iff] using h1
  have hr : rad q' = rad q := by simp only [rad, e1, e2]
  refine Prod.ext e1.symm (Prod.ext e2.symm ?_)
  rcases eq_or_ne (rad q) 0 with h0 | h0
  · linarith [sq_le_of_mem_half hq, sq_le_of_mem_half hq', hq.2, hq'.2]
  · rw [hr] at e3
    have h3 := injOn_cos (angle_mem hq') (angle_mem hq) (mul_left_cancel₀ h0 e3)
    simp only [angle, hr] at h3
    have h4 := mul_left_cancel₀ pi_ne_zero h3
    field_simp at h4
    linarith

theorem abs_proj_le (y : ℝ × ℝ × ℝ) : |(proj y).2.2| ≤ polarRad y :=
  abs_le_sqrt (by nlinarith [sq_nonneg (height y)])

theorem foldDomain_or (y : ℝ × ℝ × ℝ) :
    y ∈ foldDomain ∨ height y = 0 ∧ (proj y).2.2 ≤ 0 ∧ polarRad y = -(proj y).2.2 := by
  by_cases hy : y ∈ foldDomain
  · exact Or.inl hy
  · have h1 : polarRad y = -(proj y).2.2 :=
      le_antisymm (by simpa [foldDomain, not_lt, ← sub_nonpos, add_comm] using hy)
        (neg_le.1 ((abs_le.1 (abs_proj_le y)).1))
    have h2 := polarRad_sq y
    rw [h1] at h2
    exact Or.inr ⟨by nlinarith, by
      linarith [sqrt_nonneg ((proj y).2.2 ^ 2 + height y ^ 2), h1,
        show polarRad y = √((proj y).2.2 ^ 2 + height y ^ 2) from rfl], h1⟩

theorem height_nonneg {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) : 0 ≤ height y :=
  div_nonneg (sub_nonneg.2 hy) (one_add_normSq_pos y).le

theorem fold_mem_half {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) (hd : y ∈ foldDomain) :
    fold y ∈ half := by
  have hr := polarRad_pos hd
  have h1 : 0 ≤ height y / (polarRad y + (proj y).2.2) := div_nonneg (height_nonneg hy) hd.le
  have ha : 0 ≤ 2 * arctan (height y / (polarRad y + (proj y).2.2)) / π := by
    have := arctan_strictMono.monotone h1
    rw [arctan_zero] at this
    positivity
  have hb : 2 * arctan (height y / (polarRad y + (proj y).2.2)) / π ≤ 1 := by
    rw [div_le_one pi_pos]
    linarith [arctan_lt_pi_div_two (height y / (polarRad y + (proj y).2.2))]
  refine ⟨?_, mul_nonneg hr.le (by linarith)⟩
  have h := proj_sq_add_height_sq y
  have hp := polarRad_sq y
  simp only [normSq, fold] at h ⊢
  have : (1 - 2 * arctan (height y / (polarRad y + (proj y).2.2)) / π) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (polarRad y)]

/-- Off the fold domain a point of the ball is on the lower hemisphere, over its projection. -/
theorem unfold_equator {y : ℝ × ℝ × ℝ} (hd : y ∉ foldDomain) :
    (y.1, y.2.1, (0 : ℝ)) ∈ half ∧ unfold (y.1, y.2.1, 0) = y ∧ normSq y = 1 ∧ y.2.2 ≤ 0 := by
  obtain ⟨h0, hz, -⟩ := (foldDomain_or y).resolve_left hd
  have hn : normSq y = 1 := by
    rw [height, div_eq_zero_iff] at h0
    linarith [h0.resolve_right (one_add_normSq_pos y).ne']
  have hz' : y.2.2 ≤ 0 := by
    simp only [proj, hn] at hz
    norm_num at hz
    linarith
  simp only [normSq] at hn
  have hmem : (y.1, y.2.1, (0 : ℝ)) ∈ half := ⟨by simp only [normSq]; nlinarith, le_rfl⟩
  have hr : rad (y.1, y.2.1, (0 : ℝ)) = -y.2.2 := by
    rw [rad]
    simp only
    rw [show 1 - y.1 ^ 2 - y.2.1 ^ 2 = (-y.2.2) ^ 2 by linarith, sqrt_sq (by linarith)]
  refine ⟨hmem, ?_, hn, hz'⟩
  simp [unfold, angle, hr]

theorem image_unfold : unfold '' half = ball := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => unfold_mem_ball hq) fun y hy => ?_
  by_cases hd : y ∈ foldDomain
  · exact ⟨_, fold_mem_half hy hd, unfold_fold hd⟩
  · exact ⟨_, (unfold_equator hd).1, (unfold_equator hd).2.1⟩

theorem continuousOn_rad_mul {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, |f t| ≤ 1) :
    ContinuousOn (fun q => rad q * f (angle q)) half := by
  have hrad : Continuous rad := by unfold rad; fun_prop
  intro q _
  rcases eq_or_ne (rad q) 0 with h0 | h0
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, h0, zero_mul]
    refine squeeze_zero_norm (fun x => ?_) (h0 ▸ hrad.tendsto q)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, show |rad x| = rad x from abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (hb _)
  · refine ContinuousAt.continuousWithinAt (hrad.continuousAt.mul (hf.continuousAt.comp ?_))
    exact continuousAt_const.mul (continuousAt_const.sub
      ((continuous_snd.snd).continuousAt.div hrad.continuousAt h0))

theorem continuousOn_unfold : ContinuousOn unfold half := by
  have hs := continuousOn_rad_mul continuous_sin abs_sin_le_one
  have hc := continuousOn_rad_mul continuous_cos abs_cos_le_one
  have hd : ContinuousOn (fun q => 1 + rad q * sin (angle q)) half := continuousOn_const.add hs
  exact (continuous_fst.continuousOn.div hd fun q hq => (one_add_pos hq).ne').prodMk
    ((continuous_snd.fst.continuousOn.div hd fun q hq => (one_add_pos hq).ne').prodMk
      (hc.div hd fun q hq => (one_add_pos hq).ne'))

/-- Where the unfolding is smooth. -/
def unfoldDomain : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2 ∧ 0 < 1 + rad q * sin (angle q)}

theorem contDiffAt_rad {q : ℝ × ℝ × ℝ} (h : 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2) :
    ContDiffAt ℝ ∞ rad q :=
  (by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => 1 - q.1 ^ 2 - q.2.1 ^ 2) q).sqrt h.ne'

theorem rad_pos {q : ℝ × ℝ × ℝ} (h : 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2) : 0 < rad q := sqrt_pos.2 h

theorem contDiffAt_angle {q : ℝ × ℝ × ℝ} (h : 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2) :
    ContDiffAt ℝ ∞ angle q :=
  contDiffAt_const.mul (contDiffAt_const.sub
    (contDiff_snd.snd.contDiffAt.div (contDiffAt_rad h) (rad_pos h).ne'))

theorem contDiffAt_unfold {q : ℝ × ℝ × ℝ} (hq : q ∈ unfoldDomain) :
    ContDiffAt ℝ ∞ unfold q := by
  have hs := (contDiffAt_rad hq.1).mul (contDiffAt_angle hq.1).sin
  have hc := (contDiffAt_rad hq.1).mul (contDiffAt_angle hq.1).cos
  have hd := (contDiffAt_const (c := (1 : ℝ))).add hs
  exact (contDiff_fst.contDiffAt.div hd hq.2.ne').prodMk
    ((contDiff_snd.fst.contDiffAt.div hd hq.2.ne').prodMk (hc.div hd hq.2.ne'))

theorem contDiff_proj : ContDiff ℝ ∞ proj := by
  have h : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => 1 + normSq y := by unfold normSq; fun_prop
  exact ((contDiff_const.mul contDiff_fst).div h fun y => (one_add_normSq_pos y).ne').prodMk
    (((contDiff_const.mul contDiff_snd.fst).div h fun y => (one_add_normSq_pos y).ne').prodMk
      ((contDiff_const.mul contDiff_snd.snd).div h fun y => (one_add_normSq_pos y).ne'))

theorem contDiff_height : ContDiff ℝ ∞ height := by
  have h : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => normSq y := by unfold normSq; fun_prop
  exact (contDiff_const.sub h).div (contDiff_const.add h) fun y => (one_add_normSq_pos y).ne'

theorem contDiffAt_fold {y : ℝ × ℝ × ℝ} (hy : y ∈ foldDomain) : ContDiffAt ℝ ∞ fold y := by
  have hp := polarRad_pos hy
  have hR : ContDiffAt ℝ ∞ polarRad y :=
    (((contDiff_snd.snd.comp contDiff_proj).pow 2).add (contDiff_height.pow 2)).contDiffAt.sqrt
      (sqrt_pos.1 hp).ne'
  exact (contDiff_fst.comp contDiff_proj).contDiffAt.prodMk
    ((contDiff_snd.fst.comp contDiff_proj).contDiffAt.prodMk
    (hR.mul (contDiffAt_const.sub ((contDiffAt_const.mul
      ((contDiff_height.contDiffAt.div (hR.add (contDiff_snd.snd.comp contDiff_proj).contDiffAt)
        (show (0 : ℝ) < polarRad y + (proj y).2.2 from hy).ne').arctan)).div_const π))))

/-- On the upper hemisphere the fold is the identity. -/
theorem fold_upper {y : ℝ × ℝ × ℝ} (hn : normSq y = 1) (hz : 0 < y.2.2) :
    y ∈ foldDomain ∧ fold y = y := by
  have hh : height y = 0 := by simp [height, hn]
  have hp : proj y = y := by
    simp only [proj, hn]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  have hr : polarRad y = y.2.2 := by
    rw [polarRad, hp, hh]; simp [sqrt_sq hz.le]
  refine ⟨?_, ?_⟩
  · show 0 < polarRad y + (proj y).2.2
    rw [hr, hp]; linarith
  · rw [fold, hh, hp, hr]
    simp

/-! ### The seam -/

/-- The reflection in the equatorial plane. -/
def mirror (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, q.2.1, -q.2.2)

theorem seam_neg (τ : ℝ) (s : ℝ × ℝ × ℝ) : seam (-τ) s = mirror (seam τ s) := by
  simp [seam, mirror, neg_div, arctan_neg]

variable {s : ℝ × ℝ × ℝ}

theorem sqrt_seam_arg (τ : ℝ) (hz : s.2.2 < 0) :
    √((s.2.2 / cosh τ) ^ 2 + (sinh τ / cosh τ) ^ 2) =
      -s.2.2 / cosh τ * √(1 + (sinh τ / s.2.2) ^ 2) := by
  rw [show (s.2.2 / cosh τ) ^ 2 + (sinh τ / cosh τ) ^ 2 =
    (-s.2.2 / cosh τ) ^ 2 * (1 + (sinh τ / s.2.2) ^ 2) by field_simp [hz.ne],
    sqrt_mul (sq_nonneg _), sqrt_sq (div_nonneg (by linarith) (cosh_pos τ).le)]

theorem rad_seam (τ : ℝ) (hn : normSq s = 1) :
    rad (seam τ s) = √((s.2.2 / cosh τ) ^ 2 + (sinh τ / cosh τ) ^ 2) := by
  simp only [normSq] at hn
  have hc := (cosh_pos τ).ne'
  simp only [rad, seam]
  congr 1
  field_simp
  linear_combination cosh_sq_sub_sinh_sq τ - hn

theorem angle_seam (τ : ℝ) (hn : normSq s = 1) (hz : s.2.2 < 0) :
    angle (seam τ s) = π - arctan (sinh τ / s.2.2) := by
  have h0 : 0 < √((s.2.2 / cosh τ) ^ 2 + (sinh τ / cosh τ) ^ 2) := by
    refine sqrt_pos.2 (add_pos_of_pos_of_nonneg ?_ (sq_nonneg _))
    exact pow_two_pos_of_ne_zero (div_ne_zero hz.ne (cosh_pos τ).ne')
  rw [angle, rad_seam τ hn]
  simp only [seam]
  generalize √((s.2.2 / cosh τ) ^ 2 + (sinh τ / cosh τ) ^ 2) = r at h0 ⊢
  field_simp

theorem rad_mul_seam (τ : ℝ) (hn : normSq s = 1) (hz : s.2.2 < 0) :
    rad (seam τ s) * sin (angle (seam τ s)) = -(sinh τ / cosh τ) ∧
      rad (seam τ s) * cos (angle (seam τ s)) = s.2.2 / cosh τ := by
  have h1 : √(1 + (sinh τ / s.2.2) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hc := (cosh_pos τ).ne'
  rw [angle_seam τ hn hz, rad_seam τ hn, sqrt_seam_arg τ hz, sin_pi_sub, cos_pi_sub, sin_arctan,
    cos_arctan]
  generalize √(1 + (sinh τ / s.2.2) ^ 2) = r at h1 ⊢
  constructor <;> field_simp [hz.ne]

/-- The seam collar unfolds to the radial collar of the sphere. -/
theorem unfold_seam (τ : ℝ) (hn : normSq s = 1) (hz : s.2.2 < 0) :
    unfold (seam τ s) = exp τ • s := by
  obtain ⟨hs, hc⟩ := rad_mul_seam τ hn hz
  have h : 1 + -(sinh τ / cosh τ) = exp (-τ) / cosh τ := by
    rw [← cosh_sub_sinh τ]
    field_simp [(cosh_pos τ).ne']
    ring
  simp only [unfold, hs, hc, h]
  simp only [seam]
  rw [exp_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [(cosh_pos τ).ne', (exp_pos τ).ne']

theorem seam_mem_half {τ : ℝ} (hτ : τ ≤ 0) (hn : normSq s = 1) (hz : s.2.2 < 0) :
    seam τ s ∈ half := by
  have h1 : 0 ≤ sinh τ / s.2.2 := div_nonneg_of_nonpos (sinh_nonpos_iff.2 hτ) hz.le
  have ha : 0 ≤ arctan (sinh τ / s.2.2) := by
    simpa using arctan_strictMono.monotone h1
  have hb : arctan (sinh τ / s.2.2) / π ≤ 1 := by
    rw [div_le_one pi_pos]
    linarith [arctan_lt_pi_div_two (sinh τ / s.2.2), pi_pos]
  refine ⟨?_, mul_nonneg (div_nonneg (sqrt_nonneg _) pi_pos.le) ha⟩
  have hr := rad_seam τ hn
  have hsq : rad (seam τ s) ^ 2 = 1 - (seam τ s).1 ^ 2 - (seam τ s).2.1 ^ 2 := by
    refine sq_sqrt ?_
    by_contra h
    have h0 : rad (seam τ s) = 0 := sqrt_eq_zero_of_nonpos (le_of_not_ge h)
    rw [hr] at h0
    have := (sqrt_eq_zero (by positivity)).1 h0
    nlinarith [pow_two_pos_of_ne_zero (div_ne_zero hz.ne (cosh_pos τ).ne'),
      sq_nonneg (sinh τ / cosh τ)]
  have hz' : (seam τ s).2.2 = rad (seam τ s) * (arctan (sinh τ / s.2.2) / π) := by
    rw [hr]; simp only [seam]; ring
  have h2 : (arctan (sinh τ / s.2.2) / π) ^ 2 ≤ 1 := by
    have : 0 ≤ arctan (sinh τ / s.2.2) / π := div_nonneg ha pi_pos.le
    nlinarith
  show (seam τ s).1 ^ 2 + (seam τ s).2.1 ^ 2 + (seam τ s).2.2 ^ 2 ≤ 1
  rw [hz']
  nlinarith [sq_nonneg (rad (seam τ s))]

theorem seamInv_seam (τ : ℝ) (hn : normSq s = 1) (hz : s.2.2 < 0) :
    seamInv (seam τ s) = (τ, s) := by
  obtain ⟨hs, hc⟩ := rad_mul_seam τ hn hz
  have hc0 := cosh_pos τ
  have h1 : √(1 - (-(sinh τ / cosh τ)) ^ 2) = 1 / cosh τ := by
    rw [show 1 - (-(sinh τ / cosh τ)) ^ 2 = (1 / cosh τ) ^ 2 by
      field_simp; linear_combination cosh_sq_sub_sinh_sq τ,
      sqrt_sq (by positivity)]
  have h2 : (1 - -(sinh τ / cosh τ)) / (1 + -(sinh τ / cosh τ)) = exp τ ^ 2 := by
    rw [← cosh_add_sinh τ]
    have : cosh τ - sinh τ ≠ 0 := by rw [cosh_sub_sinh]; exact (exp_pos _).ne'
    have e : 1 + -(sinh τ / cosh τ) = (cosh τ - sinh τ) / cosh τ := by field_simp; ring
    rw [e]
    field_simp
    linear_combination -(cosh τ + sinh τ) * cosh_sq_sub_sinh_sq τ
  simp only [seamInv, hs, hc, h1, h2, sqrt_sq (exp_pos τ).le, log_exp]
  simp only [seam]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> field_simp

/-- The neighbourhood of the open equatorial disc covered by the seam collar. -/
def seamTarget : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < 1 - q.1 ^ 2 - q.2.1 ^ 2 ∧ -(rad q / 2) < q.2.2 ∧ q.2.2 < rad q / 2}

theorem isOpen_seamTarget : IsOpen seamTarget := by
  have hr : Continuous rad := by unfold rad; fun_prop
  have hc : Continuous fun q : ℝ × ℝ × ℝ => 1 - q.1 ^ 2 - q.2.1 ^ 2 := by fun_prop
  exact (isOpen_lt continuous_const hc).inter
    ((isOpen_lt (hr.div_const 2).neg continuous_snd.snd).inter
      (isOpen_lt continuous_snd.snd (hr.div_const 2)))

theorem seam_aux {q : ℝ × ℝ × ℝ} (hq : q ∈ seamTarget) :
    |π * (q.2.2 / rad q)| < π / 2 ∧ rad q * sin (angle q) = rad q * sin (π * (q.2.2 / rad q)) ∧
      rad q * cos (angle q) = -(rad q * cos (π * (q.2.2 / rad q))) ∧
      (rad q * sin (angle q)) ^ 2 < 1 := by
  obtain ⟨h0, h1, h2⟩ := hq
  have hr := rad_pos h0
  have ha : |π * (q.2.2 / rad q)| < π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos, abs_div, abs_of_pos hr]
    have : |q.2.2| / rad q < 1 / 2 := by
      rw [div_lt_iff₀ hr]; exact abs_lt.2 ⟨by linarith, by linarith⟩
    nlinarith [pi_pos]
  have he : angle q = π - π * (q.2.2 / rad q) := by rw [angle]; ring
  refine ⟨ha, by rw [he, sin_pi_sub], by rw [he, cos_pi_sub]; ring, ?_⟩
  rw [mul_pow]
  have hc : 0 < cos (π * (q.2.2 / rad q)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 ha).1], (abs_lt.1 ha).2⟩
  have hs : sin (angle q) ^ 2 < 1 := by
    rw [he, sin_pi_sub]
    nlinarith [sin_sq_add_cos_sq (π * (q.2.2 / rad q))]
  have hr2 : rad q ^ 2 ≤ 1 := by
    rw [show rad q ^ 2 = _ from sq_sqrt h0.le]; nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
  nlinarith [sq_nonneg (sin (angle q)), sq_nonneg (rad q)]

theorem seam_seamInv {q : ℝ × ℝ × ℝ} (hq : q ∈ seamTarget) :
    normSq (seamInv q).2 = 1 ∧ (seamInv q).2.2.2 < 0 ∧
      seam (seamInv q).1 (seamInv q).2 = q := by
  obtain ⟨ha, hsin, hcos, hL⟩ := seam_aux hq
  have hr := rad_pos hq.1
  have hc : 0 < cos (π * (q.2.2 / rad q)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 ha).1], (abs_lt.1 ha).2⟩
  set L := rad q * sin (angle q) with hLdef
  have hw : 0 < √(1 - L ^ 2) := sqrt_pos.2 (by linarith)
  have hw2 : √(1 - L ^ 2) ^ 2 = 1 - L ^ 2 := sq_sqrt (by linarith)
  have hn : normSq (seamInv q).2 = 1 := by
    simp only [normSq, seamInv, ← hLdef]
    field_simp
    have hr2 : rad q ^ 2 = 1 - q.1 ^ 2 - q.2.1 ^ 2 := sq_sqrt hq.1.le
    linear_combination rad q ^ 2 * sin_sq_add_cos_sq (angle q) + hr2 - hw2 +
      (L + rad q * sin (angle q)) * hLdef
  have hz : (seamInv q).2.2.2 < 0 := by
    simp only [seamInv, ← hLdef]
    rw [hcos]
    exact div_neg_of_neg_of_pos (by nlinarith) hw
  refine ⟨hn, hz, ?_⟩
  have hL' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one L).1 hL)
  have hsq : √((1 - L) / (1 + L)) = (1 - L) / √(1 - L ^ 2) := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (div_pos (by linarith) hw)]
    have : 1 + L ≠ 0 := by linarith
    field_simp
    rw [hw2]
    field_simp
    ring
  have hexp : exp (log √((1 - L) / (1 + L))) = (1 - L) / √(1 - L ^ 2) := by
    rw [exp_log (sqrt_pos.2 (div_pos (by linarith) (by linarith))), hsq]
  have hne : (1 - L) ≠ 0 := by linarith
  have hch : cosh (seamInv q).1 = 1 / √(1 - L ^ 2) := by
    simp only [seamInv, ← hLdef]
    rw [cosh_eq, exp_neg, hexp]
    field_simp
    rw [hw2]; ring
  have hsh : sinh (seamInv q).1 = -L / √(1 - L ^ 2) := by
    simp only [seamInv, ← hLdef]
    rw [sinh_eq, exp_neg, hexp]
    field_simp
    rw [hw2]; ring
  simp only [seam, hch, hsh]
  simp only [seamInv, ← hLdef]
  refine Prod.ext (by field_simp) (Prod.ext (by field_simp) ?_)
  simp only
  have e1 : (rad q * cos (angle q) / √(1 - L ^ 2) / (1 / √(1 - L ^ 2))) ^ 2 +
      (-L / √(1 - L ^ 2) / (1 / √(1 - L ^ 2))) ^ 2 = rad q ^ 2 := by
    field_simp
    rw [hLdef]
    linear_combination rad q ^ 2 * sin_sq_add_cos_sq (angle q)
  have e2 : -L / √(1 - L ^ 2) / (rad q * cos (angle q) / √(1 - L ^ 2)) =
      tan (π * (q.2.2 / rad q)) := by
    rw [hcos, tan_eq_sin_div_cos, div_div_div_cancel_right₀ hw.ne', hsin]
    field_simp
  rw [e1, sqrt_sq hr.le, e2, arctan_tan (abs_lt.1 ha).1 (abs_lt.1 ha).2]
  field_simp

theorem contDiffAt_seam {p : ℝ × (ℝ × ℝ × ℝ)} (hz : p.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => seam p.1 p.2) p := by
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => cosh p.1) p :=
    (Real.contDiff_cosh.comp contDiff_fst).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => sinh p.1) p :=
    (Real.contDiff_sinh.comp contDiff_fst).contDiffAt
  have h0 := (cosh_pos p.1).ne'
  refine (contDiff_snd.fst.contDiffAt.div hc h0).prodMk
    ((contDiff_snd.snd.fst.contDiffAt.div hc h0).prodMk ?_)
  refine ((ContDiffAt.sqrt ?_ ?_).div_const π).mul
    (hs.div contDiff_snd.snd.snd.contDiffAt hz).arctan
  · exact ((contDiff_snd.snd.snd.contDiffAt.div hc h0).pow 2).add ((hs.div hc h0).pow 2)
  · exact (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero (div_ne_zero hz h0))
      (sq_nonneg _)).ne'

theorem contDiffAt_seamInv {q : ℝ × ℝ × ℝ} (hq : q ∈ seamTarget) :
    ContDiffAt ℝ ∞ seamInv q := by
  obtain ⟨-, -, -, hL⟩ := seam_aux hq
  have hs := (contDiffAt_rad hq.1).mul (contDiffAt_angle hq.1).sin
  have hc := (contDiffAt_rad hq.1).mul (contDiffAt_angle hq.1).cos
  have hL' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hL)
  have hw := ((contDiffAt_const (c := (1 : ℝ))).sub (hs.pow 2)).sqrt
    (show 1 - (rad q * sin (angle q)) ^ 2 ≠ 0 by linarith)
  have hw0 : √(1 - (rad q * sin (angle q)) ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have hq0 : 0 < (1 - rad q * sin (angle q)) / (1 + rad q * sin (angle q)) :=
    div_pos (by linarith [hL'.2]) (by linarith [hL'.1])
  exact (((contDiffAt_const.sub hs).div (contDiffAt_const.add hs)
      (show 1 + rad q * sin (angle q) ≠ 0 by linarith [hL'.1])).sqrt hq0.ne').log
      (sqrt_pos.2 hq0).ne' |>.prodMk
    ((contDiff_fst.contDiffAt.div hw hw0).prodMk
      ((contDiff_snd.fst.contDiffAt.div hw hw0).prodMk (hc.div hw hw0)))

end BordismB.HalfBall
