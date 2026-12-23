/-
The last step of the sweep onto the socket of a corner circle.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# The rise to the socket

The circle of a corner squeezes the line and the fibre coordinate into a band of width `w` and
reads the fibre in the frame turned by half a right angle.  A sweep which has come to a small
square in the plane `X = X₀` of the turned frame, about the ray, rises along the ray to the socket
at level `η`: first the level rises over every place of the square to `η / 2`, then the square is
straightened.  All of it is ahead of the plane, or below the strip of the earlier steps.

## Main definitions

* `DiscEmbedding.CapModel.circleFibre`: the turned fibre of a point of a corner circle.
* `DiscEmbedding.CapModel.socketRise`: the rise, in the coordinates of the circle.

## Main results

* `DiscEmbedding.CapModel.socketRise_zero`, `DiscEmbedding.CapModel.socketRise_one`: its ends.
* `DiscEmbedding.CapModel.socketRise_injOn`: it is injective.
* `DiscEmbedding.CapModel.socketRise_ahead`: it is apart from the earlier steps.
* `DiscEmbedding.CapModel.ray_subset_socketRise`: with them it covers the ray.
-/

open Set Metric Complex OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace CapModel

/-- The squeeze of a circle of width `w` in the offset from its line, by a formula. -/
def bandOffset (w k : ℝ) : ℝ := w * ((√(1 + k ^ 2))⁻¹ * k)

theorem univBall_eq_bandOffset {w : ℝ} (hw : 0 < w) (k : ℝ) :
    univBall (0 : ℝ) w k = bandOffset w k := by
  simp [bandOffset, univBall, hw, univUnitBall_apply, unitBallBall]

/-- The fibre of a point of a circle of width `w` in the frame turned by the corner's phase. -/
def circleFibre (w : ℝ) (ρ : ℂ) : ℂ := (starRingEnd ℂ) cornerPhase * univBall (0 : ℂ) w ρ

theorem cornerPhase_re : cornerPhase.re = √2 / 2 := by
  rw [cornerPhase, exp_ofReal_mul_I_re, Real.cos_pi_div_four]

theorem cornerPhase_im : cornerPhase.im = √2 / 2 := by
  rw [cornerPhase, exp_ofReal_mul_I_im, Real.sin_pi_div_four]

theorem circleFibre_re {w : ℝ} (hw : 0 < w) (ρ : ℂ) :
    (circleFibre w ρ).re = w * √2 / 2 * ((√(1 + ‖ρ‖ ^ 2))⁻¹ * (ρ.re + ρ.im)) := by
  simp [circleFibre, univBall, hw, univUnitBall_apply, unitBallBall, cornerPhase_re,
    cornerPhase_im]
  ring

theorem circleFibre_im {w : ℝ} (hw : 0 < w) (ρ : ℂ) :
    (circleFibre w ρ).im = w * √2 / 2 * ((√(1 + ‖ρ‖ ^ 2))⁻¹ * (ρ.im - ρ.re)) := by
  simp [circleFibre, univBall, hw, univUnitBall_apply, unitBallBall, cornerPhase_re,
    cornerPhase_im]
  ring

/-! ### The square in the coordinates of the circle -/

/-- A quotient which undoes a squeeze: `(p + y) / √(D - y ^ 2)`. -/
def unsqueezed (D p y : ℝ) : ℝ := (p + y) / √(D - y ^ 2)

theorem strictMonoOn_unsqueezed {D p r : ℝ} (hr : 0 < r) (hp : |p| ≤ r) (hD : 8 * r ^ 2 ≤ D) :
    StrictMonoOn (unsqueezed D p) (Icc (-r) r) := by
  intro y hy y' hy' hlt
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hb : ∀ z ∈ Icc (-r) r, D / 2 ≤ D - z ^ 2 := fun z hz => by
    nlinarith [sq_le_sq.2 (show |z| ≤ |r| by rw [abs_of_pos hr]; exact abs_le.2 hz), sq_nonneg r]
  have hd := hb y hy
  have hd' := hb y' hy'
  have hpos : 0 < D := by nlinarith [sq_pos_of_pos hr]
  set s := √(D - y ^ 2)
  set s' := √(D - y' ^ 2)
  have hs : s * s = D - y ^ 2 := Real.mul_self_sqrt (by linarith)
  have hs' : s' * s' = D - y' ^ 2 := Real.mul_self_sqrt (by linarith)
  have h0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have h0' : 0 < s' := Real.sqrt_pos.2 (by linarith)
  have hprod : -((p + y) * (y + y')) ≤ 4 * r ^ 2 := by
    have h1 : |p + y| ≤ 2 * r := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : |y + y'| ≤ 2 * r := abs_le.2 ⟨by linarith [hy.1, hy'.1], by linarith [hy.2, hy'.2]⟩
    have := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    rw [← abs_mul] at this
    linarith [neg_abs_le ((p + y) * (y + y'))]
  have key : (s + s') * ((p + y') * s - (p + y) * s') =
      (y' - y) * (s * (s + s') + (p + y) * (y + y')) := by
    linear_combination (p + y) * hs - (p + y) * hs'
  have hbr : 0 < s * (s + s') + (p + y) * (y + y') := by
    nlinarith [mul_pos h0 h0']
  have h : 0 < (p + y') * s - (p + y) * s' :=
    pos_of_mul_pos_right (key.symm ▸ mul_pos (by linarith) hbr) (by linarith)
  simp only [unsqueezed]
  rw [div_lt_div_iff₀ h0 h0']
  linarith

theorem continuousOn_unsqueezed {D p r : ℝ} (hr : 0 < r) (hD : 8 * r ^ 2 ≤ D) :
    ContinuousOn (unsqueezed D p) (Icc (-r) r) := by
  refine (continuousOn_const.add continuousOn_id).div
    (Continuous.continuousOn (by fun_prop)) fun y hy => (Real.sqrt_pos.2 ?_).ne'
  nlinarith [sq_le_sq.2 (show |y| ≤ |r| by rw [abs_of_pos hr]; exact abs_le.2 hy), sq_pos_of_pos hr]

/-- The level, along the positive ray, of the place `(X₀, y)` of the square. -/
def squareLevel (w X₀ y : ℝ) : ℝ := √2 / 2 * ((X₀ - y) / √(w ^ 2 - X₀ ^ 2 - y ^ 2))

/-- The place across the positive ray of the place `(X₀, y)` of the square. -/
def squareCross (w X₀ y : ℝ) : ℝ := √2 / 2 * unsqueezed (w ^ 2 - X₀ ^ 2) X₀ y

/-- The rise over the place `u` of the square of half width `k` about the ray: up to the time
`1 / 2` straight to the level `η / 2`, then convexly onto the socket at level `η`. -/
def socketRise (w η X₀ k l : ℝ) (u : ℝ × ℝ) : ℝ × ℂ :=
  ((1 - max 0 (2 * l - 1)) * unsqueezed (w ^ 2) 0 (k * u.1) + max 0 (2 * l - 1) * (η * u.1),
    (((1 - min 1 (2 * l)) * squareLevel w X₀ (k * u.2 - X₀) + min 1 (2 * l) * (η / 2) +
      max 0 (2 * l - 1) * (η / 2) : ℝ) : ℂ) +
    (((1 - max 0 (2 * l - 1)) * squareCross w X₀ (k * u.2 - X₀) +
      max 0 (2 * l - 1) * (η * u.2) : ℝ) : ℂ) * I)

/-- The sizes for which the rise works: the square is in the strip `|Y| ≤ m` of the earlier steps,
which is narrow against `η * w`. -/
structure RiseSizes (w η X₀ k m : ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < w
  /-- The level is small. -/
  level_le : η ≤ 1 / 4
  /-- The plane is on the positive side. -/
  plane_pos : 0 < X₀
  /-- The square is not a point. -/
  side_pos : 0 < k
  /-- The square is within the strip of the earlier steps. -/
  side_le : k + X₀ ≤ m
  /-- The strip is narrow against the level. -/
  narrow : 4 * m ≤ η * w

variable {w η X₀ k m : ℝ}

namespace RiseSizes

variable (h : RiseSizes w η X₀ k m)
include h

theorem plane_lt : X₀ < m := by linarith [h.side_pos, h.side_le]

theorem strip_pos : 0 < m := h.plane_pos.trans h.plane_lt

theorem level_pos : 0 < η := by
  nlinarith [h.narrow, h.width_pos, h.strip_pos]

theorem eight_sq_le : 8 * m ^ 2 ≤ w ^ 2 - X₀ ^ 2 := by
  have h1 : m ≤ w / 16 := by nlinarith [h.narrow, h.level_le, h.width_pos]
  nlinarith [h.plane_pos, h.plane_lt, h.width_pos]

theorem eight_sq_le' : 8 * m ^ 2 ≤ w ^ 2 := by nlinarith [h.eight_sq_le, sq_nonneg X₀]

theorem mul_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : k * x ∈ Icc (-m) m := by
  constructor <;> nlinarith [hx.1, hx.2, h.side_pos, h.side_le, h.plane_pos]

theorem sub_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : k * x - X₀ ∈ Icc (-m) m := by
  constructor <;> nlinarith [hx.1, hx.2, h.side_pos, h.side_le, h.plane_pos]

/-- The root in the square is comparable to the width. -/
theorem sqrt_ge {y : ℝ} (hy : y ∈ Icc (-m) m) : √2 / 2 * w ≤ √(w ^ 2 - X₀ ^ 2 - y ^ 2) := by
  rw [Real.le_sqrt (by positivity [h.width_pos]) (by
    nlinarith [h.eight_sq_le, sq_le_sq.2 (show |y| ≤ |m| by
      rw [abs_of_pos h.strip_pos]; exact abs_le.2 hy), h.strip_pos]), mul_pow, div_pow,
    Real.sq_sqrt zero_le_two]
  nlinarith [h.eight_sq_le, sq_le_sq.2 (show |y| ≤ |m| by
    rw [abs_of_pos h.strip_pos]; exact abs_le.2 hy), h.plane_lt, h.plane_pos]

/-- Level and place across of the square are below half the level of the socket. -/
theorem square_bound {y : ℝ} (hy : y ∈ Icc (-m) m) :
    |squareLevel w X₀ y| < η / 2 ∧ |squareCross w X₀ y| < η / 2 := by
  have hs := h.sqrt_ge hy
  have hw := h.width_pos
  have h2 : 0 < √2 / 2 := by positivity
  have hs0 : 0 < √(w ^ 2 - X₀ ^ 2 - y ^ 2) := lt_of_lt_of_le (by positivity) hs
  have key : ∀ q : ℝ, |q| ≤ X₀ + m → |√2 / 2 * (q / √(w ^ 2 - X₀ ^ 2 - y ^ 2))| < η / 2 := by
    intro q hq
    rw [abs_mul, abs_of_pos h2, abs_div, abs_of_pos hs0, mul_div_assoc', div_lt_iff₀ hs0]
    calc √2 / 2 * |q| ≤ √2 / 2 * (X₀ + m) := by gcongr
      _ < √2 / 2 * (η / 2 * w) := by
        gcongr
        nlinarith [h.narrow, h.plane_lt]
      _ = η / 2 * (√2 / 2 * w) := by ring
      _ ≤ η / 2 * √(w ^ 2 - X₀ ^ 2 - y ^ 2) := by
        gcongr
        linarith [h.level_pos]
  obtain ⟨y1, y2⟩ := hy
  exact ⟨key _ (abs_le.2 ⟨by linarith [h.plane_pos], by linarith⟩),
    key _ (abs_le.2 ⟨by linarith [h.plane_pos], by linarith⟩)⟩

theorem offset_bound {y : ℝ} (hy : y ∈ Icc (-m) m) : |unsqueezed (w ^ 2) 0 y| ≤ η := by
  have hs : √2 / 2 * w ≤ √(w ^ 2 - y ^ 2) :=
    (h.sqrt_ge hy).trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg X₀]))
  have h2 : 1 / 2 ≤ √2 / 2 := by
    linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 2 by norm_num)]
  have hs0 : 0 < √(w ^ 2 - y ^ 2) := lt_of_lt_of_le (by positivity [h.width_pos]) hs
  rw [unsqueezed, zero_add, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  nlinarith [abs_le.2 hy, h.narrow, h.strip_pos, h.level_pos, h.width_pos,
    mul_le_mul_of_nonneg_left hs h.level_pos.le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h.level_pos.le h.width_pos.le)]

/-- The place of the square in the circle. -/
theorem circleFibre_square {y : ℝ} (hy : y ∈ Icc (-m) m) :
    circleFibre w ⟨squareLevel w X₀ y, squareCross w X₀ y⟩ = ⟨X₀, y⟩ := by
  have hw := h.width_pos
  set s := √(w ^ 2 - X₀ ^ 2 - y ^ 2) with hs_def
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) (h.sqrt_ge hy)
  have hs : s ^ 2 = w ^ 2 - X₀ ^ 2 - y ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 hs0).le
  have hc : squareCross w X₀ y = √2 / 2 * ((X₀ + y) / s) := rfl
  have hroot : √(1 + ‖(⟨squareLevel w X₀ y, squareCross w X₀ y⟩ : ℂ)‖ ^ 2) = w / s := by
    have e : ∀ x : ℝ, √2 / 2 * x * (√2 / 2 * x) = x ^ 2 / 2 := fun x => by
      linear_combination x ^ 2 / 4 * Real.sq_sqrt (zero_le_two (α := ℝ))
    rw [Complex.sq_norm, normSq_mk, hc, squareLevel, ← hs_def, e, e,
      show 1 + (((X₀ - y) / s) ^ 2 / 2 + ((X₀ + y) / s) ^ 2 / 2) = (w / s) ^ 2 by
        field_simp
        linear_combination 2 * hs]
    exact Real.sqrt_sq (by positivity)
  apply Complex.ext
  · rw [circleFibre_re hw, hroot, hc, squareLevel, ← hs_def]
    field_simp
    linear_combination 2 * X₀ * Real.sq_sqrt (zero_le_two (α := ℝ))
  · rw [circleFibre_im hw, hroot, hc, squareLevel, ← hs_def]
    field_simp
    linear_combination 2 * y * Real.sq_sqrt (zero_le_two (α := ℝ))

/-- Along the positive ray the first coordinate of the fibre rises, ahead of the plane. -/
theorem re_lt_re {a b c : ℝ} (hab : a < b) (ha : |a| ≤ η) (hc : |c| ≤ η) (hac : 0 ≤ a + c) :
    (circleFibre w ⟨a, c⟩).re < (circleFibre w ⟨b, c⟩).re := by
  have hw := h.width_pos
  have hη := h.level_le
  rw [circleFibre_re hw, circleFibre_re hw]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [Complex.sq_norm, normSq_mk, Complex.sq_norm, normSq_mk]
  set A := 1 + (a * a + c * c) with hA
  set B := 1 + (b * b + c * c) with hB
  have hA0 : 0 < A := by nlinarith [mul_self_nonneg a, mul_self_nonneg c]
  have hB0 : 0 < B := by nlinarith [mul_self_nonneg b, mul_self_nonneg c]
  have hcc : c * c ≤ η * η := by nlinarith [sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2]
  have hac2 : |c * a| ≤ η * η := by
    rw [abs_mul]
    exact mul_le_mul hc ha (abs_nonneg _) h.level_pos.le
  have hη2 : η * η ≤ 1 / 16 := by nlinarith [h.level_pos]
  have key : (b + c) ^ 2 * A - (a + c) ^ 2 * B =
      (b - a) * ((a + c) * (2 + 2 * (c * c) - 2 * (c * a)) + (b - a) * (1 - 2 * (c * a))) := by
    rw [hA, hB]; ring
  obtain ⟨q1, q2⟩ := abs_le.1 hac2
  have h1 : 0 < (b + c) ^ 2 * A - (a + c) ^ 2 * B := by
    rw [key]
    refine mul_pos (by linarith) (add_pos_of_nonneg_of_pos
      (mul_nonneg hac (by nlinarith [mul_self_nonneg c])) (mul_pos (by linarith) (by linarith)))
  have h2 : 0 < (b + c) := by linarith
  rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ (Real.sqrt_pos.2 hA0)
    (Real.sqrt_pos.2 hB0)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hA0.le, Real.sq_sqrt hB0.le]
  linarith

end RiseSizes

theorem continuousOn_socketRise (h : RiseSizes w η X₀ k m) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => socketRise w η X₀ k q.1 q.2)
      (univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hr := h.strip_pos
  have hx : MapsTo (fun q : ℝ × ℝ × ℝ => k * q.2.1)
      (univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (-m) m) := fun q hq => h.mul_mem hq.2.1
  have hy : MapsTo (fun q : ℝ × ℝ × ℝ => k * q.2.2 - X₀)
      (univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (-m) m) := fun q hq => h.sub_mem hq.2.2
  have hl : ContinuousOn (squareLevel w X₀) (Icc (-m) m) := by
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (Continuous.continuousOn (by fun_prop)) fun y hy => ?_)
    exact (lt_of_lt_of_le (by positivity [h.width_pos]) (h.sqrt_ge hy)).ne'
  have hc : ContinuousOn (squareCross w X₀) (Icc (-m) m) :=
    continuousOn_const.mul (continuousOn_unsqueezed hr h.eight_sq_le)
  have e1 := (continuousOn_unsqueezed (p := (0 : ℝ)) hr h.eight_sq_le').comp
    (Continuous.continuousOn (by fun_prop)) hx
  have e2 := hl.comp (Continuous.continuousOn (by fun_prop)) hy
  have e3 := hc.comp (Continuous.continuousOn (by fun_prop)) hy
  simp only [Function.comp_def] at e1 e2 e3
  unfold socketRise
  refine ContinuousOn.prodMk (.add (.mul (Continuous.continuousOn (by fun_prop)) e1)
    (Continuous.continuousOn (by fun_prop))) (.add (continuous_ofReal.comp_continuousOn
      (.add (.add (.mul (Continuous.continuousOn (by fun_prop)) e2)
        (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn (by fun_prop))))
      (.mul (continuous_ofReal.comp_continuousOn (.add
        (.mul (Continuous.continuousOn (by fun_prop)) e3)
        (Continuous.continuousOn (by fun_prop)))) continuousOn_const))

theorem socketRise_snd (l : ℝ) (u : ℝ × ℝ) :
    (socketRise w η X₀ k l u).2.re = (1 - min 1 (2 * l)) * squareLevel w X₀ (k * u.2 - X₀) +
        min 1 (2 * l) * (η / 2) + max 0 (2 * l - 1) * (η / 2) ∧
      (socketRise w η X₀ k l u).2.im = (1 - max 0 (2 * l - 1)) * squareCross w X₀ (k * u.2 - X₀) +
        max 0 (2 * l - 1) * (η * u.2) := by
  simp [socketRise]

/-- The rise stays below the level of the socket, in the thin tube of twice that. -/
theorem socketRise_bound (h : RiseSizes w η X₀ k m) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    {u : ℝ × ℝ} (hu : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    |(socketRise w η X₀ k l u).1| ≤ η ∧ (socketRise w η X₀ k l u).2.re ≤ η ∧
      |(socketRise w η X₀ k l u).2.re| ≤ η ∧ |(socketRise w η X₀ k l u).2.im| ≤ η := by
  obtain ⟨hb, hb'⟩ := h.square_bound (h.sub_mem hu.2)
  have hη := h.level_pos
  set m := min 1 (2 * l)
  set q := max 0 (2 * l - 1)
  have hm : m ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [hl.1]), min_le_left _ _⟩
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hl.2])⟩
  have hmix : ∀ {A B : ℝ}, |A| ≤ η → |B| ≤ η → |(1 - q) * A + q * B| ≤ η := fun {A B} hA hB => by
    obtain ⟨a1, a2⟩ := abs_le.1 hA
    obtain ⟨b1, b2⟩ := abs_le.1 hB
    rw [abs_le]
    constructor <;> nlinarith [hq.1, hq.2]
  have hsc : ∀ x ∈ Icc (-1 : ℝ) 1, |η * x| ≤ η := fun x hx => by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (abs_le.2 hx)
  obtain ⟨l1, l2⟩ := abs_lt.1 hb
  have hre : |(socketRise w η X₀ k l u).2.re| ≤ η := by
    rw [(socketRise_snd l u).1, abs_le]
    constructor <;> nlinarith [hm.1, hm.2, hq.1, hq.2]
  refine ⟨hmix (h.offset_bound (h.mul_mem hu.1)) (hsc _ hu.1), (abs_le.1 hre).2, hre, ?_⟩
  rw [(socketRise_snd l u).2]
  exact hmix (by linarith) (hsc _ hu.2)

/-- **The start**: the place `u` of the square. -/
theorem socketRise_zero (h : RiseSizes w η X₀ k m) {u : ℝ × ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    bandOffset w (socketRise w η X₀ k 0 u).1 = k * u.1 ∧
      circleFibre w (socketRise w η X₀ k 0 u).2 = ⟨X₀, k * u.2 - X₀⟩ := by
  have hq : max (0 : ℝ) (2 * 0 - 1) = 0 := by norm_num
  have hm : min (1 : ℝ) (2 * 0) = 0 := by norm_num
  constructor
  · simp only [socketRise, hq, sub_zero, one_mul, zero_mul, add_zero, bandOffset, unsqueezed,
      zero_add]
    set y := k * u.1 with hy
    have hD : 0 < w ^ 2 - y ^ 2 := by
      have := h.mul_mem hu.1
      nlinarith [h.eight_sq_le', h.strip_pos, sq_le_sq.2 (show |y| ≤ |m| by
        rw [abs_of_pos h.strip_pos]; exact abs_le.2 this)]
    have hs := Real.sq_sqrt hD.le
    have hs0 := Real.sqrt_pos.2 hD
    rw [show 1 + (y / √(w ^ 2 - y ^ 2)) ^ 2 = (w / √(w ^ 2 - y ^ 2)) ^ 2 by
      field_simp; linarith, Real.sqrt_sq (by positivity [h.width_pos])]
    field_simp [h.width_pos.ne']
  · rw [← h.circleFibre_square (h.sub_mem hu.2)]
    congr 1
    apply Complex.ext <;> simp [socketRise]

/-- **The end**: the socket at level `η`. -/
theorem socketRise_one (u : ℝ × ℝ) :
    socketRise w η X₀ k 1 u = (η * u.1, (η : ℂ) + ((η * u.2 : ℝ) : ℂ) * I) := by
  norm_num [socketRise]

/-- The straightening is strictly increasing across. -/
theorem strictMonoOn_mix (h : RiseSizes w η X₀ k m) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Icc (-1 : ℝ) 1)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun x => (1 - q) * g x + q * (η * x)) (Icc (-1) 1) := by
  intro x hx y hy hxy
  have h1 := hg hx hy hxy
  show _ < (1 - q) * g y + q * (η * y)
  rcases hq.1.eq_or_lt with e | e
  · subst e; simpa using h1
  · nlinarith [mul_lt_mul_of_pos_left hxy (mul_pos e h.level_pos), hq.2]

/-- **The rise is injective.** -/
theorem socketRise_injOn (h : RiseSizes w η X₀ k m) :
    InjOn (fun q : ℝ × ℝ × ℝ => socketRise w η X₀ k q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨l, u, v⟩ ⟨hl, hu, hv⟩ ⟨l', u', v'⟩ ⟨hl', hu', hv'⟩ he
  have hr := h.strip_pos
  have hη := h.level_pos
  have h2 : 0 < √2 / 2 := by positivity
  have hcross : StrictMonoOn (fun x => squareCross w X₀ (k * x - X₀)) (Icc (-1 : ℝ) 1) :=
    fun a ha b hb hab => mul_lt_mul_of_pos_left (strictMonoOn_unsqueezed hr
      (by rw [abs_of_pos h.plane_pos]; exact h.plane_lt.le) h.eight_sq_le (h.sub_mem ha)
      (h.sub_mem hb) (by nlinarith [h.side_pos])) h2
  have hoff : StrictMonoOn (fun x => unsqueezed (w ^ 2) 0 (k * x)) (Icc (-1 : ℝ) 1) :=
    fun a ha b hb hab => strictMonoOn_unsqueezed hr (by simp [hr.le]) h.eight_sq_le'
      (h.mul_mem ha) (h.mul_mem hb) (mul_lt_mul_of_pos_left hab h.side_pos)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
  have er := congrArg Complex.re e2
  have ei := congrArg Complex.im e2
  simp only [(socketRise_snd _ _).1] at er
  simp only [(socketRise_snd _ _).2] at ei
  simp only [socketRise] at e1
  have hq : max 0 (2 * l - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hl.2])⟩
  obtain ⟨b, -⟩ := h.square_bound (h.sub_mem hv)
  obtain ⟨b', -⟩ := h.square_bound (h.sub_mem hv')
  have hb := (abs_lt.1 b).2
  have hb' := (abs_lt.1 b').2
  suffices key : l = l' by
    subst key
    obtain rfl := (strictMonoOn_mix h hoff hq).injOn hu hu' e1
    obtain rfl := (strictMonoOn_mix h hcross hq).injOn hv hv' ei
    rfl
  rcases le_or_gt (2 * l) 1 with hL | hL <;> rcases le_or_gt (2 * l') 1 with hL' | hL'
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at ei er
    rw [min_eq_right hL, min_eq_right hL'] at er
    obtain rfl : v = v' := (strictMonoOn_mix h hcross ⟨le_rfl, zero_le_one⟩).injOn hv hv'
      (by simpa using ei)
    have h0 : (2 * l - 2 * l') * (η / 2 - squareLevel w X₀ (k * v - X₀)) = 0 := by linarith
    have := (mul_eq_zero.1 h0).resolve_right (by linarith)
    linarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right hL,
      min_eq_left hL'.le] at er
    nlinarith [hl.1]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left hL.le,
      min_eq_right hL'] at er
    nlinarith [hl'.1]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left hL.le,
      min_eq_left hL'.le] at er
    have h0 : (2 * l - 2 * l') * (η / 2) = 0 := by linarith
    have := (mul_eq_zero.1 h0).resolve_right (by linarith)
    linarith

/-- **Apart from the earlier steps**: after the start the rise is ahead of the plane or below
their strip. -/
theorem socketRise_ahead (h : RiseSizes w η X₀ k m) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1)
    {u : ℝ × ℝ} (hu : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    X₀ < (circleFibre w (socketRise w η X₀ k l u).2).re ∨
      (circleFibre w (socketRise w η X₀ k l u).2).im < -m := by
  have hw := h.width_pos
  have hη := h.level_pos
  obtain ⟨hre, him⟩ := socketRise_snd (w := w) (η := η) (X₀ := X₀) (k := k) l u
  obtain ⟨hk, -, ha, hc⟩ := socketRise_bound h ⟨hl.1.le, hl.2⟩ hu
  obtain ⟨hb, hb'⟩ := h.square_bound (h.sub_mem hu.2)
  rcases le_or_gt (2 * l) 1 with hL | hL
  · left
    rw [max_eq_left (by linarith), min_eq_right hL] at hre
    rw [max_eq_left (by linarith)] at him
    simp only [sub_zero, one_mul, zero_mul, add_zero] at him hre
    have hX := congrArg Complex.re (h.circleFibre_square (h.sub_mem hu.2))
    rw [show (⟨X₀, k * u.2 - X₀⟩ : ℂ).re = X₀ from rfl] at hX
    refine hX.symm.trans_lt ?_
    rw [← Complex.eta (socketRise w η X₀ k l u).2, him]
    refine h.re_lt_re ?_ (by linarith) (by linarith) ?_
    · rw [hre]
      nlinarith [hl.1, (abs_lt.1 hb).2]
    · rw [squareLevel, squareCross, unsqueezed, ← mul_add, ← add_div]
      have := Real.sqrt_nonneg (w ^ 2 - X₀ ^ 2 - (k * u.2 - X₀) ^ 2)
      have := h.plane_pos
      rw [show X₀ - (k * u.2 - X₀) + (X₀ + (k * u.2 - X₀)) = 2 * X₀ by ring]
      positivity
  · by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    obtain ⟨c1, c2⟩ := hcon
    rw [circleFibre_re hw] at c1
    rw [circleFibre_im hw] at c2
    rw [min_eq_left hL.le, max_eq_right (by linarith)] at hre
    set ρ := (socketRise w η X₀ k l u).2
    have hlev : η / 2 ≤ ρ.re := by rw [hre]; nlinarith
    have hn : 1 + ‖ρ‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      nlinarith [abs_le.1 ha, abs_le.1 hc, h.level_le]
    have hroot : (√2)⁻¹ ≤ (√(1 + ‖ρ‖ ^ 2))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hn)
    have h22 : w * √2 * ((√2)⁻¹ * (η / 2)) = w * η / 2 := by
      field_simp [(Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)).ne']
    have := mul_le_mul_of_nonneg_left (mul_le_mul hroot hlev (by positivity) (by positivity))
      (show 0 ≤ w * √2 by positivity)
    nlinarith [h.narrow, h.plane_lt]

/-- **The ray is covered**: up to the level of the socket a point of the positive ray is behind
the plane or on the middle line of the rise. -/
theorem ray_subset_socketRise (h : RiseSizes w η X₀ k m) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) η) :
    (circleFibre w (a : ℂ)).re ≤ X₀ ∨
      ∃ l ∈ Icc (0 : ℝ) 1, socketRise w η X₀ k l (0, 0) = (0, (a : ℂ)) := by
  have hη := h.level_pos
  have hmem : -X₀ ∈ Icc (-m) m := ⟨by linarith [h.plane_lt], by linarith [h.plane_pos, h.strip_pos]⟩
  have hc0 : squareCross w X₀ (-X₀) = 0 := by simp [squareCross, unsqueezed]
  obtain ⟨hb, -⟩ := h.square_bound hmem
  set a₀ := squareLevel w X₀ (-X₀) with ha₀
  have hd : 0 < η / 2 - a₀ := by linarith [(abs_lt.1 hb).2]
  have key : ∀ l : ℝ, (1 - min 1 (2 * l)) * a₀ + min 1 (2 * l) * (η / 2) +
      max 0 (2 * l - 1) * (η / 2) = a → socketRise w η X₀ k l (0, 0) = (0, (a : ℂ)) := by
    intro l hl
    simp [socketRise, unsqueezed, hc0, ← ha₀, ← hl]
  rcases le_or_gt (η / 2) a with hhi | hhi
  · right
    have e : a / η * η = a := div_mul_cancel₀ _ hη.ne'
    have h1 : 1 / 2 ≤ a / η := by rw [le_div_iff₀ hη]; linarith
    refine ⟨a / η, ⟨by linarith, by rw [div_le_one hη]; exact ha.2⟩, key _ ?_⟩
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  · rcases le_or_gt a₀ a with hlo | hlo
    · right
      set q := (a - a₀) / (η / 2 - a₀) with hq
      have e : q * (η / 2 - a₀) = a - a₀ := div_mul_cancel₀ _ hd.ne'
      have hq01 : q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hd.le, by rw [hq, div_le_one hd]; linarith⟩
      refine ⟨q / 2, ⟨by linarith [hq01.1], by linarith [hq01.2]⟩, key _ ?_⟩
      rw [show 2 * (q / 2) = q by ring, min_eq_right hq01.2, max_eq_left (by linarith [hq01.2])]
      linarith
    · left
      have hX := congrArg Complex.re (h.circleFibre_square hmem)
      rw [hc0, show (⟨X₀, -X₀⟩ : ℂ).re = X₀ from rfl] at hX
      rw [← hX, show (a : ℂ) = ⟨a, 0⟩ from rfl]
      exact (h.re_lt_re hlo (abs_le.2 ⟨by linarith [ha.1], ha.2⟩) (by simpa using hη.le)
        (by linarith [ha.1])).le

theorem abs_bandOffset_le (hw : 0 < w) (x : ℝ) : |bandOffset w x| ≤ w * |x| := by
  rw [bandOffset, abs_mul, abs_of_pos hw, abs_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ?_) hw.le
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))

theorem norm_univBall_le (hw : 0 < w) (ρ : ℂ) : ‖univBall (0 : ℂ) w ρ‖ ≤ w * ‖ρ‖ := by
  simp only [univBall, dif_pos hw]
  simp [univUnitBall_apply, unitBallBall, abs_of_pos hw]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) hw.le
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))

end CapModel

namespace PlumbedDiscs.CornerPlan

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- A point of the circle of a corner, on the loop. -/
theorem circle_eq_loop {w : ℝ} (hw : 0 < w) (s k : ℝ) (ρ : ℂ) :
    P.circle w pq (⟨s, k⟩, ρ) =
      P.loop pq ((s : ℂ) + (bandOffset w k : ℂ) * I, cornerPhase * circleFibre w ρ) := by
  simp only [circle, PairTube.bandCircle, univBall_eq_bandOffset hw, circleFibre]
  rw [← mul_assoc, mul_comm cornerPhase, conj_cornerPhase_mul, one_mul]

end PlumbedDiscs.CornerPlan

end DiscEmbedding
