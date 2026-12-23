/-
Motions of a solid torus that exchange two parallels and keep the double covers between them.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.SolidFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sliding along a closed braid

Let `exp (ℓ t)` change its sign along the circle.  Then `z = m ± exp (ℓ t)` is a closed curve that
runs twice along the solid torus.  Sliding the points near it once around the circle, with the
coordinate `z - m` growing like `exp (ℓ t)`, keeps the curve at all times, and ends with the half
turn of the discs about `m`, which keeps every double cover `(z - m)² = G t`.

## Main definitions and results

* `Knot.slide m B ℓ u`: the sliding motion at the time `u`, supported in a bounded part of the
  solid torus.
* `Knot.slide_sub_sq`: it keeps the closed braid.
* `Knot.slide_one`: it ends with the half turn.
* `Knot.spin p u`: the motion that turns a small disc about `p` by a half turn.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A smooth function of the squared distance, `1` up to `B` and `0` from `B + 1` on. -/
def nearAxis (B v : ℝ) : ℝ := 1 - Real.smoothTransition (v - B)

/-- It is smooth. -/
theorem contDiff_nearAxis (B : ℝ) : ContDiff ℝ ∞ (nearAxis B) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_id.sub contDiff_const))

/-- It is `1` near the axis. -/
theorem nearAxis_of_le {B v : ℝ} (h : v ≤ B) : nearAxis B v = 1 := by
  rw [nearAxis, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- It is `0` far from the axis. -/
theorem nearAxis_of_ge {B v : ℝ} (h : B + 1 ≤ v) : nearAxis B v = 0 := by
  rw [nearAxis, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Smooth functions of a point of the solid torus and its squared distance from an axis. -/
private theorem contDiff_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => Complex.normSq (f x) := by
  simp only [Complex.normSq_eq_norm_sq]
  exact hf.norm_sq ℝ

variable {m : ℂ} {B : ℝ} {ℓ : ℝ → ℂ}

/-- The squared distance from the axis in the scale of the closed braid. -/
def braidDist (m : ℂ) (ℓ : ℝ → ℂ) (x : ℝ × ℂ) : ℝ :=
  Complex.normSq (Complex.exp (-ℓ x.1) * (x.2 - m))

/-- The sliding motion: the points near the axis move around the circle, and their distance vectors
from the axis grow like `exp ℓ`. -/
def slide (m : ℂ) (B : ℝ) (ℓ : ℝ → ℂ) (u : ℝ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1 + u * nearAxis B (braidDist m ℓ x) * (2 * Real.pi),
    m + Complex.exp (ℓ (x.1 + u * nearAxis B (braidDist m ℓ x) * (2 * Real.pi)) - ℓ x.1) *
      (x.2 - m))

/-- Sliding keeps the distance in the scale of the braid. -/
theorem braidDist_slide (u : ℝ) (x : ℝ × ℂ) :
    braidDist m ℓ (slide m B ℓ u x) = braidDist m ℓ x := by
  rw [braidDist, slide, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add, braidDist]
  congr 3
  ring

/-- **The inverse of sliding** is to slide back. -/
theorem slide_neg_slide (u : ℝ) (x : ℝ × ℂ) : slide m B ℓ (-u) (slide m B ℓ u x) = x := by
  have h := braidDist_slide (m := m) (B := B) (ℓ := ℓ) u x
  rw [slide, h]
  simp only [slide, neg_mul, add_neg_cancel_right, add_sub_cancel_left, ← mul_assoc,
    ← Complex.exp_add]
  simp

/-- The inverse from the other side. -/
theorem slide_slide_neg (u : ℝ) (x : ℝ × ℂ) : slide m B ℓ u (slide m B ℓ (-u) x) = x := by
  simpa only [neg_neg] using slide_neg_slide (m := m) (B := B) (ℓ := ℓ) (-u) x

/-- The motion begins at the identity. -/
theorem slide_zero (x : ℝ × ℂ) : slide m B ℓ 0 x = x := by
  simp [slide]

/-- **Sliding keeps the closed braid.** -/
theorem slide_sub_sq (u : ℝ) (x : ℝ × ℂ) : ((slide m B ℓ u x).2 - m) ^ 2 =
      Complex.exp (ℓ (slide m B ℓ u x).1) ^ 2 ↔ (x.2 - m) ^ 2 = Complex.exp (ℓ x.1) ^ 2 := by
  rw [slide, add_sub_cancel_left, mul_pow, Complex.exp_sub, div_pow, div_mul_eq_mul_div,
    mul_div_assoc, mul_eq_left₀ (pow_ne_zero 2 (Complex.exp_ne_zero _)),
    div_eq_one_iff_eq (pow_ne_zero 2 (Complex.exp_ne_zero _))]

section Odd

variable {w : ℤ} (hper : ∀ t, ℓ (t + 2 * Real.pi) = ℓ t + w * Real.pi * Complex.I)

include hper in
/-- The exponent after several turns. -/
theorem exponent_add_int_mul (t : ℝ) (k : ℤ) :
    ℓ (t + k * (2 * Real.pi)) = ℓ t + k * (w * Real.pi * Complex.I) := by
  have h : Function.Periodic (fun t : ℝ => ℓ t - t * (w / 2 * Complex.I)) (2 * Real.pi) :=
    fun t => by
      simp only [hper]
      push_cast
      ring
  have h' : ℓ (t + k * (2 * Real.pi)) - (t + k * (2 * Real.pi) : ℝ) * (w / 2 * Complex.I) =
      ℓ t - t * (w / 2 * Complex.I) := h.int_mul k t
  rw [sub_eq_iff_eq_add] at h'
  rw [h']
  push_cast
  ring

include hper in
/-- **The end of the sliding motion** is the half turn about the axis. -/
theorem slide_one (hw : Odd w) {x : ℝ × ℂ} (hx : braidDist m ℓ x ≤ B) :
    slide m B ℓ 1 x = (x.1 + 2 * Real.pi, 2 * m - x.2) := by
  obtain ⟨k, rfl⟩ := hw
  have e : ((2 * k + 1 : ℤ) : ℂ) * Real.pi * Complex.I =
      Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  simp only [slide, nearAxis_of_le hx, one_mul, hper, add_sub_cancel_left]
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  exact Prod.ext rfl (by ring)

end Odd

/-- **Sliding gives families of maps of the solid torus**, also along braids that change with the
time. -/
theorem isSolidFamily_slide {w : ℤ} {ℓ : ℝ → ℝ → ℂ} (hℓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ℓ p.1 p.2)
    (hper : ∀ s t, ℓ s (t + 2 * Real.pi) = ℓ s t + w * Real.pi * Complex.I) {M : ℝ}
    (hM : ∀ s t, (ℓ s t).re ≤ M) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (m : ℂ) (B : ℝ) :
    IsSolidFamily (‖m‖ + Real.exp M * Real.sqrt (B + 1)) fun s => slide m B (ℓ s) (u s) where
  contDiff := by
    have hk := contDiff_nearAxis B
    have hl : ∀ {f : ℝ × ℝ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => ℓ p.1 (f p) :=
      fun hf => hℓ.comp (contDiff_fst.prodMk hf)
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.2 - m := contDiff_snd.snd.sub contDiff_const
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ =>
        p.2.1 + u p.1 * nearAxis B (braidDist m (ℓ p.1) p.2) * (2 * Real.pi) :=
      contDiff_snd.fst.add (((hu.comp contDiff_fst).mul (hk.comp (contDiff_normSq
        ((hl contDiff_snd.fst).neg.cexp.mul hz)))).mul contDiff_const)
    exact ha.prodMk (contDiff_const.add (((hl ha).sub (hl contDiff_snd.fst)).cexp.mul hz))
  add_period s t z k := by
    have hd : braidDist m (ℓ s) (t + k * (2 * Real.pi), z) = braidDist m (ℓ s) (t, z) := by
      simp only [braidDist, exponent_add_int_mul (hper s), neg_add, Complex.exp_add,
        Complex.normSq_mul]
      rw [Complex.normSq_eq_norm_sq (Complex.exp (-(k * (w * Real.pi * Complex.I)))),
        show -(k * (w * Real.pi * Complex.I)) = ((-(k * (w * Real.pi)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
    simp only [slide, hd]
    rw [add_right_comm, exponent_add_int_mul (hper s), exponent_add_int_mul (hper s),
      add_sub_add_right_eq_sub]
  of_lt s t z hz := by
    have h : B + 1 ≤ braidDist m (ℓ s) (t, z) := by
      have h1 : Real.exp M * Real.sqrt (B + 1) ≤ ‖z - m‖ := by linarith [norm_sub_norm_le z m]
      have h2 : Real.sqrt (B + 1) ≤ ‖Complex.exp (-ℓ s t) * (z - m)‖ := by
        rw [norm_mul, Complex.norm_exp, Complex.neg_re]
        calc Real.sqrt (B + 1) = Real.exp (-M) * (Real.exp M * Real.sqrt (B + 1)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ _ := by
              gcongr
              exact hM s t
      rw [braidDist, Complex.normSq_eq_norm_sq]
      exact (Real.sqrt_le_left (norm_nonneg _)).1 h2
    simp [slide, nearAxis_of_ge h]

/-- The motion of a small disc about `p` that ends with the half turn. -/
def spin (p : ℂ) (s : ℝ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1, p + Complex.exp ((s * nearAxis 1 (300 * Complex.normSq (x.2 - p)) * Real.pi : ℝ) *
    Complex.I) * (x.2 - p))

/-- The motion run back. -/
theorem spin_neg_spin (p : ℂ) (s : ℝ) (x : ℝ × ℂ) : spin p (-s) (spin p s x) = x := by
  have h : Complex.normSq ((spin p s x).2 - p) = Complex.normSq (x.2 - p) := by
    rw [spin, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [spin, h]
  simp only [spin, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The motion begins at the identity. -/
theorem spin_zero (p : ℂ) (x : ℝ × ℂ) : spin p 0 x = x := by
  simp [spin]

/-- The middle of the disc stands still. -/
theorem spin_self (p : ℂ) (s t : ℝ) : spin p s (t, p) = (t, p) := by
  simp [spin]

/-- The points outside the small disc stand still. -/
theorem spin_of_le {p z : ℂ} (h : 1 / 150 ≤ Complex.normSq (z - p)) (s t : ℝ) :
    spin p s (t, z) = (t, z) := by
  have : nearAxis 1 (300 * Complex.normSq (z - p)) = 0 := nearAxis_of_ge (by linarith)
  simp [spin, this]

/-- Near the middle the motion ends with the half turn. -/
theorem spin_one {p z : ℂ} (h : Complex.normSq (z - p) ≤ 1 / 300) (t : ℝ) :
    spin p 1 (t, z) = (t, 2 * p - z) := by
  have : nearAxis 1 (300 * Complex.normSq (z - p)) = 1 := nearAxis_of_le (by linarith)
  simp only [spin, this, one_mul, Complex.exp_pi_mul_I]
  ring_nf

/-- The turned small discs give families of maps of the solid torus. -/
theorem isSolidFamily_spin {p : ℂ} (hp : ‖p‖ ≤ 1) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsSolidFamily 2 fun s => spin p (u s) where
  contDiff := by
    have hk := contDiff_nearAxis 1
    have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 - p := contDiff_snd.snd.sub contDiff_const
    exact contDiff_snd.fst.prodMk (contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
      (((hu.comp contDiff_fst).mul (hk.comp (contDiff_const.mul (contDiff_normSq hz)))).mul
        contDiff_const)).mul contDiff_const).cexp.mul hz))
  add_period _ _ _ _ := rfl
  of_lt s t z hz := by
    refine spin_of_le ?_ _ _
    have h1 : 1 ≤ ‖z - p‖ := by linarith [norm_sub_norm_le z p]
    rw [Complex.normSq_eq_norm_sq]
    nlinarith

end Knot

end
