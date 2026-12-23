/-
The closed curve into which two like parallels with crossings are merged.
-/
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Profile
import Canon.Lemmas.Analysis.LineSection

/-!
# The root of the merged curve

Merged near `b`, two like parallels with two crossings are one closed curve that runs twice along
the core.  The squares of its places are the values of a function on the circle without zeros that
winds once about the origin, so a root of it changes its sign along the circle.

## Main definitions and results

* `StatementNotions.LikePair.cover`: the squares.
* `StatementNotions.LikePair.exists_root`: the root.
-/

open Real
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions.LikePair

/-- The squares of the places of the merged curve. -/
def cover (s b d A θ : ℝ) : ℂ := bump s b θ - Complex.exp ((2 * A * tilt b d θ : ℝ) * Complex.I)

variable {s b d A θ : ℝ}

theorem cover_re (s b d A θ : ℝ) :
    (cover s b d A θ).re = bump s b θ - cos (2 * A * tilt b d θ) := by
  rw [cover, Complex.sub_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re]

theorem cover_im (s b d A θ : ℝ) : (cover s b d A θ).im = -sin (2 * A * tilt b d θ) := by
  rw [cover, Complex.sub_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_sub]

theorem contDiff_cover (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (cover s b d A) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_bump hs hs1)).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_tilt b d))).mul
      contDiff_const).cexp

theorem periodic_cover : Function.Periodic (cover s b d A) (2 * π) := fun θ => by
  simp only [cover, periodic_bump s b θ, periodic_tilt b d θ]

theorem abs_mul_tilt_lt {B : ℝ} (hB : |B| < π / 2) : |B * tilt b d θ| < π := by
  rw [abs_mul]
  nlinarith [abs_tilt_le b d θ, abs_nonneg B, abs_nonneg (tilt b d θ)]

/-- A small multiple of the first function has the sine zero only where the function is zero. -/
theorem sin_mul_tilt_eq_zero_iff {B : ℝ} (hB0 : B ≠ 0) (hB : |B| < π / 2) :
    sin (B * tilt b d θ) = 0 ↔ tilt b d θ = 0 := by
  have h := abs_lt.1 (abs_mul_tilt_lt (b := b) (d := d) (θ := θ) hB)
  rw [sin_eq_zero_iff_of_lt_of_lt h.1 h.2, mul_eq_zero, or_iff_right hB0]

theorem abs_two_mul_lt (hA : |A| < π / 4) : |2 * A| < π / 2 := by
  rw [abs_mul, abs_two]
  linarith

theorem sin_two_mul_eq_zero_iff (hA0 : A ≠ 0) (hA : |A| < π / 4) :
    sin (2 * A * tilt b d θ) = 0 ↔ tilt b d θ = 0 :=
  sin_mul_tilt_eq_zero_iff (mul_ne_zero two_ne_zero hA0) (abs_two_mul_lt hA)

theorem mul_sin_pos (hA0 : A ≠ 0) (hA : |A| < π / 4) (ht : tilt b d θ ≠ 0) :
    0 < tilt b d θ * (A * sin (2 * A * tilt b d θ)) := by
  have h := abs_mul_tilt_lt (b := b) (d := d) (θ := θ) (abs_two_mul_lt hA)
  rcases lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero two_ne_zero hA0) ht) with h1 | h1
  · nlinarith [sin_neg_of_neg_of_neg_pi_lt h1 (abs_lt.1 h).1]
  · nlinarith [sin_pos_of_pos_of_lt_pi h1 (abs_lt.1 h).2]

/-- The squares are negative at one crossing alone, and never zero. -/
theorem eq_of_cover_mem (hs : 0 < s) (hs1 : s < 1) (hA0 : A ≠ 0) (hA : |A| < π / 4)
    (him : (cover s b d A θ).im = 0) (hre : (cover s b d A θ).re ≤ 0) :
    ∃ k : ℤ, θ = b - 2 * d + k * (2 * π) := by
  rw [cover_im, neg_eq_zero, sin_two_mul_eq_zero_iff hA0 hA] at him
  rw [cover_re, him, mul_zero, cos_zero, sub_nonpos] at hre
  rcases tilt_eq_zero_iff.1 him with ⟨k, rfl⟩ | h
  · rw [(periodic_bump s b).int_mul k b] at hre
    exact absurd ((one_lt_bump_iff hs hs1).2 (by rw [gap_self]; nlinarith)) hre.not_gt
  · exact h

theorem cover_ne_zero (hs : 0 < s) (hs1 : s < 1) (hA0 : A ≠ 0) (hA : |A| < π / 4)
    (h0 : bump s b (b - 2 * d) = 0) (θ : ℝ) : cover s b d A θ ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := eq_of_cover_mem hs hs1 hA0 hA (by rw [h, Complex.zero_im])
    (by rw [h, Complex.zero_re])
  rw [periodic_cover.int_mul k (b - 2 * d)] at h
  have h1 := congrArg Complex.re h
  rw [cover_re, h0, tilt_eq_zero_iff.2 (.inr ⟨0, by simp⟩)] at h1
  norm_num at h1

/-- The first function changes its sign at the second crossing. -/
theorem tilt_pos_and_neg (hd : 0 < d) (hd' : d < π) :
    (∀ θ ∈ Set.Ioo (b - 2 * d) b, 0 < tilt b d θ) ∧
      ∀ θ ∈ Set.Ioo (b - d - π) (b - 2 * d), tilt b d θ < 0 := by
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rw [tilt, ← cos_abs (θ - b + d), sub_pos]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hd'.le
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  · rw [tilt, ← cos_neg (θ - b + d), sub_neg]
    exact cos_lt_cos_of_nonneg_of_le_pi hd.le (by linarith [hθ.1]) (by linarith [hθ.2])

/-- **The root of the merged curve.** -/
theorem exists_root (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) (hd' : d < π) (hA0 : A ≠ 0)
    (hA : |A| < π / 4) (h0 : bump s b (b - 2 * d) = 0) :
    ∃ ρ : ℝ → ℂ, ContDiff ℝ ∞ ρ ∧ (∀ θ, ρ θ ^ 2 = cover s b d A θ) ∧
      ∀ θ, ρ (θ + 2 * π) = -ρ θ := by
  have hne := cover_ne_zero hs hs1 hA0 hA h0
  obtain ⟨F, hF, hexp, -⟩ := Complex.exists_contDiff_log_of_normedSpace
    (contDiff_cover hs hs1) hne (Complex.exp_log (hne 0))
  set ρ : ℝ → ℂ := fun θ => Complex.exp (F θ / 2) with hρ
  have hsm : ContDiff ℝ ∞ ρ := (hF.div_const 2).cexp
  have hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ := fun θ => by
    rw [hρ, ← Complex.exp_nat_mul, ← hexp θ]
    congr 1
    push_cast
    ring
  refine ⟨ρ, hsm, hsq, fun θ => ?_⟩
  have hc := hsm.continuous
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq
    (f := fun θ => ρ (θ + 2 * π)) (g := ρ) (hc.comp (by fun_prop)).continuousOn hc.continuousOn
    (fun θ _ => by simp only [Pi.pow_apply, hsq, periodic_cover θ])
    (fun {θ} _ => Complex.exp_ne_zero _) with h | h
  swap
  · exact h (Set.mem_univ θ)
  exfalso
  have hper : Function.Periodic ρ (2 * π) := fun θ => h (Set.mem_univ θ)
  have hre : ∀ θ, (ρ θ).re ^ 2 - (ρ θ).im ^ 2 = (cover s b d A θ).re ∧
      2 * ((ρ θ).re * (ρ θ).im) = (cover s b d A θ).im := fun θ => by
    rw [← hsq, sq (ρ θ), Complex.mul_re, Complex.mul_im]
    constructor <;> ring
  have hb : b ∈ Set.Ioo (b - 2 * d) (b - 2 * d + 2 * π) := ⟨by linarith, by linarith⟩
  have hz : ∀ θ ∈ Set.Ioo (b - 2 * d) (b - 2 * d + 2 * π), (ρ θ).re ≠ 0 := fun θ hθ h => by
    obtain ⟨k, hk⟩ := eq_of_cover_mem hs hs1 hA0 hA (by rw [← (hre θ).2, h]; ring)
      (by rw [← (hre θ).1, h]; nlinarith [sq_nonneg (ρ θ).im])
    have h1 : (0 : ℝ) < k := by nlinarith [hθ.1, pi_pos]
    have h2 : (k : ℝ) < 1 := by nlinarith [hθ.2, pi_pos]
    have h3 : 0 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  have hpos : ∀ θ ∈ Set.Ioo (b - 2 * d) (b - 2 * d + 2 * π), 0 < (ρ θ).re * (ρ b).re := by
    intro θ hθ
    by_contra hle
    obtain ⟨x, hx, hx0⟩ := isPreconnected_Ioo.intermediate_value hθ hb
      (f := fun θ => (ρ θ).re * (ρ b).re)
      ((Complex.continuous_re.comp hc).mul continuous_const).continuousOn
      ⟨not_lt.1 hle, mul_self_nonneg (ρ b).re⟩
    exact mul_ne_zero (hz x hx) (hz b hb) hx0
  have hF : Continuous fun θ => A * ((ρ θ).im * (ρ b).re) :=
    continuous_const.mul ((Complex.continuous_im.comp hc).mul continuous_const)
  have hsign : ∀ θ, 0 < (ρ θ).re * (ρ b).re → tilt b d θ ≠ 0 →
      tilt b d θ * (A * ((ρ θ).im * (ρ b).re)) < 0 := fun θ hp ht => by
    have h1 := mul_sin_pos hA0 hA ht
    rw [← neg_neg (sin _), ← cover_im s, ← (hre θ).2] at h1
    by_contra hle
    nlinarith [mul_nonneg (sq_nonneg (ρ θ).re) (not_lt.1 hle), mul_pos h1 hp]
  obtain ⟨h1, h2⟩ := tilt_pos_and_neg (b := b) hd hd'
  have h3 : A * ((ρ (b - 2 * d)).im * (ρ b).re) ≤ 0 := by
    refine (isClosed_le hF continuous_const).closure_subset_iff.2 (fun θ hθ => ?_)
      (by rw [closure_Ioo (by linarith)]; exact Set.left_mem_Icc.2 (by linarith) :
        b - 2 * d ∈ closure (Set.Ioo (b - 2 * d) b))
    have := hsign θ (hpos θ ⟨hθ.1, by linarith [hθ.2]⟩) (h1 θ hθ).ne'
    exact (neg_of_mul_neg_right this (h1 θ hθ).le).le
  have h4 : 0 ≤ A * ((ρ (b - 2 * d)).im * (ρ b).re) := by
    refine (isClosed_le continuous_const hF).closure_subset_iff.2 (fun θ hθ => ?_)
      (by rw [closure_Ioo (by linarith)]; exact Set.right_mem_Icc.2 (by linarith) :
        b - 2 * d ∈ closure (Set.Ioo (b - d - π) (b - 2 * d)))
    have := hsign θ (by
      rw [← hper θ]
      exact hpos _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) (h2 θ hθ).ne
    exact (pos_of_mul_neg_right this (h2 θ hθ).le).le
  have h5 : (ρ (b - 2 * d)).im = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1
    (le_antisymm h3 h4)).resolve_left hA0)).resolve_right (hz b hb))
  have h6 := (hre (b - 2 * d)).1
  rw [h5, cover_re, h0, tilt_eq_zero_iff.2 (.inr ⟨0, by simp⟩), mul_zero, cos_zero] at h6
  nlinarith [sq_nonneg (ρ (b - 2 * d)).re]

/-- The derivative of a root away from the saddle. -/
theorem mul_deriv_root (hs : 0 < s) (hs1 : s < 1) {ρ : ℝ → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) (h : bump s b θ = 0) :
    ρ θ * deriv ρ θ = (A * sin (θ - b + d) : ℝ) * Complex.I *
      Complex.exp ((2 * A * tilt b d θ : ℝ) * Complex.I) := by
  have h1 := (hρ.differentiable (by simp) θ).hasDerivAt.pow 2
  have h2 := (hasDerivAt_bump_of_eq_zero hs hs1 h).ofReal_comp.sub
    ((((hasDerivAt_tilt b d θ).const_mul (2 * A)).ofReal_comp).mul_const Complex.I).cexp
  rw [show (ρ ^ 2) = fun θ => cover s b d A θ from funext hsq] at h1
  have h3 := h1.unique h2
  push_cast at h3 ⊢
  linear_combination h3 / 2

/-- The zeros of the first function are simple. -/
theorem sin_ne_zero_of_tilt (hd : 0 < d) (hd' : d < π) (h : tilt b d θ = 0) :
    sin (θ - b + d) ≠ 0 := fun h0 => by
  have h1 := sin_sq_add_cos_sq (θ - b + d)
  rw [h0, sub_eq_zero.1 h] at h1
  nlinarith [sin_sq_add_cos_sq d, sin_pos_of_pos_of_lt_pi hd hd']

/-- The places of the merged curve cross the vertical through the middle at one angle. -/
theorem eq_of_root_re_eq_zero (hs : 0 < s) (hs1 : s < 1) (hA0 : A ≠ 0) (hA : |A| < π / 4)
    {ρ : ℝ → ℂ} (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) (h : (ρ θ).re = 0) :
    ∃ k : ℤ, θ = b - 2 * d + k * (2 * π) := by
  refine eq_of_cover_mem hs hs1 hA0 hA ?_ ?_ <;> rw [← hsq, sq]
  · rw [Complex.mul_im, h]
    ring
  · rw [Complex.mul_re, h]
    nlinarith [sq_nonneg (ρ θ).im]

/-- There they cross it transversally. -/
theorem deriv_root_re_ne_zero (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) (hd' : d < π) (hA0 : A ≠ 0)
    (hA : |A| < π / 4) (h0 : bump s b (b - 2 * d) = 0) {ρ : ℝ → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) (h : (ρ θ).re = 0) : (deriv ρ θ).re ≠ 0 := by
  obtain ⟨k, hk⟩ := eq_of_root_re_eq_zero hs hs1 hA0 hA hsq h
  have h1 : tilt b d θ = 0 := tilt_eq_zero_iff.2 (.inr ⟨k, hk⟩)
  have h2 := congrArg Complex.im (mul_deriv_root hs hs1 hρ hsq (θ := θ)
    (by rw [hk, (periodic_bump s b).int_mul k, h0]))
  rw [h1, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.mul_im, h,
    zero_mul, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
  intro h3
  rw [h3, mul_zero] at h2
  exact mul_ne_zero hA0 (sin_ne_zero_of_tilt hd hd' h1) h2.symm

end StatementNotions.LikePair

end
