/-
Linear equations that are complex linear for another complex structure.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator

/-!
# Changes of complex structures

The linear equation `dk(Y) + i dk(iY) = B (k, dk)` for a function `k` on a surface may be complex
linear for a complex structure `j` of the values that is near the standard one. Then a linear change
of the values makes it complex linear for the standard structure. There is a path of such changes
from the identity, along which the terms of order one stay small.

## Main definitions

* `EmbeddedContact.straightMap r j`: the linear changes of the values.
* `EmbeddedContact.straightTerm r j B`: the equation after the change.

## Main results

* `EmbeddedContact.norm_straightTerm_le`: the terms of order one.
* `EmbeddedContact.straightTerm_one_smul`: the last equation is complex linear.
* `EmbeddedContact.norm_straightTerm_sub_straightTerm_le`,
  `EmbeddedContact.norm_straightTerm_sub_le`: the equations are near each other.
-/

open Complex FarFloer.Taubes Set
open scoped ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- Complex structures of the plane. -/
private theorem exists_turn_eq {j : ℂ →L[ℝ] ℂ} (hj : ∀ w, j (j w) = -w) :
    ∃ (s : ℝ) (b : ℂ), (∀ w, j w = I * s * w + b * conj w) ∧ s ^ 2 = 1 + ‖b‖ ^ 2 := by
  obtain ⟨a, b, h⟩ : ∃ a b : ℂ, ∀ w, j w = a * w + b * conj w := by
    refine ⟨(j 1 - I * j I) / 2, (j 1 + I * j I) / 2, fun w => ?_⟩
    have h1 : w = w.re • (1 : ℂ) + w.im • I := by simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    have h2 : conj w = w.re - w.im * I := by apply Complex.ext <;> simp
    rw [h2, real_smul, real_smul]
    linear_combination (j I * w.im) * I_mul_I + (j 1 - I * j I) / 2 * re_add_im w
  have h1 := hj 1
  have h2 := hj I
  simp only [h, map_add, map_mul, conj_I, map_one, map_neg] at h1 h2
  have h3 : a * a + b * conj b = -1 := by
    linear_combination h1 / 2 - I * h2 / 2 +
      (a * a - a * b - b * conj a + b * conj b + 1) / 2 * I_mul_I
  have h4 : b * (a + conj a) = 0 := by
    linear_combination h1 - h3
  have h5 : a.re * a.re - a.im * a.im + ‖b‖ ^ 2 = -1 := by
    rw [mul_conj'] at h3
    simpa [← ofReal_pow] using congrArg re h3
  have h6 : a.re = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · rw [h] at h3
      have h6 : a.re * a.im + a.im * a.re = 0 := by simpa using congrArg im h3
      rw [h, norm_zero] at h5
      nlinarith [sq_nonneg a.re]
    · simpa using congrArg re h
  have h7 : a = I * a.im := by apply Complex.ext <;> simp [h6]
  refine ⟨a.im, b, fun w => by rw [h, ← h7], ?_⟩
  rw [h6] at h5
  linarith

/-- The norm of a linear function of two complex numbers. -/
private theorem norm_add_norm_add_norm_le {a b c : ℂ} {r : ℝ}
    (h : ∀ P : ℂ × ℂ, ‖a * P.1 + b * conj P.1 + c * P.2‖ ≤ r * ‖P‖) : ‖a‖ + ‖b‖ + ‖c‖ ≤ r := by
  let u (x : ℝ) : ℂ := exp (x * I)
  have hu (x : ℝ) : ‖u x‖ = 1 := norm_exp_ofReal_mul_I x
  have h1 (z : ℂ) (x : ℝ) : z * u x = ‖z‖ * u (arg z + x) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    simp only [u]
    rw [mul_assoc, ← exp_add]
    push_cast
    ring_nf
  have h2 (x : ℝ) : conj (u x) = u (-x) := by
    simp [u, ← exp_conj]
  have h3 := h (u ((arg b - arg a) / 2), u ((arg a + arg b) / 2 - arg c))
  rw [h2, h1 a, h1 b, h1 c] at h3
  have h4 : arg a + (arg b - arg a) / 2 = (arg a + arg b) / 2 := by ring
  have h5 : arg b + -((arg b - arg a) / 2) = (arg a + arg b) / 2 := by ring
  have h6 : arg c + ((arg a + arg b) / 2 - arg c) = (arg a + arg b) / 2 := by ring
  rw [h4, h5, h6, ← add_mul, ← add_mul, norm_mul, hu, mul_one, Prod.norm_mk, hu, hu, max_self,
    mul_one] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [← ofReal_add, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]

/-- The part of order one of a linear equation that is complex linear for a complex structure, which
is near the standard one. -/
private theorem exists_turn_eq_of_norm_le {j : ℂ →L[ℝ] ℂ} (hj : ∀ w, j (j w) = -w)
    {D : ℂ × ℂ → ℂ} {x y : ℝ}
    (hD : ∀ P : ℂ × ℂ, P.1 + I * P.2 - D P = -I * (j P.1 - (x • P.1 + y • P.2)))
    (h : ∀ P, ‖D P‖ ≤ 1 / 4 * ‖P‖) : ∃ (s : ℝ) (b : ℂ), (∀ w, j w = I * s * w + b * conj w) ∧
      s ^ 2 = 1 + ‖b‖ ^ 2 ∧ ‖(1 - s - I * x : ℂ)‖ + ‖b‖ + |1 - y| ≤ 1 / 4 := by
  obtain ⟨s, b, h1, h2⟩ := exists_turn_eq hj
  refine ⟨s, b, h1, h2, ?_⟩
  have h3 := norm_add_norm_add_norm_le (a := 1 - s - I * x) (b := I * b) (c := I * (1 - y))
    (r := 1 / 4) fun P => by
      refine le_trans (le_of_eq ?_) (h P)
      congr 1
      have h4 := hD P
      rw [h1, real_smul, real_smul] at h4
      linear_combination h4 - s * P.1 * I_mul_I
  rw [norm_mul, norm_mul, norm_I, one_mul, one_mul] at h3
  have h4 : ‖(1 - y : ℂ)‖ = |1 - y| := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rwa [h4] at h3

/-- A path from the identity to a map that carries the standard complex structure to `j`. -/
def straightMap (r : ℝ) (j : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  .id ℝ ℂ - (r / 2) • (.id ℝ ℂ + j.comp mulI)

/-- The equation `dk(Y) + i dk(i Y) = B (k, dk)` after a change of the complex structure. -/
def straightTerm (r : ℝ) (j : ℂ →L[ℝ] ℂ) (B : ℂ × ℂ × ℂ →L[ℝ] ℂ) : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  let D : ℂ × ℂ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℂ).coprod mulI ∘L .snd ℝ ℂ (ℂ × ℂ)
  D - (straightMap r j).comp (D - B - (r / 2) • (D - B -
    mulI.comp (j.comp (mulI.comp ((D - B).comp (mulI.prodMap (mulI.prodMap mulI)))))))

theorem straightMap_apply (r : ℝ) (j : ℂ →L[ℝ] ℂ) (w : ℂ) :
    straightMap r j w = w - r / 2 * (w + j (I * w)) := by
  change w - (r / 2) • (w + j (I * w)) = _
  rw [real_smul]
  push_cast
  rfl

theorem straightTerm_apply (r : ℝ) (j : ℂ →L[ℝ] ℂ) (B : ℂ × ℂ × ℂ →L[ℝ] ℂ) (q : ℂ × ℂ × ℂ) :
    let K (q : ℂ × ℂ × ℂ) : ℂ := q.2.1 + I * q.2.2 - B q
    straightTerm r j B q = q.2.1 + I * q.2.2 -
      straightMap r j (K q - r / 2 * (K q - I * j (I * K (I • q)))) := by
  intro K
  change q.2.1 + I * q.2.2 - straightMap r j (K q - (r / 2) • (K q - I * j (I * K (I • q)))) = _
  simp

/-- The terms of order one stay small. -/
theorem norm_straightTerm_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {j : ℂ →L[ℝ] ℂ}
    (hj : ∀ w, j (j w) = -w) {B : ℂ × ℂ × ℂ →L[ℝ] ℂ} {x y : ℝ}
    (hB : ∀ P : ℂ × ℂ, P.1 + I * P.2 - B (0, P) = -I * (j P.1 - (x • P.1 + y • P.2)))
    (h : ∀ P, ‖B (0, P)‖ ≤ 1 / 4 * ‖P‖) (P : ℂ × ℂ) :
    ‖straightTerm r j B (0, P)‖ ≤ 1 / 4 * ‖P‖ := by
  obtain ⟨s, b, h1, h2, h3⟩ := exists_turn_eq_of_norm_le hj hB h
  have h4 : straightTerm r j B (0, P) =
      (-(1 - r + r ^ 2 / 2) * (s - 1) - I * (1 + (r - r ^ 2 / 2) * (s - 1)) * x) * P.1 +
        I * ((1 - r) * b) * conj P.1 + I * (1 - (1 + (r - r ^ 2 / 2) * (s - 1)) * y) * P.2 := by
    have h5 : (s : ℂ) ^ 2 = 1 + b * conj b := by
      rw [mul_conj']
      exact_mod_cast congrArg ofReal h2
    have h6 (P : ℂ × ℂ) : P.1 + I * P.2 - B (0, P) =
        -I * (I * s * P.1 + b * conj P.1 - (x * P.1 + y * P.2)) := by
      rw [hB, h1, real_smul, real_smul]
    have h7 : I • ((0 : ℂ), P) = (0, I • P) := by simp
    have h8 := I_mul_I
    rw [straightTerm_apply, straightMap_apply, h7]
    beta_reduce
    rw [h6, h6]
    simp only [h1, map_add, map_sub, map_mul, map_neg, conj_I, conj_ofReal, conj_conj,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_div₀, map_ofNat]
    clear * - h5 h8
    generalize I = i at *
    grind
  obtain ⟨hr0, hr1⟩ := hr
  have k1 : |1 - s| ≤ ‖(1 - s - I * x : ℂ)‖ := by simpa using abs_re_le_norm (1 - s - I * x : ℂ)
  have k2 : |x| ≤ ‖(1 - s - I * x : ℂ)‖ := by simpa using abs_im_le_norm (1 - s - I * x : ℂ)
  have k3 : 0 ≤ s - 1 := by
    nlinarith [abs_le.1 k1, norm_nonneg b, abs_nonneg (1 - y)]
  have k4 : s - 1 ≤ ‖b‖ / 8 := by
    nlinarith [norm_nonneg b, abs_nonneg (1 - y), norm_nonneg (1 - s - I * x : ℂ)]
  have k5 : |y| ≤ 5 / 4 := by
    have := abs_sub_abs_le_abs_sub y 1
    rw [abs_one, abs_sub_comm] at this
    linarith [norm_nonneg b, norm_nonneg (1 - s - I * x : ℂ)]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (r - r ^ 2 / 2) * (s - 1) := ⟨_, rfl⟩
  have k6 : 0 ≤ δ := by
    rw [hδ]
    exact mul_nonneg (by nlinarith) k3
  have k7 : δ ≤ r * (‖b‖ / 8) := by
    rw [hδ]
    exact mul_le_mul (by nlinarith) k4 k3 hr0
  have e1 : ‖(-(1 - r + r ^ 2 / 2) * (s - 1) - I * (1 + (r - r ^ 2 / 2) * (s - 1)) * x : ℂ)‖ ≤
      ‖(1 - s - I * x : ℂ)‖ + δ / 4 := by
    have e1 : (-(1 - r + r ^ 2 / 2) * (s - 1) - I * (1 + (r - r ^ 2 / 2) * (s - 1)) * x : ℂ) =
        (1 - r + r ^ 2 / 2 : ℝ) * (1 - s - I * x) + (r - r ^ 2 / 2 : ℝ) * -(I * x) +
          (δ : ℝ) * -(I * x) := by
      rw [hδ]
      push_cast
      ring
    rw [e1]
    refine norm_add₃_le.trans ?_
    have e2 : ‖-(I * x)‖ = |x| := by simp
    rw [norm_mul, norm_mul, norm_mul _ (-(I * (x : ℂ))), norm_real, norm_real, norm_real, e2,
      Real.norm_of_nonneg (by nlinarith), Real.norm_of_nonneg (by nlinarith),
      Real.norm_of_nonneg k6]
    have e3 : 0 ≤ r - r ^ 2 / 2 := by nlinarith
    have e4 : |x| ≤ 1 / 4 := by linarith [norm_nonneg b, abs_nonneg (1 - y)]
    linarith [mul_nonneg e3 (sub_nonneg.2 k2), mul_nonneg k6 (sub_nonneg.2 e4)]
  have e2 : ‖(I * ((1 - r) * b) : ℂ)‖ = (1 - r) * ‖b‖ := by
    have e2 : (1 - r : ℂ) = (1 - r : ℝ) := by push_cast; rfl
    rw [norm_mul, norm_I, one_mul, norm_mul, e2, norm_real, Real.norm_of_nonneg (by linarith)]
  have e3 : ‖(I * (1 - (1 + (r - r ^ 2 / 2) * (s - 1)) * y) : ℂ)‖ ≤ |1 - y| + δ * (5 / 4) := by
    have e3 : (1 - (1 + (r - r ^ 2 / 2) * (s - 1)) * y : ℂ) = (1 - y - δ * y : ℝ) := by
      rw [hδ]
      push_cast
      ring
    rw [norm_mul, norm_I, one_mul, e3, norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg k6]
    exact mul_le_mul_of_nonneg_left k5 k6
  rw [h4]
  refine norm_add₃_le.trans ?_
  rw [norm_mul, norm_mul _ (conj P.1), norm_mul _ P.2, e2, norm_conj]
  have k8 := norm_fst_le P
  have k9 := norm_snd_le P
  have k10 : 0 ≤ ‖P‖ := norm_nonneg P
  refine (add_le_add (add_le_add (mul_le_mul e1 k8 (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left k8 (mul_nonneg (by linarith) (norm_nonneg b))))
      (mul_le_mul e3 k9 (norm_nonneg _) (by positivity))).trans ?_
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ k10
  nlinarith [norm_nonneg b]

/-- The complex structure is near the standard one. -/
theorem norm_turn_add_le {j : ℂ →L[ℝ] ℂ} (hj : ∀ w, j (j w) = -w) {B : ℂ × ℂ × ℂ →L[ℝ] ℂ} {x y : ℝ}
    (hB : ∀ P : ℂ × ℂ, P.1 + I * P.2 - B (0, P) = -I * (j P.1 - (x • P.1 + y • P.2)))
    (h : ∀ P, ‖B (0, P)‖ ≤ 1 / 4 * ‖P‖) (w : ℂ) : ‖w + j (I * w)‖ ≤ 1 / 4 * ‖w‖ := by
  obtain ⟨s, b, h1, h2, h3⟩ := exists_turn_eq_of_norm_le hj hB h
  have k1 : |1 - s| ≤ ‖(1 - s - I * x : ℂ)‖ := by simpa using abs_re_le_norm (1 - s - I * x : ℂ)
  have h4 : w + j (I * w) = (1 - s : ℝ) * w + b * conj (I * w) := by
    rw [h1]
    push_cast
    linear_combination s * w * I_mul_I
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_conj, norm_mul, norm_I, one_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; linarith [abs_nonneg (1 - y)])
    (norm_nonneg w)

section One

variable {j : ℂ →L[ℝ] ℂ} (hj : ∀ w, j (j w) = -w)
include hj

/-- The last map carries the complex structure of the equations to the standard one. -/
theorem straightMap_one_mul (w : ℂ) : straightMap 1 j (-I * j (I * w)) = I * straightMap 1 j w := by
  have h1 : I * (-I * j (I * w)) = j (I * w) := by
    linear_combination -(j (I * w)) * I_mul_I
  rw [straightMap_apply, straightMap_apply, h1, hj]
  push_cast
  ring

/-- The last map carries the standard complex structure to `j`. -/
theorem turn_straightMap_one (w : ℂ) : j (straightMap 1 j w) = straightMap 1 j (I * w) := by
  have h1 : straightMap 1 j w = (1 / 2 : ℝ) • (w - j (I * w)) := by
    rw [straightMap_apply, real_smul]
    push_cast
    ring
  have h2 : I * (I * w) = -w := by linear_combination w * I_mul_I
  rw [h1, map_smul, map_sub, hj, straightMap_apply, h2, map_neg, real_smul]
  push_cast
  ring

/-- The last equation is complex linear. -/
theorem straightTerm_one_smul (B : ℂ × ℂ × ℂ →L[ℝ] ℂ) (q : ℂ × ℂ × ℂ) :
    straightTerm 1 j B (I • q) = I * straightTerm 1 j B q := by
  rw [straightTerm_apply, straightTerm_apply]
  set K : ℂ × ℂ × ℂ → ℂ := fun q => q.2.1 + I * q.2.2 - B q
  have h1 : K (I • I • q) = -K q := by
    have h1 : I • I • q = -q := by rw [smul_smul, I_mul_I, neg_one_smul]
    simp only [K, h1, map_neg, Prod.snd_neg, Prod.fst_neg]
    ring
  have h2 : I * (K q - (1 : ℝ) / 2 * (K q - I * j (I * K (I • q)))) =
      (1 / 2 : ℝ) • (I * K q - j (I * K (I • q))) := by
    rw [real_smul]
    push_cast
    linear_combination j (I * K (I • q)) / 2 * I_mul_I
  have h3 : K (I • q) - (1 : ℝ) / 2 * (K (I • q) - I * j (I * K (I • I • q))) =
      -I * j (I * (K q - (1 : ℝ) / 2 * (K q - I * j (I * K (I • q))))) := by
    rw [h2, map_smul, map_sub, hj, h1, mul_neg, map_neg, real_smul]
    push_cast
    linear_combination K (I • q) / 2 * I_mul_I
  rw [h3, straightMap_one_mul hj]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  ring

end One

theorem continuous_straightMap (r : ℝ) : Continuous (straightMap r) := by
  unfold straightMap
  fun_prop

theorem continuous_straightTerm (r : ℝ) :
    Continuous fun x : (ℂ →L[ℝ] ℂ) × (ℂ × ℂ × ℂ →L[ℝ] ℂ) => straightTerm r x.1 x.2 := by
  unfold straightTerm straightMap
  fun_prop

theorem straightMap_zero (j : ℂ →L[ℝ] ℂ) (w : ℂ) : straightMap 0 j w = w := by
  simp [straightMap_apply]

theorem straightTerm_zero (j : ℂ →L[ℝ] ℂ) (B : ℂ × ℂ × ℂ →L[ℝ] ℂ) : straightTerm 0 j B = B := by
  refine ContinuousLinearMap.ext fun q => ?_
  rw [straightTerm_apply, straightMap_zero]
  simp

/-- The maps are near the identity. -/
theorem norm_straightMap_sub_le {r r' : ℝ} {j : ℂ →L[ℝ] ℂ}
    (hj : ∀ w, ‖w + j (I * w)‖ ≤ 1 / 4 * ‖w‖) (w : ℂ) :
    ‖straightMap r j w - straightMap r' j w‖ ≤ |r - r'| * ‖w‖ := by
  have h1 : straightMap r j w - straightMap r' j w = ((r' - r) / 2) • (w + j (I * w)) := by
    rw [straightMap_apply, straightMap_apply, real_smul]
    push_cast
    ring
  rw [h1, norm_smul, Real.norm_eq_abs, abs_div, abs_sub_comm, abs_two]
  nlinarith [mul_le_mul_of_nonneg_left (hj w) (abs_nonneg (r - r')), abs_nonneg (r - r'),
    norm_nonneg w, mul_nonneg (abs_nonneg (r - r')) (norm_nonneg w)]

section Estimate

variable {j : ℂ →L[ℝ] ℂ} {B : ℂ × ℂ × ℂ →L[ℝ] ℂ} {κ η r r' : ℝ}

/-- The equation after the change, in powers of `r`. -/
private theorem straightTerm_eq (r : ℝ) (j : ℂ →L[ℝ] ℂ) (B : ℂ × ℂ × ℂ →L[ℝ] ℂ) (q : ℂ × ℂ × ℂ) :
    let K (q : ℂ × ℂ × ℂ) : ℂ := q.2.1 + I * q.2.2 - B q
    let W (w : ℂ) : ℂ := w + j (I * w)
    let X := K q + I * K (I • q) - I * W (K (I • q))
    straightTerm r j B q = B q + (r / 2 : ℝ) • (X + W (K q)) - (r ^ 2 / 4 : ℝ) • W X := by
  intro K W X
  have h1 : K q - I * j (I * K (I • q)) = X := by
    simp only [X, W]
    ring
  have h2 : I * (K q - r / 2 * X) = I * K q - (r / 2 : ℝ) • (I * X) := by
    rw [real_smul]
    push_cast
    ring
  rw [straightTerm_apply]
  change q.2.1 + I * q.2.2 - straightMap r j (K q - r / 2 * (K q - I * j (I * K (I • q)))) = _
  rw [h1, straightMap_apply, h2, map_sub, map_smul]
  simp only [real_smul, W, K]
  push_cast
  ring

private theorem norm_I_smul (q : ℂ × ℂ × ℂ) : ‖I • q‖ = ‖q‖ := by
  rw [norm_smul, norm_I, one_mul]

variable (hr : r ∈ Icc (0 : ℝ) 1) (hκ : ∀ q : ℂ × ℂ × ℂ, ‖q.2.1 + I * q.2.2 - B q‖ ≤ κ * ‖q‖)
include hr hκ

/-- The equations depend continuously on `r`. -/
theorem norm_straightTerm_sub_straightTerm_le (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hj : ∀ w, ‖w + j (I * w)‖ ≤ 1 / 4 * ‖w‖) (q : ℂ × ℂ × ℂ) :
    ‖straightTerm r j B q - straightTerm r' j B q‖ ≤ 2 * κ * |r - r'| * ‖q‖ := by
  rw [straightTerm_eq, straightTerm_eq]
  set K : ℂ × ℂ × ℂ → ℂ := fun q => q.2.1 + I * q.2.2 - B q
  set W : ℂ → ℂ := fun w => w + j (I * w)
  set X := K q + I * K (I • q) - I * W (K (I • q))
  have h1 : ‖K (I • q)‖ ≤ κ * ‖q‖ := (hκ _).trans_eq (by rw [norm_I_smul])
  have h2 : ‖X‖ ≤ 9 / 4 * (κ * ‖q‖) := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
    linarith [hκ q, hj (K (I • q))]
  have h3 : ‖X + W (K q)‖ ≤ 5 / 2 * (κ * ‖q‖) :=
    (norm_add_le _ _).trans (by linarith [hκ q, hj (K q)])
  have h4 : B q + (r / 2 : ℝ) • (X + W (K q)) - (r ^ 2 / 4 : ℝ) • W X -
      (B q + (r' / 2 : ℝ) • (X + W (K q)) - (r' ^ 2 / 4 : ℝ) • W X) =
        (r - r') • ((1 / 2 : ℝ) • (X + W (K q)) - ((r + r') / 4) • W X) := by
    module
  rw [h4, norm_smul, Real.norm_eq_abs]
  have h5 : ‖(1 / 2 : ℝ) • (X + W (K q)) - ((r + r') / 4) • W X‖ ≤ 2 * (κ * ‖q‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by linarith [hr.1, hr'.1])]
    have h6 := hj X
    have h7 : (r + r') / 4 ≤ 1 / 2 := by linarith [hr.2, hr'.2]
    have h8 := mul_le_mul h7 h6 (norm_nonneg _) (by norm_num)
    change _ + _ * ‖X + j (I * X)‖ ≤ _
    linarith [norm_nonneg X, (norm_nonneg _).trans (hκ q)]
  exact (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans_eq (by ring)

/-- The change is small where the complex structure is near the standard one and the equation is
nearly complex linear. -/
theorem norm_straightTerm_sub_le (hη : η ≤ 1) (hj : ∀ w, ‖w + j (I * w)‖ ≤ η * ‖w‖)
    (q : ℂ × ℂ × ℂ) :
    ‖straightTerm r j B q - B q‖ ≤ ‖B q + I * B (I • q)‖ + 2 * η * (κ * ‖q‖) := by
  rw [straightTerm_eq]
  set K : ℂ × ℂ × ℂ → ℂ := fun q => q.2.1 + I * q.2.2 - B q
  set W : ℂ → ℂ := fun w => w + j (I * w)
  set X := K q + I * K (I • q) - I * W (K (I • q))
  have h0 : 0 ≤ η := by simpa using (norm_nonneg _).trans (hj 1)
  have h1 : ‖W (K (I • q))‖ ≤ η * (κ * ‖q‖) := (hj _).trans
    (mul_le_mul_of_nonneg_left ((hκ _).trans_eq (by rw [norm_I_smul])) h0)
  have h2 : ‖W (K q)‖ ≤ η * (κ * ‖q‖) := (hj _).trans (mul_le_mul_of_nonneg_left (hκ _) h0)
  have h3 : K q + I * K (I • q) = -(B q + I * B (I • q)) := by
    simp only [K, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    linear_combination (q.2.1 + I * q.2.2) * I_mul_I
  have h4 : ‖X‖ ≤ ‖B q + I * B (I • q)‖ + η * (κ * ‖q‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [h3, norm_neg]
    · rwa [norm_mul, norm_I, one_mul]
  have h5 : ‖W X‖ ≤ ‖X‖ := (hj X).trans (mul_le_of_le_one_left (norm_nonneg _) hη)
  have h6 : B q + (r / 2 : ℝ) • (X + W (K q)) - (r ^ 2 / 4 : ℝ) • W X - B q =
      (r / 2 : ℝ) • (X + W (K q)) - (r ^ 2 / 4 : ℝ) • W X := by
    abel
  rw [h6]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hr.1]),
    Real.norm_of_nonneg (by positivity)]
  have h7 : r / 2 ≤ 1 / 2 := by linarith [hr.2]
  have h8 : r ^ 2 / 4 ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
  have h9 := mul_le_mul h7 ((norm_add_le X (W (K q))).trans (add_le_add le_rfl h2)) (norm_nonneg _)
    (by norm_num)
  have h10 := mul_le_mul h8 h5 (norm_nonneg _) (by norm_num)
  linarith [norm_nonneg X, (norm_nonneg _).trans h2]

end Estimate

end EmbeddedContact
