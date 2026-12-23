/-
The return curve of the plane stadium over the middle of the axis.
-/
import Canon.Lemmas.Analysis.Stadium
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The return curve of the plane stadium

On the second half of its period the centre line `s ↦ (stadiumLam δ s, stadiumHeight w s)` of the
plane stadium `Real.stadium δ w` comes back above the axis.  Over the middle part `[δ, 1 - δ]` of
the axis this return curve is a graph over the axis which moves backwards, and its slope is small
against its height: there is a constant `K`, depending on `δ` alone, such that
`|deriv (stadiumHeight w) s| ≤ K * stadiumHeight w s * |deriv (stadiumLam δ) s|` at every such
parameter, and the height is a Lipschitz function of the first coordinate with constant `K * w`.

With `u = cos (2 * π * s)` and `v = sin (2 * π * s) < 0` the first coordinate is
`1/2 - u * ((1 - δ)/2 - δ/8 * v)`; if it lies in `[δ, 1 - δ]` then `|u| * (1 - δ) ≤ 1 - 2 * δ`,
hence `δ / 2 ≤ v ^ 2`, and all the bounds follow from these two inequalities.

## Main results

* `Real.abs_cos_mul_le_of_stadiumLam_mem`: the parameters of the return curve over the middle of
  the axis.
* `Real.deriv_stadiumLam_le_of_abs_cos_mul_le`, `Real.abs_deriv_stadiumHeight_le`: the return
  curve moves backwards there, with slope small against its height.
* `Real.exists_stadium_return`: the constant `K`.
-/

open Set

noncomputable section

namespace Real

/-- A parameter of the return curve of the stadium whose first coordinate lies in `[δ, 1 - δ]`
has `|cos (2 * π * s)| ≤ (1 - 2 * δ) / (1 - δ)`. -/
theorem abs_cos_mul_le_of_stadiumLam_mem {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s : ℝ}
    (hs : sin (2 * π * s) < 0) (hl : stadiumLam δ s ∈ Icc δ (1 - δ)) :
    |cos (2 * π * s)| * (1 - δ) ≤ 1 - 2 * δ := by
  have e : stadiumLam δ s - 1 / 2 =
      -(cos (2 * π * s) * ((1 - δ) / 2 - δ / 8 * sin (2 * π * s))) := by
    rw [stadiumLam]
    ring
  have hm : (1 - δ) / 2 ≤ (1 - δ) / 2 - δ / 8 * sin (2 * π * s) := by nlinarith
  have habs : |cos (2 * π * s)| * ((1 - δ) / 2 - δ / 8 * sin (2 * π * s)) ≤ 1 / 2 - δ := by
    have h : |stadiumLam δ s - 1 / 2| ≤ 1 / 2 - δ := by
      rw [abs_le]
      constructor <;> linarith [hl.1, hl.2]
    rwa [e, abs_neg, abs_mul,
      abs_of_pos (a := (1 - δ) / 2 - δ / 8 * sin (2 * π * s)) (by linarith)] at h
  nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (cos (2 * π * s)))]

/-- Where `|cos (2 * π * s)| ≤ (1 - 2 * δ) / (1 - δ)`, the square of `sin (2 * π * s)` is at
least `δ * (2 - 3 * δ) / (1 - δ) ^ 2`, hence at least `δ / 2`. -/
theorem le_sin_sq_of_abs_cos_mul_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s : ℝ}
    (hc : |cos (2 * π * s)| * (1 - δ) ≤ 1 - 2 * δ) :
    δ * (2 - 3 * δ) ≤ sin (2 * π * s) ^ 2 * (1 - δ) ^ 2 ∧ δ / 2 ≤ sin (2 * π * s) ^ 2 := by
  have huv := cos_sq_add_sin_sq (2 * π * s)
  have hu2 : cos (2 * π * s) ^ 2 * (1 - δ) ^ 2 ≤ (1 - 2 * δ) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (by linarith)) hc 2
    rwa [mul_pow, sq_abs] at h
  have h1 : δ * (2 - 3 * δ) ≤ sin (2 * π * s) ^ 2 * (1 - δ) ^ 2 := by nlinarith
  refine ⟨h1, ?_⟩
  have h2 : sin (2 * π * s) ^ 2 * (1 - δ) ^ 2 ≤ sin (2 * π * s) ^ 2 := by
    have : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (sin (2 * π * s))]
  nlinarith

/-- Over the middle of the axis the return curve of the stadium moves backwards, at a definite
speed. -/
theorem deriv_stadiumLam_le_of_abs_cos_mul_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s : ℝ}
    (hs : sin (2 * π * s) < 0) (hc : |cos (2 * π * s)| * (1 - δ) ≤ 1 - 2 * δ) :
    deriv (stadiumLam δ) s ≤ -(3 * π * δ / 4) := by
  rw [deriv_stadiumLam]
  have huv := cos_sq_add_sin_sq (2 * π * s)
  have hv2 := (le_sin_sq_of_abs_cos_mul_le hδ hδ' hc).1
  have hv : δ ≤ (1 - δ) * -sin (2 * π * s) := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    have h0 : 0 ≤ (1 - δ) * -sin (2 * π * s) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h : (1 - δ) / 2 * sin (2 * π * s) +
      δ / 8 * (cos (2 * π * s) ^ 2 - sin (2 * π * s) ^ 2) ≤ -(3 * δ / 8) := by
    have hu1 : cos (2 * π * s) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin (2 * π * s))]
    nlinarith [sq_nonneg (sin (2 * π * s))]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

/-- On the return curve the centre line of the stadium is above the axis. -/
theorem stadiumHeight_pos_of_sin_neg {w : ℝ} (hw : 0 < w) {s : ℝ} (hs : sin (2 * π * s) < 0) :
    0 < stadiumHeight w s :=
  mul_pos hw (expNegInvGlue.pos_of_pos (neg_pos.2 hs))

/-- The centre line of the stadium of width `w` is nowhere higher than `w`. -/
theorem stadiumHeight_le {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : stadiumHeight w s ≤ w := by
  have h1 : expNegInvGlue (-sin (2 * π * s)) ≤ 1 := by
    rw [expNegInvGlue]
    split_ifs with h
    · exact zero_le_one
    · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
  rw [stadiumHeight]
  nlinarith

/-- Over the middle of the axis the slope of the return curve of the stadium is small against
its height. -/
theorem abs_deriv_stadiumHeight_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s : ℝ}
    (hs : sin (2 * π * s) < 0) (hc : |cos (2 * π * s)| * (1 - δ) ≤ 1 - 2 * δ) {w : ℝ}
    (hw : 0 < w) :
    |deriv (stadiumHeight w) s| ≤
      16 / (3 * δ ^ 2) * stadiumHeight w s * |deriv (stadiumLam δ) s| := by
  have hπ := pi_pos
  have hL := deriv_stadiumLam_le_of_abs_cos_mul_le hδ hδ' hs hc
  have hLabs : 3 * π * δ / 4 ≤ |deriv (stadiumLam δ) s| := by
    have : 0 < 3 * π * δ / 4 := by positivity
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hH := stadiumHeight_pos_of_sin_neg hw hs
  have hv2 := (le_sin_sq_of_abs_cos_mul_le hδ hδ' hc).2
  have hv2pos : 0 < sin (2 * π * s) ^ 2 := by linarith
  have hd : deriv (stadiumHeight w) s =
      -(2 * π * cos (2 * π * s) * stadiumHeight w s * (sin (2 * π * s) ^ 2)⁻¹) := by
    rw [deriv_stadiumHeight, (expNegInvGlue_hasDerivAt_of_pos (neg_pos.2 hs)).deriv, neg_sq,
      stadiumHeight]
    ring
  have h1 : |deriv (stadiumHeight w) s| ≤ 4 * π / δ * stadiumHeight w s := by
    rw [hd, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos hH, abs_of_pos (inv_pos.2 hv2pos)]
    have hinv : (sin (2 * π * s) ^ 2)⁻¹ ≤ 2 / δ := by
      rw [inv_le_comm₀ hv2pos (by positivity), inv_div]
      exact hv2
    have hu : |cos (2 * π * s)| ≤ 1 := abs_cos_le_one _
    calc 2 * π * |cos (2 * π * s)| * stadiumHeight w s * (sin (2 * π * s) ^ 2)⁻¹
        ≤ 2 * π * 1 * stadiumHeight w s * (2 / δ) := by gcongr
      _ = 4 * π / δ * stadiumHeight w s := by ring
  calc |deriv (stadiumHeight w) s| ≤ 4 * π / δ * stadiumHeight w s := h1
    _ = 16 / (3 * δ ^ 2) * stadiumHeight w s * (3 * π * δ / 4) := by
      field_simp
      ring
    _ ≤ 16 / (3 * δ ^ 2) * stadiumHeight w s * |deriv (stadiumLam δ) s| := by gcongr

/-- Between two parameters `s ≤ s'` of the second half of the period which lie over the middle
of the axis, the height of the return curve of the stadium changes at most by `16 / (3 * δ ^ 2)`
times `w` times the change of its first coordinate, which decreases. -/
theorem abs_stadiumHeight_sub_le_of_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s s' : ℝ}
    (hs : 1 / 2 < s) (hss' : s ≤ s') (hs' : s' < 1)
    (hc : |cos (2 * π * s)| * (1 - δ) ≤ 1 - 2 * δ)
    (hc' : |cos (2 * π * s')| * (1 - δ) ≤ 1 - 2 * δ) {w : ℝ} (hw : 0 < w) :
    |stadiumHeight w s - stadiumHeight w s'| ≤
      16 / (3 * δ ^ 2) * w * (stadiumLam δ s - stadiumLam δ s') := by
  have hπ := pi_pos
  have hmem : ∀ x ∈ Icc s s',
      sin (2 * π * x) < 0 ∧ |cos (2 * π * x)| * (1 - δ) ≤ 1 - 2 * δ := by
    intro x hx
    have hsin : sin (2 * π * x) < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by nlinarith [hx.2]) (by nlinarith [hx.1])
    refine ⟨hsin, ?_⟩
    have h1 : cos (2 * π * s) ≤ cos (2 * π * x) := by
      rw [← cos_two_pi_sub (2 * π * s), ← cos_two_pi_sub (2 * π * x)]
      exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [hx.2]) (by nlinarith)
        (by nlinarith [hx.1])
    have h2 : cos (2 * π * x) ≤ cos (2 * π * s') := by
      rw [← cos_two_pi_sub (2 * π * s'), ← cos_two_pi_sub (2 * π * x)]
      exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [hx.1])
        (by nlinarith [hx.2])
    have hδ1 : 0 ≤ 1 - δ := by linarith
    rcases le_max_iff.1 (abs_le_max_abs_abs h1 h2) with h | h
    · exact (mul_le_mul_of_nonneg_right h hδ1).trans hc
    · exact (mul_le_mul_of_nonneg_right h hδ1).trans hc'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 / (3 * δ ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  rw [← hK]
  have hdH : ∀ x, HasDerivAt (stadiumHeight w) (deriv (stadiumHeight w) x) x := fun x =>
    ((contDiff_stadiumHeight w).differentiable (by simp) x).hasDerivAt
  have hdL : ∀ x, HasDerivAt (stadiumLam δ) (deriv (stadiumLam δ) x) x := fun x =>
    ((contDiff_stadiumLam δ).differentiable (by simp) x).hasDerivAt
  have key : ∀ ε : ℝ, |ε| = 1 →
      AntitoneOn (fun x => ε * stadiumHeight w x + K * w * stadiumLam δ x) (Icc s s') := by
    intro ε hε
    have hd : ∀ x, HasDerivAt (fun x => ε * stadiumHeight w x + K * w * stadiumLam δ x)
        (ε * deriv (stadiumHeight w) x + K * w * deriv (stadiumLam δ) x) x := fun x =>
      ((hdH x).const_mul ε).add ((hdL x).const_mul (K * w))
    refine antitoneOn_of_deriv_nonpos (convex_Icc s s')
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    obtain ⟨hsin, hcx⟩ := hmem x (interior_subset hx)
    have hL := deriv_stadiumLam_le_of_abs_cos_mul_le hδ hδ' hsin hcx
    have hHd := abs_deriv_stadiumHeight_le hδ hδ' hsin hcx hw
    have hHle := stadiumHeight_le hw.le x
    have hLneg : deriv (stadiumLam δ) x ≤ 0 := by
      have : 0 < 3 * π * δ / 4 := by positivity
      linarith
    rw [abs_of_nonpos hLneg, ← hK] at hHd
    have h1 : ε * deriv (stadiumHeight w) x ≤ |deriv (stadiumHeight w) x| := by
      calc ε * deriv (stadiumHeight w) x ≤ |ε * deriv (stadiumHeight w) x| := le_abs_self _
        _ = |deriv (stadiumHeight w) x| := by rw [abs_mul, hε, one_mul]
    have h2 : K * stadiumHeight w x * -deriv (stadiumLam δ) x ≤
        K * w * -deriv (stadiumLam δ) x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHle hK0) (neg_nonneg.2 hLneg)
    linarith
  have hsmem : s ∈ Icc s s' := left_mem_Icc.2 hss'
  have hs'mem : s' ∈ Icc s s' := right_mem_Icc.2 hss'
  have a1 := key 1 (by simp) hsmem hs'mem hss'
  have a2 := key (-1) (by simp) hsmem hs'mem hss'
  simp only [one_mul, neg_one_mul] at a1 a2
  rw [abs_le]
  constructor <;> linarith

/-- **The return curve of the stadium over the middle of the axis.**  There is a constant `K`
such that at every parameter `s` of the return curve (`sin (2 * π * s) < 0`) whose first
coordinate lies in `[δ, 1 - δ]` the curve moves backwards, its height lies in `(0, w]` and its
slope is at most `K` times its height; and between two such parameters the height changes at
most by `K * w` times the change of the first coordinate. -/
theorem exists_stadium_return {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s, sin (2 * π * s) < 0 → stadiumLam δ s ∈ Icc δ (1 - δ) →
        deriv (stadiumLam δ) s < 0 ∧ ∀ w, 0 < w → 0 < stadiumHeight w s ∧
          stadiumHeight w s ≤ w ∧
          |deriv (stadiumHeight w) s| ≤ K * stadiumHeight w s * |deriv (stadiumLam δ) s|) ∧
      ∀ s s', sin (2 * π * s) < 0 → sin (2 * π * s') < 0 → stadiumLam δ s ∈ Icc δ (1 - δ) →
        stadiumLam δ s' ∈ Icc δ (1 - δ) → ∀ w, 0 < w →
          |stadiumHeight w s - stadiumHeight w s'| ≤
            K * w * |stadiumLam δ s - stadiumLam δ s'| := by
  have hπ := pi_pos
  refine ⟨16 / (3 * δ ^ 2), by positivity, fun s hs hl => ?_, fun s s' hs hs' hl hl' w hw => ?_⟩
  · have hc := abs_cos_mul_le_of_stadiumLam_mem hδ hδ' hs hl
    refine ⟨?_, fun w hw => ⟨stadiumHeight_pos_of_sin_neg hw hs, stadiumHeight_le hw.le s,
      abs_deriv_stadiumHeight_le hδ hδ' hs hc hw⟩⟩
    have := deriv_stadiumLam_le_of_abs_cos_mul_le hδ hδ' hs hc
    have : 0 < 3 * π * δ / 4 := by positivity
    linarith
  · have hper : ∀ x : ℝ, sin (2 * π * Int.fract x) = sin (2 * π * x) ∧
        cos (2 * π * Int.fract x) = cos (2 * π * x) := by
      intro x
      have e : 2 * π * Int.fract x = 2 * π * x - (⌊x⌋ : ℤ) * (2 * π) := by
        rw [← Int.self_sub_floor]
        ring
      rw [e]
      exact ⟨sin_sub_int_mul_two_pi _ _, cos_sub_int_mul_two_pi _ _⟩
    have hL : ∀ x, stadiumLam δ (Int.fract x) = stadiumLam δ x := fun x => by
      simp only [stadiumLam, (hper x).1, (hper x).2]
    have hH : ∀ x, stadiumHeight w (Int.fract x) = stadiumHeight w x := fun x => by
      simp only [stadiumHeight, (hper x).1]
    have hfr : ∀ x : ℝ, sin (2 * π * x) < 0 → 1 / 2 < Int.fract x := by
      intro x hx
      by_contra hle
      have hle := not_lt.1 hle
      have h0 : 0 ≤ sin (2 * π * Int.fract x) :=
        sin_nonneg_of_nonneg_of_le_pi (by have := Int.fract_nonneg x; positivity)
          (by nlinarith)
      rw [(hper x).1] at h0
      exact absurd hx (not_lt.2 h0)
    have hc := abs_cos_mul_le_of_stadiumLam_mem hδ hδ' hs hl
    have hc' := abs_cos_mul_le_of_stadiumLam_mem hδ hδ' hs' hl'
    rw [← (hper s).2] at hc
    rw [← (hper s').2] at hc'
    rw [← hL s, ← hL s', ← hH s, ← hH s']
    have hKw : 0 ≤ 16 / (3 * δ ^ 2) * w := by positivity
    rcases le_total (Int.fract s) (Int.fract s') with h | h
    · exact (abs_stadiumHeight_sub_le_of_le hδ hδ' (hfr s hs) h (Int.fract_lt_one s') hc hc'
        hw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hKw)
    · rw [abs_sub_comm, abs_sub_comm (stadiumLam δ (Int.fract s))]
      exact (abs_stadiumHeight_sub_le_of_le hδ hδ' (hfr s' hs') h (Int.fract_lt_one s) hc' hc
        hw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hKw)

end Real
