import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.Lemmas.CobordismLow.FlatFunction

/-!
# The sweep of a labelled function of one variable

To a function `f` of one variable two flat terms are added to the left of a point `c`, at the
distance `x = c - s`: the first, `M * w * expNegInvGlue x`, has the sign of a number `w` which
follows the label at `c`; the second, `T * expNegInvGlue (x - 2 * δ / 3)`, is large and positive
from the distance `δ` on.  The label is that at `c`, raised by a linear term from the distance
`δ / 2` on.  The function becomes valid to the left of `c` as soon as one of four sign conditions
on `f`, its derivatives and `w` holds in the window of length `δ`, whatever it is further left.

## Main results

* `CobordismLow.DimensionTwo.isGoodJet_window`: the sign lemma.
* `CobordismLow.DimensionTwo.isValidAt_sweep`: the swept function is valid.
* `CobordismLow.DimensionTwo.lt_sweepTerm`: far from the position the second term dominates.
-/

open Set Filter Real
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The flat terms added by the sweep at the distance `x` to the left of its position. -/
def sweepTerm (δ M T w x : ℝ) : ℝ :=
  M * w * expNegInvGlue x + T * expNegInvGlue (x - 2 * δ / 3)

/-- The label of the sweep at the distance `x`: the value `g₀` raised from the distance `δ / 2`
on. -/
def sweepLabel (δ L g₀ x : ℝ) : ℝ :=
  g₀ + L * max (x - δ / 2) 0

variable {x y u k f₀ f₁ f₂ e q η B δ : ℝ}

/-- In a short window the weight `(1 - 2 * x) / x ^ 2` is large. -/
theorem window_weight (hx : 0 < x) (hxδ : x < δ) (hδ : δ ≤ 1 / 4) (hη : 0 < η)
    (hηB : 4 * B * δ ^ 2 < η) (hkx : k * x ^ 2 = 1 - 2 * x) :
    0 < k ∧ 8 ≤ k ∧ 2 * B < η * k ∧ ∀ {t}, η ≤ t * x ^ 2 → 4 * B < t := by
  have hx2 : x ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hxδ hx.le two_ne_zero
  have hxp : 0 < x ^ 2 := pow_pos hx 2
  have hk₀ : 0 < k := pos_of_mul_pos_left (show 0 < k * x ^ 2 by linarith) hxp.le
  have h : k * x ^ 2 ≤ k * δ ^ 2 := mul_le_mul_of_nonneg_left hx2.le hk₀.le
  refine ⟨hk₀, ?_, ?_, fun {t} ht => ?_⟩
  · have : x ^ 2 ≤ 1 / 16 := by nlinarith
    have : k * x ^ 2 ≤ k * (1 / 16) := mul_le_mul_of_nonneg_left this hk₀.le
    linarith
  · have h' : 2 * B * δ ^ 2 < η * k * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h hη.le
      nlinarith
    exact lt_of_mul_lt_mul_right h' (sq_nonneg δ)
  · have ht₀ : 0 < t := pos_of_mul_pos_left (hη.trans_le ht) hxp.le
    have : t * x ^ 2 ≤ t * δ ^ 2 := mul_le_mul_of_nonneg_left hx2.le ht₀.le
    exact lt_of_mul_lt_mul_right (show 4 * B * δ ^ 2 < t * δ ^ 2 by linarith) (sq_nonneg δ)

/-- The sign lemma where only the first flat term is present. -/
theorem isGoodJet_window_left (hxp : 0 < x ^ 2) (hk₀ : 0 < k) (hkη : 2 * B < η * k)
    (hbig : ∀ {t}, η ≤ t * x ^ 2 → 4 * B < t) (hη : 0 < η) (hB₀ : |f₀| ≤ B) (hB₁ : |f₁| ≤ B)
    (hB₂ : |f₂| ≤ B) (he : u < 0 → 0 < e)
    (hcase : η ≤ |f₀| ∨ η ≤ f₁ ∨ (u < 0 ∧ (f₁ ≤ -η ∨ η ≤ f₂)) ∨
      (0 < u ∧ (B < u * x ^ 2 ∨ e < 0) ∧ (f₁ ≤ -η ∨ f₂ ≤ -η))) :
    IsGoodJet (f₀ - u * x ^ 2) (f₁ + u) (f₂ - u * k) e := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hB₀
  rw [abs_le] at hB₀ hB₁ hB₂
  by_cases h0 : f₀ - u * x ^ 2 = 0
  swap; · exact .inl h0
  rcases lt_trichotomy 0 (f₁ + u) with h1 | h1 | h1
  · exact .inr (.inl h1)
  · refine .inr (.inr (.inr ?_))
    rcases hcase with hc | hc | ⟨hu, hc⟩ | ⟨hu, hl, hc⟩
    · rcases le_abs.1 hc with hc | hc
      · linarith [hbig (t := u) (by linarith)]
      · linarith [hbig (t := -u) (by linarith)]
    · refine mul_pos (he (by linarith)) ?_
      linarith [mul_le_mul_of_nonneg_right (show u ≤ -η by linarith) hk₀.le]
    · refine mul_pos (he hu) ?_
      rcases hc with hc | hc
      · linarith
      · linarith [mul_neg_of_neg_of_pos hu hk₀]
    · refine mul_pos_of_neg_of_neg (hl.resolve_left fun h => by linarith) ?_
      rcases hc with hc | hc
      · linarith [mul_le_mul_of_nonneg_right (show η ≤ u by linarith) hk₀.le]
      · linarith [mul_pos hu hk₀]
  · refine .inr (.inr (.inl ⟨h1, ?_⟩))
    rcases lt_or_ge u 0 with hu | hu
    · exact (he hu).ne'
    · rcases hcase with hc | hc | ⟨hu', -⟩ | ⟨-, hl, -⟩
      · rcases le_abs.1 hc with hc | hc
        · linarith [hbig (t := u) (by linarith)]
        · linarith [mul_nonneg hu hxp.le]
      · linarith
      · linarith
      · exact (hl.resolve_left fun h => by linarith).ne

/-- The sign lemma where both flat terms are present: at a double zero the second derivative is
large. -/
theorem window_right_curvature (hy2 : 0 < y ^ 2) (hyδ : y ^ 2 ≤ δ ^ 2)
    (hy4 : 2 * y ^ 2 ≤ x ^ 2) (hxδ : x ^ 2 ≤ δ ^ 2) (hx16 : x ^ 2 ≤ 1 / 16) (hk₀ : 0 < k)
    (hk8 : 8 ≤ k) (hkη : 2 * B < η * k) (hbig : ∀ {t}, η ≤ t * x ^ 2 → 4 * B < t) (hη : 0 < η)
    (hηB : 4 * B * δ ^ 2 < η) (hB₀ : |f₀| ≤ B) (hB₁ : |f₁| ≤ B) (hB₂ : |f₂| ≤ B) (hq : 0 < q)
    (h0 : f₀ - u * x ^ 2 + q * y ^ 2 = 0) (h1 : f₁ + u - q = 0)
    (hcase : η ≤ |f₀| ∨ η ≤ f₁ ∨ (u < 0 ∧ (f₁ ≤ -η ∨ η ≤ f₂)) ∨ (0 < u ∧ B < u * x ^ 2)) :
    -f₂ < k * (f₁ + q) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hB₀
  rw [abs_le] at hB₀ hB₁ hB₂
  have hqy : 0 < q * y ^ 2 := mul_pos hq hy2
  have hkB : ∀ {t}, B < t → -f₂ < k * t := fun {t} ht => by
    have := mul_le_mul_of_nonneg_right hk8 (hB.trans ht.le)
    linarith
  rcases hcase with hc | hc | ⟨hu, hc⟩ | ⟨hu, hc⟩
  · rcases le_abs.1 hc with hc | hc
    · exact hkB (by linarith [hbig (t := u) (by linarith)])
    · exfalso
      rcases le_or_gt u 0 with hu | hu
      · have h₁ : q * y ^ 2 ≤ B * δ ^ 2 := mul_le_mul (by linarith) hyδ hy2.le hB
        have h₂ : -u * x ^ 2 ≤ B * δ ^ 2 := mul_le_mul (by linarith) hxδ (sq_nonneg x) hB
        linarith
      · have h₁ : q * y ^ 2 ≤ (B + u) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hy2.le
        have h₂ := mul_le_mul_of_nonneg_left hy4 hu.le
        have h₃ := mul_le_mul_of_nonneg_left hyδ hB
        have h₄ := mul_nonneg hu.le hy2.le
        linarith [mul_nonneg hB (sq_nonneg δ)]
  · linarith [mul_pos hk₀ hq, mul_le_mul_of_nonneg_left hc hk₀.le]
  · rcases hc with hc | hc
    · linarith
    · linarith [mul_pos hk₀ (show 0 < f₁ + q by linarith)]
  · have := mul_le_mul_of_nonneg_left hx16 hu.le
    exact hkB (by linarith)

/-- The sign lemma of the sweep.  At a distance `x` in the window, `f₀`, `f₁`, `f₂` are the
function and its derivatives, `a` and `b` the values of the two flat terms, the first negated, and
`e` is the label. -/
theorem isGoodJet_window {a b : ℝ} (hx : 0 < x) (hxδ : x < δ) (hδ : δ ≤ 1 / 4) (hη : 0 < η)
    (hηB : 4 * B * δ ^ 2 < η) (hB₀ : |f₀| ≤ B) (hB₁ : |f₁| ≤ B) (hB₂ : |f₂| ≤ B)
    (hy : y = x - 2 * δ / 3) (hb : if 0 < y then 0 < b else b = 0)
    (he : if 0 < y then 0 < e else a < 0 → 0 < e)
    (hcase : η ≤ |f₀| ∨ η ≤ f₁ ∨ (a < 0 ∧ (f₁ ≤ -η ∨ η ≤ f₂)) ∨
      (0 < a ∧ (δ / 2 < x → B < a) ∧ (x ≤ δ / 2 → e < 0) ∧ (f₁ ≤ -η ∨ f₂ ≤ -η))) :
    IsGoodJet (f₀ - a + b) (f₁ + a / x ^ 2 - b / y ^ 2)
      (f₂ - a * (1 - 2 * x) / x ^ 4 + b * (1 - 2 * y) / y ^ 4) e := by
  have hxp : 0 < x ^ 2 := pow_pos hx 2
  obtain ⟨u, rfl⟩ : ∃ u, a = u * x ^ 2 := ⟨a / x ^ 2, by field_simp⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - 2 * x) / x ^ 2 := ⟨_, rfl⟩
  have hkx : k * x ^ 2 = 1 - 2 * x := by rw [hk]; field_simp
  have hku : u * x ^ 2 * (1 - 2 * x) / x ^ 4 = u * k := by rw [hk]; field_simp
  rw [mul_div_assoc u, div_self hxp.ne', mul_one, hku]
  obtain ⟨hk₀, hk8, hkη, hbig⟩ := window_weight hx hxδ hδ hη hηB hkx
  have hneg : u * x ^ 2 < 0 → u < 0 := fun h => neg_of_mul_neg_left h hxp.le
  have hpos : 0 < u * x ^ 2 → 0 < u := fun h => pos_of_mul_pos_left h hxp.le
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [if_neg hy0.not_gt] at hb he
    simp only [hb, zero_mul, zero_div, add_zero, sub_zero]
    refine isGoodJet_window_left hxp hk₀ hkη hbig hη hB₀ hB₁ hB₂
      (fun h => he (mul_neg_of_neg_of_pos h hxp)) ?_
    refine hcase.imp_right (Or.imp_right (Or.imp (And.imp_left hneg) ?_))
    exact fun ⟨h, hM, hl, hc⟩ => ⟨hpos h,
      (lt_or_ge (δ / 2) x).elim (fun hx' => .inl (hM hx')) (fun hx' => .inr (hl hx')), hc⟩
  · rw [if_pos hy0] at hb he
    obtain ⟨q, rfl⟩ : ∃ q, b = q * y ^ 2 := ⟨b / y ^ 2, by field_simp⟩
    have hq : 0 < q := pos_of_mul_pos_left hb (sq_nonneg y)
    have hy2 : 0 < y ^ 2 := pow_pos hy0 2
    rw [mul_div_assoc q, div_self hy2.ne', mul_one]
    by_cases h0 : f₀ - u * x ^ 2 + q * y ^ 2 = 0
    swap; · exact .inl h0
    rcases lt_trichotomy 0 (f₁ + u - q) with h1 | h1 | h1
    · exact .inr (.inl h1)
    · refine .inr (.inr (.inr (mul_pos he ?_)))
      have hy3 : 3 * y ≤ x := by linarith
      have hy4 : 2 * y ^ 2 ≤ x ^ 2 := by nlinarith
      have hcurv : -f₂ < k * (f₁ + q) := by
        refine window_right_curvature hy2 (by nlinarith) hy4 (by nlinarith) (by nlinarith) hk₀ hk8
          hkη hbig hη hηB hB₀ hB₁ hB₂ hq h0 h1.symm ?_
        exact hcase.imp_right (Or.imp_right (Or.imp (And.imp_left hneg)
          fun ⟨h, hM, _, _⟩ => ⟨hpos h, hM (by linarith)⟩))
      have h₁ : 2 * k * y ^ 2 ≤ 1 - 2 * y := by
        have := mul_le_mul_of_nonneg_left hy4 hk₀.le
        linarith
      have h₂ : 2 * k * q ≤ q * y ^ 2 * (1 - 2 * y) / y ^ 4 := by
        rw [le_div_iff₀ (pow_pos hy0 4)]
        linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hq.le hy2.le)]
      rw [show u = q - f₁ by linarith]
      linarith
    · exact .inr (.inr (.inl ⟨h1, he.ne'⟩))

/-- From the distance `δ` on the second flat term dominates. -/
theorem lt_sweepTerm {x w M T : ℝ} (hδ₀ : 0 < δ) (hxδ : δ ≤ x) (hM : 0 ≤ M) (hT₀ : 0 ≤ T)
    (hw : |w| ≤ B + 1) (hT : B + M * (B + 1) < T * expNegInvGlue (δ / 3)) :
    B < sweepTerm δ M T w x := by
  have hx : 0 < x := hδ₀.trans_le hxδ
  have h₁ : T * expNegInvGlue (δ / 3) ≤ T * expNegInvGlue (x - 2 * δ / 3) :=
    mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) hT₀
  have hr₁ : expNegInvGlue x ≤ 1 := by
    rw [expNegInvGlue, if_neg hx.not_ge, Real.exp_le_one_iff, neg_nonpos]
    exact inv_nonneg.2 hx.le
  have h₂ : -(M * (B + 1)) ≤ M * w * expNegInvGlue x := by
    rw [mul_assoc, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hM
    have := mul_le_mul (le_of_abs_le ((abs_neg w).trans_le hw)) hr₁ (expNegInvGlue.nonneg x)
      ((abs_nonneg w).trans hw)
    linarith
  rw [sweepTerm]
  linarith

/-- The first two derivatives of a swept function. -/
theorem deriv_sweep {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (δ M T w c s : ℝ) :
    deriv (fun s => f s + sweepTerm δ M T w (c - s)) s =
        deriv f s - M * w * (expNegInvGlue (c - s) / (c - s) ^ 2) -
          T * (expNegInvGlue (c - s - 2 * δ / 3) / (c - s - 2 * δ / 3) ^ 2) ∧
      deriv (deriv fun s => f s + sweepTerm δ M T w (c - s)) s =
        deriv (deriv f) s + M * w * (expNegInvGlue (c - s) * (1 - 2 * (c - s)) / (c - s) ^ 4) +
          T * (expNegInvGlue (c - s - 2 * δ / 3) * (1 - 2 * (c - s - 2 * δ / 3)) /
            (c - s - 2 * δ / 3) ^ 4) := by
  have hf₁ : Differentiable ℝ f := hf.differentiable (by simp)
  have hf₂ : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hx : ∀ t, HasDerivAt (fun t => c - t) (-1 : ℝ) t := fun t => (hasDerivAt_id t).const_sub c
  have hy : ∀ t, HasDerivAt (fun t => c - t - 2 * δ / 3) (-1 : ℝ) t := fun t =>
    (hx t).sub_const _
  have h₁ : ∀ t, HasDerivAt (fun s => f s + sweepTerm δ M T w (c - s))
      (deriv f t - M * w * (expNegInvGlue (c - t) / (c - t) ^ 2) -
        T * (expNegInvGlue (c - t - 2 * δ / 3) / (c - t - 2 * δ / 3) ^ 2)) t := fun t => by
    refine ((hf₁ t).hasDerivAt.add
      ((((hasDerivAt_expNegInvGlue _).comp t (hx t)).const_mul (M * w)).add
        (((hasDerivAt_expNegInvGlue _).comp t (hy t)).const_mul T))).congr_deriv ?_
    ring
  refine ⟨(h₁ s).deriv, ?_⟩
  rw [show deriv (fun s => f s + sweepTerm δ M T w (c - s)) = _ from funext fun t => (h₁ t).deriv]
  refine (((hf₂ s).hasDerivAt.sub
    (((hasDerivAt_expNegInvGlue_div_sq _).comp s (hx s)).const_mul (M * w))).sub
    (((hasDerivAt_expNegInvGlue_div_sq _).comp s (hy s)).const_mul T)).congr_deriv ?_ |>.deriv
  ring

/-- The swept function is valid at `s` if one of the sign conditions holds there when `s` is in
the window, and the function is valid there when `s` is not left of the position `c`. -/
theorem isValidAt_sweep {f g : ℝ → ℝ} {c s w M T L : ℝ} (hf : ContDiff ℝ 2 f) (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hη : 0 < η) (hηB : 4 * B * δ ^ 2 < η) (hB₀ : |f s| ≤ B)
    (hB₁ : |deriv f s| ≤ B) (hB₂ : |deriv (deriv f) s| ≤ B) (hg : -B ≤ g c) (hw : |w| ≤ B + 1)
    (hw₀ : 0 < w → 0 < g c) (hM : B < M * η * expNegInvGlue (δ / 2))
    (hT : B + M * (B + 1) < T * expNegInvGlue (δ / 3)) (hL : B < L * (δ / 6))
    (hcase : s < c → c - δ < s → η ≤ |f s| ∨ η ≤ deriv f s ∨
      (0 < w ∧ (deriv f s ≤ -η ∨ η ≤ deriv (deriv f) s)) ∨
      (w ≤ -η ∧ g c < 0 ∧ (deriv f s ≤ -η ∨ deriv (deriv f) s ≤ -η)))
    (hvalid : c ≤ s → IsValidAt f g s) :
    IsValidAt (fun s => f s + sweepTerm δ M T w (c - s))
      (fun s => sweepLabel δ L (g (max s c)) (c - s)) s := by
  obtain ⟨e₁, e₂⟩ := deriv_sweep hf δ M T w c s
  have hB : 0 ≤ B := (abs_nonneg _).trans hB₀
  have hr : ∀ t : ℝ, 0 ≤ expNegInvGlue t := expNegInvGlue.nonneg
  have hMη : 0 < M * η := pos_of_mul_pos_left (hB.trans_lt hM) (hr _)
  have hM₀ : 0 < M := pos_of_mul_pos_left hMη hη.le
  have hT₀ : 0 < T := pos_of_mul_pos_left
    ((add_nonneg hB (mul_nonneg hM₀.le (by linarith))).trans_lt hT) (hr _)
  unfold IsValidAt
  rw [e₁, e₂]
  simp only [sweepTerm, sweepLabel]
  rcases le_or_gt c s with hcs | hcs
  · rw [expNegInvGlue.zero_of_nonpos (x := c - s) (by linarith),
      expNegInvGlue.zero_of_nonpos (x := c - s - 2 * δ / 3) (by linarith),
      max_eq_left hcs, max_eq_right (show c - s - δ / 2 ≤ 0 by linarith)]
    simpa [IsValidAt] using hvalid hcs
  set x := c - s with hxdef
  have hx : 0 < x := by linarith
  rcases le_or_gt δ x with hxδ | hxδ
  · -- the second term dominates
    refine .inl (ne_of_gt ?_)
    have := lt_sweepTerm hδ₀ hxδ hM₀.le hT₀.le hw hT
    rw [sweepTerm] at this
    linarith [(abs_le.1 hB₀).1]
  rw [max_eq_right hcs.le]
  have hrx : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx
  have key := isGoodJet_window (f₀ := f s) (f₁ := deriv f s) (f₂ := deriv (deriv f) s)
    (e := g c + L * max (x - δ / 2) 0) (y := x - 2 * δ / 3) (a := -(M * w * expNegInvGlue x))
    (b := T * expNegInvGlue (x - 2 * δ / 3)) hx hxδ hδ hη hηB hB₀ hB₁ hB₂ rfl ?_ ?_ ?_
  · convert key using 1 <;> ring
  · split_ifs with h
    · exact mul_pos hT₀ (expNegInvGlue.pos_of_pos h)
    · simp [expNegInvGlue.zero_of_nonpos (not_lt.1 h)]
  · have hL₀ : 0 < L := pos_of_mul_pos_left (hB.trans_lt hL) (by linarith)
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left
        (le_max_of_le_left (show δ / 6 ≤ x - δ / 2 by linarith) : δ / 6 ≤ max (x - δ / 2) 0) hL₀.le
      linarith
    · intro ha
      have hw' : 0 < w :=
        pos_of_mul_pos_right (pos_of_mul_pos_left (neg_lt_zero.1 ha) hrx.le) hM₀.le
      linarith [hw₀ hw', mul_nonneg hL₀.le (le_max_right (x - δ / 2) 0)]
  · refine (hcase hcs (by linarith)).imp_right (Or.imp_right (Or.imp ?_ ?_))
    · exact And.imp_left fun h => neg_lt_zero.2 (mul_pos (mul_pos hM₀ h) hrx)
    · rintro ⟨hw', hgc, hc⟩
      have hw'' : w < 0 := by linarith
      refine ⟨neg_pos.2 (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hM₀ hw'') hrx), ?_, ?_, hc⟩
      · intro hx'
        have h₁ := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hx'.le) hMη.le
        have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hM₀.le) hrx.le
        linarith
      · intro hx'
        rwa [max_eq_right (by linarith), mul_zero, add_zero]

end CobordismLow.DimensionTwo
