/-
Differences of two paths that run into the origin along rays.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.ArgChange

/-!
# Pairs of ray paths

At a puncture at east infinity every sheet runs along one ray into the origin and out along
another.  The argument of the difference of two such paths changes along the sides of a square in
the two times by amounts that are fixed by the four directions and the radii at the corners; round
the square this is a count of the signs of the differences of the directions, the linking of the
two chords.  Where one of two functions dominates the other, the same signs give the change of
the argument of their difference.

## Main results

* `BorderedFloer.Strips.Adjunction.IsRayPath.edge_fst`,
  `BorderedFloer.Strips.Adjunction.IsRayPath.edge_snd`: the sides of the square.
* `BorderedFloer.Strips.Adjunction.im_log_sub`,
  `BorderedFloer.Strips.Adjunction.im_log_sub_of_lt`: the difference of two exponentials.
-/

open Set Complex ContinuousLog
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The sign of a real number, as an integer. -/
def side (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- A positive number has side one. -/
theorem side_of_pos {x : ℝ} (h : 0 < x) : side x = 1 := if_pos h

/-- A negative number has side minus one. -/
theorem side_of_neg {x : ℝ} (h : x < 0) : side x = -1 := by
  rw [side, if_neg h.not_gt, if_pos h]

/-- Zero has side zero. -/
theorem side_zero : side 0 = 0 := by simp [side]

/-- The angle `B` is not equal to `A` and less than a turn away from it. -/
def Apart (A B : ℝ) : Prop :=
  B ≠ A ∧ |B - A| < 2 * π

/-- Angles that are apart have different directions. -/
theorem Apart.exp_ne_one {A B : ℝ} (h : Apart A B) : exp (((B - A : ℝ) : ℂ) * I) ≠ 1 := by
  rw [Ne, exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have him : B - A = n * (2 * π) := by simpa [mul_assoc] using congrArg Complex.im hn
  have hlt := h.2
  rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have h2 : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  rw [← Int.cast_abs] at h2
  have h3 : |n| < 1 := by exact_mod_cast h2
  have : n = 0 := abs_eq_zero.1 (le_antisymm (by omega) (abs_nonneg n))
  rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at him
  exact h.1 him

/-- A positive number minus a positive multiple of another direction is not negative. -/
theorem sub_mem_slitPlane {ψ r ρ : ℝ} (hψ : exp ((ψ : ℂ) * I) ≠ 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (h : r ≠ 0 ∨ ρ ≠ 0) : (r : ℂ) - ρ * exp ((ψ : ℂ) * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have him : ((r : ℂ) - ρ * exp ((ψ : ℂ) * I)).im = -(ρ * Real.sin ψ) := by
    simp [exp_ofReal_mul_I_im]
  have hre : ((r : ℂ) - ρ * exp ((ψ : ℂ) * I)).re = r - ρ * Real.cos ψ := by
    simp [exp_ofReal_mul_I_re]
  rw [him, hre]
  rcases eq_or_ne (ρ * Real.sin ψ) 0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with hρ0 | hs
    · exact Or.inl (by
        rw [hρ0]
        simpa using lt_of_le_of_ne hr (Ne.symm (h.resolve_right (by simp [hρ0]))))
    · rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
      · exact absurd (Complex.ext (by simp [exp_ofReal_mul_I_re, hc])
          (by simp [exp_ofReal_mul_I_im, hs])) hψ
      · refine Or.inl ?_
        rw [hc, mul_neg, mul_one, sub_neg_eq_add]
        rcases h with h | h
        · have := lt_of_le_of_ne hr (Ne.symm h); linarith
        · have := lt_of_le_of_ne hρ (Ne.symm h); linarith
  · exact Or.inr (neg_ne_zero.2 h0)

/-- The argument of `r exp (iA) - ρ exp (iB)` near the direction `A`. -/
def cone (A B r ρ : ℝ) : ℝ :=
  A + ((r : ℂ) - ρ * exp (((B - A : ℝ) : ℂ) * I)).arg

/-- With no second vector the argument is that of the first. -/
theorem cone_left {A B r : ℝ} (hr : 0 < r) : cone A B r 0 = A := by
  simp [cone, arg_ofReal_of_nonneg hr.le]

/-- With no first vector the argument is that of the opposite of the second. -/
theorem cone_right {A B ρ : ℝ} (hρ : 0 < ρ) (h : Apart A B) :
    cone A B 0 ρ = B - π * side (B - A) := by
  have he : (0 : ℂ) - ρ * exp (((B - A : ℝ) : ℂ) * I) =
      (ρ : ℂ) * exp (((B - A - π * side (B - A) : ℝ) : ℂ) * I) := by
    rw [show ((B - A - π * side (B - A) : ℝ) : ℂ) * I =
      ((B - A : ℝ) : ℂ) * I - (side (B - A) : ℂ) * (π * I) by push_cast; ring, exp_sub]
    rcases lt_trichotomy (B - A) 0 with hlt | heq | hgt
    · simp [side_of_neg hlt, exp_neg, exp_pi_mul_I, div_neg]
    · exact absurd (sub_eq_zero.1 heq) h.1
    · simp [side_of_pos hgt, exp_pi_mul_I, div_neg]
  rw [cone, ofReal_zero, he, arg_real_mul _ hρ, arg_exp_mul_I]
  · have h2 := abs_lt.1 h.2
    rcases lt_trichotomy (B - A) 0 with hlt | heq | hgt
    · rw [side_of_neg hlt]
      push_cast
      rw [toIocMod_eq_self _ |>.2 ⟨by linarith, by linarith [Real.pi_pos]⟩]
      ring
    · exact absurd (sub_eq_zero.1 heq) h.1
    · rw [side_of_pos hgt]
      push_cast
      rw [toIocMod_eq_self _ |>.2 ⟨by linarith [Real.pi_pos], by linarith⟩]
      ring

/-- The logarithm of `r exp (iA) - ρ exp (iB)`. -/
def coneLog (A B : ℝ) (p : ℝ × ℝ) : ℂ :=
  log ((p.1 : ℂ) - p.2 * exp (((B - A : ℝ) : ℂ) * I)) + (A : ℂ) * I

/-- The imaginary part of the logarithm is the argument. -/
theorem coneLog_im (A B : ℝ) (p : ℝ × ℝ) : (coneLog A B p).im = cone A B p.1 p.2 := by
  simp [coneLog, cone, log_im, add_comm]

/-- The pairs of radii at which the difference has no zero. -/
def radii : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)}

/-- The logarithm is continuous where the difference has no zero. -/
theorem continuousOn_coneLog {A B : ℝ} (h : Apart A B) : ContinuousOn (coneLog A B) radii :=
  fun _ hp => ((((continuous_ofReal.comp continuous_fst).sub
    ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt.clog
      (sub_mem_slitPlane h.exp_ne_one hp.1 hp.2.1 hp.2.2)).add
        continuousAt_const).continuousWithinAt

/-- The logarithm is one of the difference. -/
theorem exp_coneLog {A B : ℝ} (h : Apart A B) {p : ℝ × ℝ} (hp : p ∈ radii) :
    exp (coneLog A B p) =
      (p.1 : ℂ) * exp ((A : ℂ) * I) - p.2 * exp ((B : ℂ) * I) := by
  rw [coneLog, exp_add, exp_log (slitPlane_ne_zero
    (sub_mem_slitPlane h.exp_ne_one hp.1 hp.2.1 hp.2.2)), sub_mul, mul_assoc, ← exp_add]
  push_cast
  ring_nf

/-- A path that runs into the origin along the direction `A` and out along `C`. -/
structure IsRayPath (P : ℝ → ℂ) (a c b A C : ℝ) : Prop where
  /-- The origin is reached strictly inside the interval. -/
  inside : a < c ∧ c < b
  /-- The path is continuous. -/
  continuous : ContinuousOn P (Icc a b)
  /-- It reaches the origin only at the time `c`. -/
  eq_zero_iff : ∀ t ∈ Icc a b, P t = 0 ↔ t = c
  /-- Before, it is on the ray of direction `A`. -/
  before : ∀ t ∈ Icc a c, P t = ‖P t‖ * exp ((A : ℂ) * I)
  /-- After, it is on the ray of direction `C`. -/
  after : ∀ t ∈ Icc c b, P t = ‖P t‖ * exp ((C : ℂ) * I)

variable {P Q : ℝ → ℂ} {a c b A B C D r ρ : ℝ}

/-- The radius at the first end is positive. -/
theorem IsRayPath.norm_left (h : IsRayPath P a c b A C) : 0 < ‖P a‖ :=
  norm_pos_iff.2 fun e => h.inside.1.ne
    ((h.eq_zero_iff a (left_mem_Icc.2 (h.inside.1.trans h.inside.2).le)).1 e)

/-- The radius at the last end is positive. -/
theorem IsRayPath.norm_right (h : IsRayPath P a c b A C) : 0 < ‖P b‖ :=
  norm_pos_iff.2 fun e => h.inside.2.ne'
    ((h.eq_zero_iff b (right_mem_Icc.2 (h.inside.1.trans h.inside.2).le)).1 e)

/-- The path vanishes at the middle time. -/
theorem IsRayPath.apply_mid (h : IsRayPath P a c b A C) : P c = 0 :=
  (h.eq_zero_iff c ⟨h.inside.1.le, h.inside.2.le⟩).2 rfl

/-- **A side of the square: the first path moves.** -/
theorem IsRayPath.edge_fst (h : IsRayPath P a c b A C) (hρ : 0 < ρ) (hA : Apart A B)
    (hC : Apart C B) :
    HasArgChange (fun t => P t - ρ * exp ((B : ℂ) * I)) a b
      (cone C B ‖P b‖ ρ - cone A B ‖P a‖ ρ + π * (side (B - C) - side (B - A))) := by
  have half : ∀ {u v X : ℝ}, Apart X B → Icc u v ⊆ Icc a b →
      (∀ t ∈ Icc u v, P t = ‖P t‖ * exp ((X : ℂ) * I)) →
      HasArgChange (fun t => P t - ρ * exp ((B : ℂ) * I)) u v
        (cone X B ‖P v‖ ρ - cone X B ‖P u‖ ρ) := fun {u v X} hX hsub hray => by
    have hrad : ∀ t, ((‖P t‖, ρ) : ℝ × ℝ) ∈ radii := fun t => ⟨norm_nonneg _, hρ.le, Or.inr hρ.ne'⟩
    refine ⟨fun t => coneLog X B (‖P t‖, ρ), (continuousOn_coneLog hX).comp
      (((h.continuous.mono hsub).norm).prodMk continuousOn_const) fun t _ => hrad t,
      fun t ht => ?_, by simp only [coneLog_im]⟩
    rw [exp_coneLog hX (hrad t), ← hray t ht]
  have key := (half hA (Icc_subset_Icc le_rfl h.inside.2.le) h.before).append h.inside.1.le
    h.inside.2.le (half hC (Icc_subset_Icc h.inside.1.le le_rfl) h.after)
  rw [h.apply_mid, norm_zero, cone_right hρ hA, cone_right hρ hC] at key
  convert key using 1
  ring

/-- **A side of the square: the second path moves.** -/
theorem IsRayPath.edge_snd (h : IsRayPath Q a c b B D) (hr : 0 < r) (hB : Apart A B)
    (hD : Apart A D) :
    HasArgChange (fun t => r * exp ((A : ℂ) * I) - Q t) a b
      (cone A D r ‖Q b‖ - cone A B r ‖Q a‖) := by
  have half : ∀ {u v X : ℝ}, Apart A X → Icc u v ⊆ Icc a b →
      (∀ t ∈ Icc u v, Q t = ‖Q t‖ * exp ((X : ℂ) * I)) →
      HasArgChange (fun t => r * exp ((A : ℂ) * I) - Q t) u v
        (cone A X r ‖Q v‖ - cone A X r ‖Q u‖) := fun {u v X} hX hsub hray => by
    have hrad : ∀ t, ((r, ‖Q t‖) : ℝ × ℝ) ∈ radii := fun t => ⟨hr.le, norm_nonneg _, Or.inl hr.ne'⟩
    refine ⟨fun t => coneLog A X (r, ‖Q t‖), (continuousOn_coneLog hX).comp
      (continuousOn_const.prodMk ((h.continuous.mono hsub).norm)) fun t _ => hrad t,
      fun t ht => ?_, by simp only [coneLog_im]⟩
    rw [exp_coneLog hX (hrad t), ← hray t ht]
  have key := (half hB (Icc_subset_Icc le_rfl h.inside.2.le) h.before).append h.inside.1.le
    h.inside.2.le (half hD (Icc_subset_Icc h.inside.1.le le_rfl) h.after)
  rw [h.apply_mid, norm_zero, cone_left hr, cone_left hr] at key
  convert key using 1
  ring

/-! ### The difference of two exponentials -/

/-- Where the first exponential is not a smaller positive multiple of the second, a logarithm of
the difference has the argument of the cone. -/
theorem im_log_sub (p q : ℂ) :
    (p + log (1 - exp (q - p))).im =
      cone p.im q.im (Real.exp p.re) (Real.exp q.re) := by
  have h : ((Real.exp p.re : ℝ) : ℂ) - (Real.exp q.re : ℝ) * exp (((q.im - p.im : ℝ) : ℂ) * I) =
      ((Real.exp p.re : ℝ) : ℂ) * (1 - exp (q - p)) := by
    rw [mul_sub, mul_one, ofReal_exp, ofReal_exp, ← exp_add, ← exp_add]
    congr 2
    apply Complex.ext <;> simp
  rw [add_im, log_im, cone, h, arg_real_mul _ (Real.exp_pos _)]

/-- The logarithm of the difference where the first exponential dominates. -/
theorem exp_log_sub {p q : ℂ} (h : 1 - exp (q - p) ∈ slitPlane) :
    exp (p + log (1 - exp (q - p))) = exp p - exp q := by
  rw [exp_add, exp_log (slitPlane_ne_zero h), mul_sub, mul_one, ← exp_add, add_sub_cancel]

/-- A number less than one in modulus leaves one in the slit plane. -/
theorem one_sub_mem_slitPlane {z : ℂ} (h : ‖z‖ < 1) : 1 - z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by
    have := (re_le_norm z).trans_lt h
    simp only [sub_re, one_re]
    linarith))

/-- **The other dominance.**  Where the first exponential is smaller, the logarithm of the
difference taken from the second has the argument of the cone up to a half turn that is fixed by
the sign of the difference of the directions. -/
theorem im_log_sub_of_lt {p q : ℂ} (hlt : p.re < q.re) (h : Apart p.im q.im) :
    (q + π * I + log (1 - exp (p - q))).im =
      cone p.im q.im (Real.exp p.re) (Real.exp q.re) + π * (1 + side (q.im - p.im)) := by
  set z : ℝ → ℂ := fun t => (t : ℂ) * exp (p - q) with hz
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < 1 := fun t ht => by
    rw [hz, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_exp]
    calc t * Real.exp (p - q).re ≤ 1 * Real.exp (p - q).re :=
          mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos _).le
      _ < 1 := by rw [one_mul, Real.exp_lt_one_iff, sub_re]; linarith
  have hc1 : ContinuousOn (fun t => q + π * I + log (1 - z t)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.add ((continuous_const.sub (continuous_ofReal.mul
      continuous_const)).continuousOn.clog fun t ht => one_sub_mem_slitPlane (hsmall t ht))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t * Real.exp p.re, Real.exp q.re) ∈ radii := fun t ht =>
    ⟨mul_nonneg ht.1 (Real.exp_pos _).le, (Real.exp_pos _).le, Or.inr (Real.exp_pos _).ne'⟩
  have hc2 : ContinuousOn (fun t => coneLog p.im q.im (t * Real.exp p.re, Real.exp q.re))
      (Icc (0 : ℝ) 1) :=
    (continuousOn_coneLog h).comp (by fun_prop) hmem
  have hpolar : ∀ w : ℂ, exp w = (Real.exp w.re : ℝ) * exp ((w.im : ℂ) * I) := fun w => by
    rw [ofReal_exp, ← exp_add, re_add_im]
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc hc1 hc2 (fun t ht => by
    rw [exp_coneLog h (hmem t ht), exp_add,
      exp_log (slitPlane_ne_zero (one_sub_mem_slitPlane (hsmall t ht))), exp_add, exp_pi_mul_I,
      ofReal_mul, mul_assoc (t : ℂ), ← hpolar, ← hpolar, hz]
    have : exp q * exp (p - q) = exp p := by rw [← exp_add, add_sub_cancel]
    linear_combination (t : ℂ) * this) (left_mem_Icc.2 zero_le_one)
  have h0 := congrArg Complex.im (hn 0 (left_mem_Icc.2 zero_le_one))
  have h1 := congrArg Complex.im (hn 1 (right_mem_Icc.2 zero_le_one))
  simp only [hz, ofReal_zero, zero_mul, sub_zero, log_one, add_zero, add_im, coneLog_im,
    cone_right (Real.exp_pos _) h, ofReal_one, one_mul] at h0 h1
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h0 h1
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  linarith

end BorderedFloer.Strips.Adjunction
