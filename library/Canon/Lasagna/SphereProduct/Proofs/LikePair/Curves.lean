/-
A pair of like parallels with two crossings, merged, and the edge of the thin disc between them.
-/
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Root
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Strings

/-!
# Three families of curves beside a core

About the place `7/12` of one of several solid tori there run two parallels that cross each other in
the projection at the angles `b` and `b - 2 d` (`crossed`), the closed curve into which a saddle at
`b` joins them (`merged`), and the edge of the disc that lies between them except close to `b`
(`thin`).

## Main definitions

* `StatementNotions.LikePair.crossed`, `StatementNotions.LikePair.merged`,
  `StatementNotions.LikePair.thin`: the curves.

## Main results

* `StatementNotions.LikePair.isApart_crossed`, `StatementNotions.LikePair.isApart_merged`,
  `StatementNotions.LikePair.isApart_thin`: they are in general position at every angle.
-/

open Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {s b d A θ : ℝ}

/-- The direction from the middle to the first of two parallels. -/
def slant (b d A θ : ℝ) : ℂ := Complex.I * Complex.exp ((A * tilt b d θ : ℝ) * Complex.I)

theorem slant_re (b d A θ : ℝ) : (slant b d A θ).re = -sin (A * tilt b d θ) := by
  rw [slant, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]

theorem slant_ne_zero (b d A θ : ℝ) : slant b d A θ ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

theorem contDiff_slant (b d A : ℝ) : ContDiff ℝ ∞ (slant b d A) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_tilt b d))).mul contDiff_const).cexp

theorem periodic_slant (b d A : ℝ) : Function.Periodic (slant b d A) (2 * π) := fun θ => by
  simp only [slant, periodic_tilt b d θ]

/-- The sign of one of two parallels. -/
def side (e : Bool) : ℝ := bif e then 1 else -1

/-- Two parallels about the place `7/12` with two crossings. -/
def crossed (j : Fin m) (b d A : ℝ) : Strings m Bool where
  comp _ := j
  param _ t := t
  place e t := 7 / 12 + (side e / 12 : ℝ) * slant b d A t
  wraps _ := 1
  contDiff_param _ := contDiff_id
  contDiff_place _ := contDiff_const.add (contDiff_const.mul (contDiff_slant b d A))
  param_add _ _ := by rw [Int.cast_one, one_mul]
  periodic_place _ t := by simp only [periodic_slant b d A t]

/-- The closed curve with the places `7/12 + ρ / 12` that runs twice along the core. -/
def merged (j : Fin m) (ρ : ℝ → ℂ) (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ) :
    Strings m Unit where
  comp _ := j
  param _ t := 2 * t
  place _ t := 7 / 12 + ρ (2 * t) / 12
  wraps _ := 2
  contDiff_param _ := contDiff_const.mul contDiff_id
  contDiff_place _ := contDiff_const.add ((hρ.comp (contDiff_const.mul contDiff_id)).div_const _)
  param_add _ _ := by push_cast; ring
  periodic_place _ t := by
    simp only [show 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π by ring, hper, neg_neg]

/-- The edge of the thin disc. -/
def thin (j : Fin m) (b d A : ℝ) (hs : 0 < s) (hs1 : s < 1) : Strings m Unit where
  comp _ := j
  param _ := bend s b
  place _ t := 7 / 12 + (reach s t / 12 : ℝ) * slant b d A (bend s b t)
  wraps _ := 0
  contDiff_param _ := contDiff_bend hs b
  contDiff_place _ := contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_reach hs hs1).div_const 12)).mul ((contDiff_slant b d A).comp (contDiff_bend hs b)))
  param_add _ t := by rw [periodic_bend s b t, Int.cast_zero, zero_mul, add_zero]
  periodic_place _ t := by simp only [periodic_bend s b t, periodic_reach s t]

/-! ### The crossed parallels -/

theorem side_mul_self (e : Bool) : side e * side e = 1 := by cases e <;> simp [side]

theorem side_injective : Function.Injective side := by
  rintro (_ | _) (_ | _) h <;> first | rfl | (norm_num [side] at h)

theorem across_crossed (j : Fin m) (b d A : ℝ) (e : Bool) (t : ℝ) :
    (crossed j b d A).across e t = 7 / 12 - side e / 12 * sin (A * tilt b d t) := by
  show (7 / 12 + ((side e / 12 : ℝ) : ℂ) * slant b d A t).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, slant_re]
  norm_num
  ring

theorem hasDerivAt_sin_tilt (b d A θ : ℝ) : HasDerivAt (fun θ => sin (A * tilt b d θ))
    (cos (A * tilt b d θ) * (A * -sin (θ - b + d))) θ :=
  ((hasDerivAt_tilt b d θ).const_mul A).sin

theorem hasDerivAt_across_crossed (j : Fin m) (b d A : ℝ) (e : Bool) (t : ℝ) :
    HasDerivAt ((crossed j b d A).across e)
      (-(side e / 12 * (cos (A * tilt b d t) * (A * -sin (t - b + d))))) t := by
  rw [show (crossed j b d A).across e = _ from funext (across_crossed j b d A e)]
  exact ((hasDerivAt_sin_tilt b d A t).const_mul _).const_sub _

/-- The two parallels lie over each other only at zeros of the first function. -/
theorem tilt_eq_zero_of_crossed {j : Fin m} (hA0 : A ≠ 0) (hA : |A| < π / 4) {e e' : Bool} {s t : ℝ}
    (h : (crossed j b d A).SamePass e e' s t)
    (he : (crossed j b d A).across e s = (crossed j b d A).across e' t)
    (hne : ¬ Strings.SamePoint e e' s t) : side e ≠ side e' ∧ tilt b d s = 0 ∧ tilt b d t = 0 := by
  obtain ⟨-, k, hk⟩ := h
  change s - t = _ at hk
  have hee : side e ≠ side e' := side_injective.ne fun h => hne ⟨h, k, hk⟩
  obtain rfl : s = t + k * (2 * π) := by linarith
  rw [across_crossed, across_crossed, (periodic_tilt b d).int_mul k t] at he
  have h1 : (side e - side e') * sin (A * tilt b d t) = 0 := by linarith
  have h2 := (sin_mul_tilt_eq_zero_iff hA0 (by linarith [pi_pos])).1
    ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hee))
  exact ⟨hee, ((periodic_tilt b d).int_mul k t).trans h2, h2⟩

theorem isApart_crossed (j : Fin m) (hd : 0 < d) (hd' : d < π) (hA0 : A ≠ 0) (hA : |A| < π / 4) :
    (crossed j b d A).IsApart where
  immersed e t h0 := absurd ((deriv_id t).symm.trans h0) one_ne_zero
  injective := by
    rintro e e' s t ⟨-, k, hk⟩ he
    change s - t = _ at hk
    obtain rfl : s = t + k * (2 * π) := by linarith
    change 7 / 12 + ((side e / 12 : ℝ) : ℂ) * slant b d A _ = 7 / 12 + _ * slant b d A t at he
    rw [(periodic_slant b d A).int_mul k t] at he
    have h := Complex.ofReal_injective (mul_right_cancel₀ (slant_ne_zero b d A t)
      (add_left_cancel he))
    exact ⟨side_injective (by linarith), k, hk⟩
  transverse := by
    rintro e e' s t h he hne
    obtain ⟨hee, h1, h2⟩ := tilt_eq_zero_of_crossed hA0 hA h he hne
    obtain ⟨-, k, hk⟩ := h
    change s - t = _ at hk
    rw [(hasDerivAt_across_crossed j b d A e s).deriv,
      (hasDerivAt_across_crossed j b d A e' t).deriv,
      show deriv ((crossed j b d A).param e') t = 1 from deriv_id t,
      show deriv ((crossed j b d A).param e) s = 1 from deriv_id s, h1, h2, mul_zero, cos_zero,
      show s - b + d = t - b + d + k * (2 * π) by linarith, sin_add_int_mul_two_pi]
    intro h3
    have h4 : (side e - side e') * (A * sin (t - b + d)) = 0 := by linarith
    exact mul_ne_zero (sub_ne_zero.2 hee) (mul_ne_zero hA0 (sin_ne_zero_of_tilt hd hd' h2)) h4
  triple := by
    rintro e e' e'' s t u ⟨-, k, hk⟩ ⟨-, l, hl⟩ - -
    change s - t = _ at hk
    change t - u = _ at hl
    have h : e = e' ∨ e' = e'' ∨ e = e'' := by revert e e' e''; decide
    rcases h with h | h | h
    exacts [.inl ⟨h, k, hk⟩, .inr (.inl ⟨h, l, hl⟩),
      .inr (.inr ⟨h, k + l, by push_cast; linarith⟩)]

/-! ### The merged curve -/

section merged

variable {ρ : ℝ → ℂ} {hρ : ContDiff ℝ ∞ ρ} {hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ} {j : Fin m}

theorem hasDerivAt_across_merged (t : ℝ) :
    HasDerivAt ((merged j ρ hρ hper).across ()) ((deriv ρ (2 * t)).re / 6) t := by
  have h := ((hρ.differentiable (by simp) (2 * t)).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul 2)).div_const 12 |>.const_add (7 / 12)
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)).congr_deriv ?_
  simp
  ring

theorem deriv_param_merged (t : ℝ) : deriv ((merged j ρ hρ hper).param ()) t = 2 :=
  ((hasDerivAt_id t).const_mul 2).deriv.trans (mul_one 2)

/-- Two times at one angle are those of one point, or of points with opposite roots. -/
theorem samePoint_or_merged {s t : ℝ} (h : (merged j ρ hρ hper).SamePass () () s t) :
    Strings.SamePoint () () s t ∨ ρ (2 * s) = -ρ (2 * t) ∧ deriv ρ (2 * s) = -deriv ρ (2 * t) := by
  obtain ⟨-, k, hk⟩ := h
  change 2 * s - 2 * t = _ at hk
  obtain ⟨l, rfl | rfl⟩ := k.even_or_odd'
  · exact .inl ⟨rfl, l, by push_cast at hk; linarith⟩
  · have h1 : ∀ θ, ρ (θ + (2 * l + 1 : ℤ) * (2 * π)) = -ρ θ := fun θ => by
      have := (Function.Antiperiodic.int_odd_mul_antiperiodic (f := ρ) (c := 2 * π) hper l) θ
      rw [← this]
      congr 1
      push_cast
      ring
    have h2 : 2 * s = 2 * t + (2 * l + 1 : ℤ) * (2 * π) := by linarith
    refine .inr ⟨by rw [h2, h1], ?_⟩
    rw [h2, ← deriv_comp_add_const, show (fun x => ρ (x + (2 * l + 1 : ℤ) * (2 * π))) = -ρ from
      funext h1, deriv.neg]

/-- The merged curve lies over itself only where the root is imaginary. -/
theorem re_eq_zero_of_merged {s t : ℝ} (h : (merged j ρ hρ hper).SamePass () () s t)
    (he : (merged j ρ hρ hper).across () s = (merged j ρ hρ hper).across () t)
    (hne : ¬ Strings.SamePoint () () s t) : (ρ (2 * s)).re = 0 ∧ (ρ (2 * t)).re = 0 := by
  obtain ⟨h1, -⟩ := (samePoint_or_merged h).resolve_left hne
  change (7 / 12 + ρ (2 * s) / 12).re = (7 / 12 + ρ (2 * t) / 12).re at he
  rw [h1] at he ⊢
  simp at he ⊢
  linarith

theorem isApart_merged (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) (hd' : d < π) (hA0 : A ≠ 0)
    (hA : |A| < π / 4) (h0 : bump s b (b - 2 * d) = 0) (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) :
    (merged j ρ hρ hper).IsApart where
  immersed _ t h := absurd ((deriv_param_merged t).symm.trans h) two_ne_zero
  injective := by
    rintro ⟨⟩ ⟨⟩ s' t h he
    refine (samePoint_or_merged h).resolve_right fun ⟨h1, _⟩ => ?_
    change 7 / 12 + ρ (2 * s') / 12 = 7 / 12 + ρ (2 * t) / 12 at he
    have h2 : ρ (2 * t) = 0 := by linear_combination h1 / 2 - 6 * he
    refine cover_ne_zero hs hs1 hA0 hA h0 (2 * t) ?_
    rw [← hsq, h2, zero_pow two_ne_zero]
  transverse := by
    rintro ⟨⟩ ⟨⟩ s' t h he hne
    obtain ⟨-, h2⟩ := (samePoint_or_merged h).resolve_left hne
    obtain ⟨-, h3⟩ := re_eq_zero_of_merged h he hne
    rw [(hasDerivAt_across_merged s').deriv, (hasDerivAt_across_merged t).deriv,
      deriv_param_merged, deriv_param_merged, h2, Complex.neg_re]
    have := deriv_root_re_ne_zero hs hs1 hd hd' hA0 hA h0 hρ hsq h3
    exact fun h4 => this (by linarith)
  triple := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ s' t u h h' - -
    by_contra hc
    push Not at hc
    obtain ⟨h1, -⟩ := (samePoint_or_merged h).resolve_left hc.1
    obtain ⟨h2, -⟩ := (samePoint_or_merged h').resolve_left hc.2.1
    obtain ⟨-, k, hk⟩ := h
    obtain ⟨-, l, hl⟩ := h'
    obtain ⟨h3, -⟩ := (samePoint_or_merged (hρ := hρ) (hper := hper) (j := j) (s := s') (t := u)
      ⟨rfl, k + l, by push_cast; linarith⟩).resolve_left hc.2.2
    refine cover_ne_zero hs hs1 hA0 hA h0 (2 * u) ?_
    rw [← hsq, show ρ (2 * u) = 0 by linear_combination (h2 + h3 - h1) / 2, zero_pow two_ne_zero]

end merged

/-! ### The edge of the thin disc -/

section thin

variable {hs : 0 < s} {hs1 : s < 1} {j : Fin m}

theorem across_thin (t : ℝ) : (thin j b d A hs hs1).across () t =
    7 / 12 - reach s t / 12 * sin (A * tilt b d (bend s b t)) := by
  show (7 / 12 + ((reach s t / 12 : ℝ) : ℂ) * slant b d A (bend s b t)).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, slant_re]
  norm_num
  ring

theorem hasDerivAt_across_thin (t : ℝ) : HasDerivAt ((thin j b d A hs hs1).across ())
    (-(deriv (reach s) t / 12 * sin (A * tilt b d (bend s b t)) +
      reach s t / 12 * (cos (A * tilt b d (bend s b t)) * (A * -sin (bend s b t - b + d)) *
        deriv (bend s b) t))) t := by
  rw [show (thin j b d A hs hs1).across () = _ from funext across_thin]
  have h := ((contDiff_bend hs b).differentiable (by simp) t).hasDerivAt
  exact ((((contDiff_reach hs hs1).differentiable (by simp) t).hasDerivAt.div_const 12).mul
    ((hasDerivAt_sin_tilt b d A _).comp t h)).const_sub _

/-- Two times at one angle are those of one point or of two opposite points. -/
theorem samePoint_or_thin {t u : ℝ} (h : (thin j b d A hs hs1).SamePass () () t u) :
    bend s b t = bend s b u ∧ (Strings.SamePoint () () t u ∨ ∃ k : ℤ, t = -u + k * (2 * π)) := by
  obtain ⟨-, k, hk⟩ := h
  change bend s b t - bend s b u = _ at hk
  have h1 := bend_mem hs b t
  have h2 := bend_mem hs b u
  have h3 : (-1 : ℝ) < k := by nlinarith [h1.1, h2.2, pi_pos]
  have h4 : (k : ℝ) < 1 := by nlinarith [h1.2, h2.1, pi_pos]
  have h5 : -1 < k := by exact_mod_cast h3
  have h6 : k < 1 := by exact_mod_cast h4
  obtain rfl : k = 0 := by omega
  rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
  refine ⟨hk, ?_⟩
  obtain ⟨l, h | h⟩ := cos_eq_cos_iff.1 ((bend_eq_iff hs).1 hk)
  · exact .inl ⟨rfl, -l, by push_cast; linarith⟩
  · exact .inr ⟨l, by linarith⟩

/-- The edge crosses itself at the second crossing alone. -/
theorem tilt_bend_ne_zero (hs : 0 < s) (hs1 : s < 1) (h0 : bump s b (b - 2 * d) = 0) {t : ℝ}
    (ht : sin t = 0) : tilt b d (bend s b t) ≠ 0 := fun h => by
  have h1 := reach_sq hs hs1 b t
  rw [(reach_eq_zero_iff hs hs1).2 ht] at h1
  rcases tilt_eq_zero_iff.1 h with ⟨k, hk⟩ | ⟨k, hk⟩
  · have := (one_lt_bump_iff hs hs1 (b := b) (θ := b)).2 (by rw [gap_self]; nlinarith)
    rw [hk, (periodic_bump s b).int_mul k] at h1
    linarith
  · rw [hk, (periodic_bump s b).int_mul k, h0] at h1
    norm_num at h1

/-- Opposite points with distance zero from the middle are one. -/
theorem samePoint_of_sin_eq_zero {t u : ℝ} {k : ℤ} (h : t = -u + k * (2 * π)) (ht : sin t = 0) :
    Strings.SamePoint () () t u := by
  obtain ⟨l, hl⟩ := sin_eq_zero_iff.1 ht
  exact ⟨rfl, l - k, by push_cast; linarith⟩

/-- The edge of the thin disc lies over itself only in opposite points at a zero of the first
function. -/
theorem tilt_eq_zero_of_thin (hA0 : A ≠ 0) (hA : |A| < π / 4) {t u : ℝ}
    (h : (thin j b d A hs hs1).SamePass () () t u)
    (he : (thin j b d A hs hs1).across () t = (thin j b d A hs hs1).across () u)
    (hne : ¬ Strings.SamePoint () () t u) : sin t = -sin u ∧ reach s t = -reach s u ∧ sin t ≠ 0 ∧
      bend s b t = bend s b u ∧ tilt b d (bend s b t) = 0 := by
  obtain ⟨h1, h2⟩ := samePoint_or_thin h
  obtain ⟨k, hk⟩ := h2.resolve_left hne
  have h3 : reach s t = -reach s u := by rw [hk, (periodic_reach s).int_mul, reach_neg]
  have h4 : sin t ≠ 0 := fun h => hne (samePoint_of_sin_eq_zero hk h)
  rw [across_thin, across_thin, ← h1] at he
  refine ⟨by rw [hk, sin_add_int_mul_two_pi, sin_neg], h3, h4, h1,
    (sin_mul_tilt_eq_zero_iff hA0 (by linarith [pi_pos])).1 ((mul_eq_zero.1
      (?_ : reach s t * _ = 0)).resolve_left ((reach_eq_zero_iff hs hs1).not.2 h4))⟩
  linear_combination -6 * he + sin (A * tilt b d (bend s b t)) / 2 * h3

theorem isApart_thin (hd : 0 < d) (hd' : d < π) (hA0 : A ≠ 0) (hA : |A| < π / 4)
    (h0 : bump s b (b - 2 * d) = 0) : (thin j b d A hs hs1).IsApart where
  immersed := by
    rintro ⟨⟩ t h
    have h1 : sin t = 0 := by
      have h2 := (hasDerivAt_bend hs b t).deriv.symm.trans h
      have h3 : √(s ^ 2 + sin t ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      simpa [h3] using h2
    rw [(hasDerivAt_across_thin t).deriv, (reach_eq_zero_iff hs hs1).2 h1, zero_div, zero_mul,
      add_zero, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero (deriv_reach_ne_zero hs hs1 h1) (by norm_num))
      ((sin_mul_tilt_eq_zero_iff hA0 (by linarith [pi_pos])).not.2 (tilt_bend_ne_zero hs hs1 h0 h1))
  injective := by
    rintro ⟨⟩ ⟨⟩ t u h he
    obtain ⟨h1, h2 | ⟨k, hk⟩⟩ := samePoint_or_thin h
    · exact h2
    have h3 : reach s t = -reach s u := by rw [hk, (periodic_reach s).int_mul, reach_neg]
    change 7 / 12 + ((reach s t / 12 : ℝ) : ℂ) * slant b d A (bend s b t) =
      7 / 12 + ((reach s u / 12 : ℝ) : ℂ) * slant b d A (bend s b u) at he
    rw [← h1] at he
    have h4 := Complex.ofReal_injective (mul_right_cancel₀ (slant_ne_zero b d A _)
      (add_left_cancel he))
    exact samePoint_of_sin_eq_zero hk ((reach_eq_zero_iff hs hs1).1 (by linarith))
  transverse := by
    rintro ⟨⟩ ⟨⟩ t u h he hne
    obtain ⟨h2, h3, h4, h1, h6⟩ := tilt_eq_zero_of_thin hA0 hA h he hne
    have h7 : deriv (bend s b) u = -deriv (bend s b) t := by
      rw [(hasDerivAt_bend hs b u).deriv, (hasDerivAt_bend hs b t).deriv, h2, neg_sq]
      ring
    have h8 : deriv (bend s b) t ≠ 0 := by
      rw [(hasDerivAt_bend hs b t).deriv]
      have : √(s ^ 2 + sin t ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      positivity
    show _ * deriv (bend s b) u ≠ _ * deriv (bend s b) t
    rw [(hasDerivAt_across_thin t).deriv, (hasDerivAt_across_thin u).deriv, ← h1, h6, h7, mul_zero,
      sin_zero, cos_zero]
    have h9 := mul_ne_zero (mul_ne_zero ((reach_eq_zero_iff hs hs1).not.2 h4)
      (mul_ne_zero hA0 (sin_ne_zero_of_tilt hd hd' h6))) (pow_ne_zero 2 h8)
    intro h
    refine h9 ?_
    linear_combination -6 * h + (A * sin (bend s b t - b + d) * deriv (bend s b) t ^ 2) / 2 * h3
  triple := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ t u v h h' - -
    obtain ⟨-, h1 | ⟨k, hk⟩⟩ := samePoint_or_thin h
    · exact .inl h1
    obtain ⟨-, h1 | ⟨l, hl⟩⟩ := samePoint_or_thin h'
    · exact .inr (.inl h1)
    exact .inr (.inr ⟨rfl, k - l, by push_cast; linarith⟩)

end thin

end StatementNotions.LikePair

end
