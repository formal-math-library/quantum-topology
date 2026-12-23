/-
The double cover of the saddle between two like parallels with two crossings.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.BraidCover
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Root
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile

/-!
# The cover of the saddle

In the coordinates of the discs turned with the two parallels, the saddle that merges them at one of
their two crossings is the double cover of a function of the time and the angle.  This function has
one zero, which is regular.

## Main definitions and results

* `StatementNotions.LikePair.saddleCover`: the function.
* `StatementNotions.LikePair.isBraidCover_saddleCover`: it describes the saddle.
* `StatementNotions.LikePair.surjective_fderiv_saddleCover`: the zero is regular.
-/

open Real
open Lasagna.GlTwo (restProfile)
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions.LikePair

/-- **The function whose double cover is the saddle**, of the time and the angle. -/
def saddleCover (s b d A : ℝ) (p : ℝ × ℝ) : ℂ :=
  (1 - restProfile p.1 * bump s b p.2 * Complex.exp ((-(2 * A * tilt b d p.2) : ℝ) * Complex.I)) /
    144

variable {s b d A t θ : ℝ}

/-- The function is smooth. -/
theorem contDiff_saddleCover (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (saddleCover s b d A) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (restProfile p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Lasagna.GlTwo.contDiff_restProfile.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (bump s b p.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_bump hs hs1).comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Complex.exp ((-(2 * A * tilt b d p.2) : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul ((contDiff_tilt b d).comp
      contDiff_snd)).neg)).mul contDiff_const).cexp
  exact (contDiff_const.sub ((h1.mul h2).mul h3)).div_const _

/-- The function has the period of the circle. -/
theorem saddleCover_add (t θ : ℝ) :
    saddleCover s b d A (t, θ + 2 * π) = saddleCover s b d A (t, θ) := by
  simp only [saddleCover, periodic_bump s b θ, periodic_tilt b d θ]

/-- The zeros of the function. -/
theorem saddleCover_eq_zero_iff (hA0 : A ≠ 0) (hA : |A| < π / 4)
    (h0 : bump s b (b - 2 * d) = 0) : saddleCover s b d A (t, θ) = 0 ↔
      restProfile t * bump s b b = 1 ∧ ∃ k : ℤ, θ = b + k * (2 * π) := by
  have hper : ∀ k : ℤ, bump s b (b + k * (2 * π)) = bump s b b := fun k =>
    (periodic_bump s b).int_mul k b
  have hper' : ∀ k : ℤ, bump s b (b - 2 * d + k * (2 * π)) = 0 := fun k =>
    ((periodic_bump s b).int_mul k _).trans h0
  have hzero : saddleCover s b d A (t, θ) = 0 ↔ ((restProfile t * bump s b θ : ℝ) : ℂ) *
      Complex.exp ((-(2 * A * tilt b d θ) : ℝ) * Complex.I) = 1 := by
    rw [saddleCover, div_eq_zero_iff, sub_eq_zero, Complex.ofReal_mul]
    norm_num [eq_comm]
  rw [hzero]
  constructor
  · intro h
    have him := congrArg Complex.im h
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, sin_neg, Complex.one_im,
      mul_neg, neg_eq_zero, mul_eq_zero] at him
    have hne : restProfile t * bump s b θ ≠ 0 := fun h' => by
      rw [h', Complex.ofReal_zero, zero_mul] at h
      exact zero_ne_one h
    have ht := (sin_mul_tilt_eq_zero_iff (mul_ne_zero two_ne_zero hA0) (abs_two_mul_lt hA)).1
      (him.resolve_left hne)
    rcases tilt_eq_zero_iff.1 ht with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨?_, k, rfl⟩
      rw [ht, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
      rw [← hper k]
      exact_mod_cast h
    · exact absurd (by rw [hper' k, mul_zero]) hne
  · rintro ⟨h, k, rfl⟩
    rw [tilt_eq_zero_iff.2 (.inl ⟨k, rfl⟩), hper, h]
    simp

/-- The time of the saddle. -/
theorem exists_saddleTime (hs : 0 < s) (hs1 : s < 1) : ∃ t₀ ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8),
    ∀ t, restProfile t * bump s b b = 1 ↔ t = t₀ := by
  have hb : 1 < bump s b b := (one_lt_bump_iff hs hs1).2 (by
    rw [gap_self]
    exact neg_neg_of_pos (by positivity))
  have hb0 : 0 < bump s b b := by linarith
  have hc := Lasagna.GlTwo.contDiff_restProfile.continuous
  have hmem : (bump s b b)⁻¹ ∈ Set.Icc (restProfile (1 / 8)) (restProfile (7 / 8)) := by
    rw [Lasagna.GlTwo.restProfile_of_le le_rfl, Lasagna.GlTwo.restProfile_of_ge le_rfl]
    exact ⟨(inv_pos.2 hb0).le, inv_le_one_of_one_le₀ hb.le⟩
  obtain ⟨t₀, ht₀, e⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn hmem
  have hpos : ∀ t, restProfile t = (bump s b b)⁻¹ → t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) := by
    intro t ht
    constructor
    · by_contra h
      rw [Lasagna.GlTwo.restProfile_of_le (not_lt.1 h)] at ht
      exact (inv_pos.2 hb0).ne ht
    · by_contra h
      rw [Lasagna.GlTwo.restProfile_of_ge (not_lt.1 h)] at ht
      exact (inv_lt_one_of_one_lt₀ hb).ne ht.symm
  have hmono : StrictMonoOn restProfile (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact Lasagna.GlTwo.deriv_restProfile_pos ht.1 ht.2
  refine ⟨t₀, hpos t₀ e, fun t => ?_⟩
  rw [mul_eq_one_iff_eq_inv₀ hb0.ne']
  refine ⟨fun h => hmono.injOn (Set.Ioo_subset_Icc_self (hpos t h)) ht₀ (h.trans e.symm), ?_⟩
  rintro rfl
  exact e

/-- The place of the merged curve in the turned coordinates, for a root in the straight ones. -/
def turnedRoot (b d A : ℝ) (ρ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -Complex.I / 12 * Complex.exp ((-(A * tilt b d θ) : ℝ) * Complex.I) * ρ θ

/-- **The function describes a saddle** that merges the two parallels. -/
theorem isBraidCover_saddleCover (hs : 0 < s) (hs1 : s < 1) (hA0 : A ≠ 0) (hA : |A| < π / 4)
    (h0 : bump s b (b - 2 * d) = 0) {ρ : ℝ → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) (hadd : ∀ θ, ρ (θ + 2 * π) = -ρ θ) :
    Knot.IsBraidCover (saddleCover s b d A) (turnedRoot b d A ρ) (1 / 8) := by
  obtain ⟨t₀, ht₀, hzero⟩ := exists_saddleTime (b := b) hs hs1
  refine ⟨(contDiff_saddleCover hs hs1).continuous, saddleCover_add, ?_, fun θ => ?_, fun θ => ?_,
    by norm_num, fun t ht θ => ?_, fun t ht θ => ?_, t₀, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩,
    b, fun t _ θ => ?_⟩
  · exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
      (contDiff_tilt b d)).neg)).mul contDiff_const).cexp).mul hρ
  · refine mul_ne_zero (mul_ne_zero (by simp) (Complex.exp_ne_zero _)) fun h => ?_
    refine cover_ne_zero hs hs1 hA0 hA h0 θ ?_
    rw [← hsq, h, zero_pow two_ne_zero]
  · simp only [turnedRoot, hadd, periodic_tilt b d θ, mul_neg]
  · rw [saddleCover, Lasagna.GlTwo.restProfile_of_le ht.2]
    simp
  · rw [saddleCover, Lasagna.GlTwo.restProfile_of_ge (by linarith [ht.1]), turnedRoot, mul_pow, hsq,
      cover]
    have e1 : Complex.exp ((-(A * tilt b d θ) : ℝ) * Complex.I) ^ 2 =
        Complex.exp ((-(2 * A * tilt b d θ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp ((-(2 * A * tilt b d θ) : ℝ) * Complex.I) *
        Complex.exp ((2 * A * tilt b d θ : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    rw [mul_pow, e1, div_pow, neg_sq, Complex.I_sq, Complex.ofReal_one, one_mul]
    linear_combination (1 / 144 : ℂ) * -e2
  · rw [saddleCover_eq_zero_iff hA0 hA h0, hzero]

/-- **The zero is regular.** -/
theorem surjective_fderiv_saddleCover (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) (hd' : d < π)
    (hA0 : A ≠ 0) (hA : |A| < π / 4) (h0 : bump s b (b - 2 * d) = 0)
    (h : saddleCover s b d A (t, θ) = 0) :
    Function.Surjective (fderiv ℝ (saddleCover s b d A) (t, θ)) := by
  obtain ⟨hP, k, hθ⟩ := (saddleCover_eq_zero_iff hA0 hA h0).1 h
  obtain ⟨t₀, ht₀, hzero⟩ := exists_saddleTime (b := b) hs hs1
  obtain rfl := (hzero t).1 hP
  have hB : bump s b θ = bump s b b := by
    rw [hθ]
    exact (periodic_bump s b).int_mul k b
  have hf : tilt b d θ = 0 := tilt_eq_zero_iff.2 (.inl ⟨k, hθ⟩)
  have hD := (((contDiff_saddleCover hs hs1 (b := b) (d := d) (A := A)).differentiable (by simp)
    (t, θ)).hasFDerivAt)
  set D := fderiv ℝ (saddleCover s b d A) (t, θ)
  have hB0 : bump s b b ≠ 0 := right_ne_zero_of_mul (hP.trans_ne one_ne_zero)
  have hP' := Lasagna.GlTwo.deriv_restProfile_pos ht₀.1 ht₀.2
  have hsin : sin (θ - b + d) = sin d := by
    rw [hθ, show b + k * (2 * π) - b + d = d + k * (2 * π) by ring, sin_add_int_mul_two_pi]
  have hsd := sin_pos_of_pos_of_lt_pi hd hd'
  -- the derivative in the time
  have h1 : D (1, 0) = ((-(deriv restProfile t * bump s b b) / 144 : ℝ) : ℂ) := by
    have e1 := hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
    have e2 : HasDerivAt (fun t => (saddleCover s b d A) (t, θ)) _ t :=
      ((((Lasagna.GlTwo.contDiff_restProfile.differentiable (by simp) t).hasDerivAt.ofReal_comp
        ).mul_const ((bump s b θ : ℝ) : ℂ)).mul_const (Complex.exp
          ((-(2 * A * tilt b d θ) : ℝ) * Complex.I))).const_sub 1 |>.div_const 144
    refine (e1.unique e2).trans ?_
    rw [hf, hB]
    push_cast
    simp
  -- the derivative in the angle
  have h2 : (D (0, 1)).im = -(2 * A * sin d) / 144 := by
    have e1 := hD.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
    have hb := (((contDiff_bump hs hs1 (b := b)).differentiable (by simp) θ).hasDerivAt.ofReal_comp
      ).const_mul (restProfile t : ℂ)
    have he := (((((hasDerivAt_tilt b d θ).const_mul (2 * A)).neg).ofReal_comp).mul_const
      Complex.I).cexp
    have e2 : HasDerivAt (fun θ => (saddleCover s b d A) (t, θ)) _ θ :=
      ((hb.mul he).const_sub 1).div_const 144
    rw [e1.unique e2]
    have hPB : (restProfile t : ℂ) * bump s b b = 1 := by exact_mod_cast hP
    have e : ∀ x : ℂ, (x / 144).im = x.im / 144 := fun x => by simp
    simp only [Pi.neg_apply, hf, hB, hsin, hPB, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, one_mul, e]
    rw [← Complex.ofReal_mul, Complex.neg_im, Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.im_ofReal_mul, Complex.I_im]
    ring
  intro w
  have hA' : -(2 * A * sin d) / 144 ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero two_ne_zero hA0) hsd.ne'
    simpa using this
  have hT : -(deriv restProfile t * bump s b b) / 144 ≠ 0 := by
    have := mul_ne_zero hP'.ne' hB0
    simpa using this
  refine ⟨((w.re - w.im / (-(2 * A * sin d) / 144) * (D (0, 1)).re) /
    (-(deriv restProfile t * bump s b b) / 144), w.im / (-(2 * A * sin d) / 144)), ?_⟩
  have hlin : ∀ u v : ℝ, D (u, v) = u * D (1, 0) + v * D (0, 1) := fun u v => by
    rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [hlin, h1]
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_cancel₀ _ hT,
      Complex.re_ofReal_mul]
    ring
  · rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.im_ofReal_mul, h2,
      div_mul_cancel₀ _ hA', zero_add]

end StatementNotions.LikePair

end
