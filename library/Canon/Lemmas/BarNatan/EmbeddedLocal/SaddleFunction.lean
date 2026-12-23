/-
Surfaces in space that are monotone in two directions.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlaneImplant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet

/-!
# Saddle functions

Let a function of the point `(x + i y, t)` increase with `|x|` and decrease with `|y|`, and let its
zeros on the `t`-axis be simple.  Then its zero set is a smooth surface.  The convex combinations of
two such functions with equal signs on the axis are again of this kind, so their zero sets are
isotopic.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsSaddleFunction G`: the condition.

## Main results

* `RefinedNotions.EmbeddedLocal.isotopicIn_of_isSaddleFunction`: the isotopy.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

/-- The derivative of the glue function. -/
theorem expNegInvGlue.hasDerivAt (x : ℝ) :
    HasDerivAt expNegInvGlue ((x ^ 2)⁻¹ * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The slope of the glue function is at most `2`. -/
theorem expNegInvGlue.inv_sq_mul_le (x : ℝ) : (x ^ 2)⁻¹ * expNegInvGlue x ≤ 2 := by
  rcases le_or_gt x 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · rw [expNegInvGlue, if_neg h.not_ge, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 := Real.quadratic_le_exp_of_nonneg (inv_pos.2 h).le
    have h2 := inv_pos.2 h
    rw [inv_pow] at h1
    linarith

namespace RefinedNotions.EmbeddedLocal

/-- The function of `(x + i y, t)` increases with `|x|`, decreases with `|y|`, and has simple zeros
on the `t`-axis. -/
structure IsSaddleFunction (G : ℂ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  re_pos : ∀ q : ℂ × ℝ, q.1.re ≠ 0 → 0 < q.1.re * fderiv ℝ G q (1, 0)
  im_neg : ∀ q : ℂ × ℝ, q.1.im ≠ 0 → q.1.im * fderiv ℝ G q (Complex.I, 0) < 0
  axis : ∀ q : ℂ × ℝ, q.1 = 0 → G q = 0 → fderiv ℝ G q (0, 1) ≠ 0

/-- The zero set of such a function is regular. -/
theorem IsSaddleFunction.fderiv_ne_zero {G : ℂ × ℝ → ℝ} (h : IsSaddleFunction G) {q : ℂ × ℝ}
    (hq : G q = 0) : fderiv ℝ G q ≠ 0 := fun h0 => by
  by_cases hx : q.1.re = 0
  · by_cases hy : q.1.im = 0
    · exact h.axis q (Complex.ext hx hy) hq (by rw [h0]; rfl)
    · simpa [h0] using h.im_neg q hy
  · simpa [h0] using h.re_pos q hx

/-- Two functions with equal signs and simple common zeros cross these in the same direction. -/
theorem deriv_mul_pos {a b : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (h : ∀ r, 0 ≤ a r * b r) (ha0 : a s = 0) (hb0 : b s = 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    0 < a' * b' := by
  refine lt_of_le_of_ne ?_ (mul_ne_zero ha' hb').symm
  refine ge_of_tendsto (ha.tendsto_slope.mul hb.tendsto_slope) (.of_forall fun r => ?_)
  simp only [slope_def_field, ha0, hb0, sub_zero]
  rw [div_mul_div_comm]
  exact div_nonneg (h r) (mul_self_nonneg _)

/-- A smooth family of such functions, whose zeros do not move outside a compact set, moves the
zero set by an isotopy. -/
theorem isotopicIn_of_family {G : ℝ → ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => G p.1 p.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsSaddleFunction (G s)) {C : Set (ℂ × ℝ)} (hC : IsCompact C)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, G s q = 0 → q ∈ C ∨ ∀ r, G r q = 0) :
    IsotopicIn univ {q | G 0 q = 0} {q | G 1 q = 0} :=
  FurtherNotions.exists_isSupportedFamily_of_regular hG isOpen_univ hC (subset_univ C) hfix
    fun s hs _ _ h0 => (h s hs).fderiv_ne_zero h0

/-- **Saddle functions with equal signs** on the axis and outside a compact set have isotopic zero
sets. -/
theorem isotopicIn_of_isSaddleFunction {G₀ G₁ : ℂ × ℝ → ℝ} (h₀ : IsSaddleFunction G₀)
    (h₁ : IsSaddleFunction G₁) {C : Set (ℂ × ℝ)} (hC : IsCompact C)
    (h : ∀ q, q ∉ C ∨ q.1 = 0 → 0 ≤ G₀ q * G₁ q ∧ (G₀ q = 0 ↔ G₁ q = 0)) :
    IsotopicIn univ {q | G₀ q = 0} {q | G₁ q = 0} := by
  -- a convex combination of numbers of one sign vanishes only if both vanish
  have comb : ∀ {s a b : ℝ}, s ∈ Icc (0 : ℝ) 1 → 0 < a * b → (1 - s) * a + s * b ≠ 0 := by
    rintro s a b ⟨h0, h1⟩ hab h
    have h2 : (1 - s) * a ^ 2 + s * (a * b) = 0 := by linear_combination a * h
    have ha : 0 < a ^ 2 := by
      have : a ≠ 0 := fun ha => by simp [ha] at hab
      positivity
    rcases h0.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_pos h0 hab, mul_nonneg (sub_nonneg.2 h1) ha.le]
  have both : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ q, q ∉ C ∨ q.1 = 0 →
      (1 - s) * G₀ q + s * G₁ q = 0 → G₀ q = 0 ∧ G₁ q = 0 := fun hs q hq h2 => by
    by_contra hne
    have h3 : G₀ q ≠ 0 := fun h4 => hne ⟨h4, (h q hq).2.1 h4⟩
    have h4 : G₁ q ≠ 0 := fun h5 => h3 ((h q hq).2.2 h5)
    exact comb hs ((h q hq).1.lt_of_ne (mul_ne_zero h3 h4).symm) h2
  have d₀ := h₀.contDiff.differentiable (by simp)
  have d₁ := h₁.contDiff.differentiable (by simp)
  have hd : ∀ (s : ℝ) (q v : ℂ × ℝ), fderiv ℝ (fun q => (1 - s) * G₀ q + s * G₁ q) q v =
      (1 - s) * fderiv ℝ G₀ q v + s * fderiv ℝ G₁ q v := fun s q v => by
    rw [fderiv_fun_add ((d₀ q).const_mul _) ((d₁ q).const_mul _), fderiv_const_mul (d₀ q),
      fderiv_const_mul (d₁ q)]
    rfl
  have key := isotopicIn_of_family (G := fun s q => (1 - s) * G₀ q + s * G₁ q)
    (((contDiff_const.sub contDiff_fst).mul (h₀.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul (h₁.contDiff.comp contDiff_snd))) (fun s hs => ?_) hC fun s hs q hq => ?_
  · simpa using key
  · refine ⟨(contDiff_const.mul h₀.contDiff).add (contDiff_const.mul h₁.contDiff), fun q hq => ?_,
      fun q hq => ?_, fun q hq h0 => ?_⟩
    · rw [hd]
      have h2 := h₀.re_pos q hq
      have h3 := h₁.re_pos q hq
      rcases hs.1.eq_or_lt with rfl | h4
      · simpa using h2
      · nlinarith [mul_pos h4 h3, mul_nonneg (sub_nonneg.2 hs.2) h2.le]
    · rw [hd]
      have h2 := h₀.im_neg q hq
      have h3 := h₁.im_neg q hq
      rcases hs.1.eq_or_lt with rfl | h4
      · simpa using h2
      · nlinarith [mul_neg_of_pos_of_neg h4 h3, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h2.le]
    · obtain ⟨h2, h3⟩ := both hs q (Or.inr hq) h0
      rw [hd]
      refine comb hs ?_
      have line : ∀ {G : ℂ × ℝ → ℝ}, Differentiable ℝ G →
          HasDerivAt (fun r => G (0, r)) (fderiv ℝ G q (0, 1)) q.2 := fun dG => by
        have h4 : HasDerivAt (fun r : ℝ => ((0 : ℂ), r)) ((0 : ℂ), (1 : ℝ)) q.2 :=
          (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
        have h5 : ((0 : ℂ), q.2) = q := Prod.ext hq.symm rfl
        exact HasFDerivAt.comp_hasDerivAt q.2 (h5.symm ▸ (dG q).hasFDerivAt) h4
      have h5 : ((0 : ℂ), q.2) = q := Prod.ext hq.symm rfl
      exact deriv_mul_pos (line d₀) (line d₁) (fun r => (h (0, r) (Or.inr rfl)).1) (by rwa [h5])
        (by rwa [h5]) (h₀.axis q hq h2) (h₁.axis q hq h3)
  · by_cases hqC : q ∈ C
    · exact Or.inl hqC
    · obtain ⟨h2, h3⟩ := both hs q (Or.inl hqC) hq
      exact Or.inr fun r => by simp [h2, h3]

end RefinedNotions.EmbeddedLocal
