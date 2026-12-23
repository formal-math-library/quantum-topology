/-
The families of coefficients behind the variations of the discs of a bigon and of a square.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelDiscs
import Canon.Lemmas.FloerAnalysis.NICE.RegularRoots
import Canon.Lemmas.FloerAnalysis.NICE.RegularTest
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# The moving points of the variations of the discs of a bigon and of a square

The moving points of such a disc, read on the strip, are the roots of monic polynomials with the
coefficients `e ζ`.  A variation `z` changes the coefficients by `de ζ z`, so it moves a root `r`
by `Λ ζ r z` times the velocity of the root along the time of the strip.  For the discs of a
bigon and of a square these rates are real at real vectors on the edges and bounded by a multiple
of `1 + exp (-π t)`, and inside the strip only the variations of the constant points leave the
coefficients unchanged.

## Main results

* `FloerAnalysis.NICE.exists_isMovingFamily_bigon`,
  `FloerAnalysis.NICE.exists_isMovingFamily_square`: the two families.
* `FloerAnalysis.NICE.exists_angle`: the angle of the variation of a constant point.
-/

open Complex Metric Set Filter Topology SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real ComplexConjugate

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {d n : ℕ}

/-- Bookkeeping for this folder: coefficients `e` on the closed strip, their change `de` and the
rates `Λ`, for variations whose constant points are the indices off `I`. -/
structure IsMovingFamily (I : Finset (Fin d)) (e : ℂ → Fin n → ℂ)
    (de : ℂ → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)) (Λ : ℂ → ℂ → (Fin d → ℂ) →L[ℂ] ℂ) : Prop where
  analyticAt : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ e ζ
  analyticAt_field : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ de ζ
  analyticAt_rate : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → ∀ r ∈ (monicPolynomial (e ζ)).roots,
    AnalyticAt ℂ (fun p : ℂ × ℂ => Λ p.1 p.2) (ζ, r)
  norm_le : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → ∀ r ∈ (monicPolynomial (e ζ)).roots, ‖r‖ ≤ 1
  norm_lt : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → ∀ r ∈ (monicPolynomial (e ζ)).roots, ‖r‖ < 1
  rate_eq : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → ∀ r ∈ (monicPolynomial (e ζ)).roots, ∀ z,
    lowerValue (de ζ z) r = Λ ζ r z * lowerValue (Complex.I • deriv e ζ) r
  rate_real : ∀ ζ : ℂ, ζ.re = 0 ∨ ζ.re = 1 → ∀ r ∈ (monicPolynomial (e ζ)).roots,
    ∀ v ∈ realVectors d, (Λ ζ r v).im = 0
  rate_le : ∃ C : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → ∀ r ∈ (monicPolynomial (e ζ)).roots,
    ‖Λ ζ r‖ ≤ C * (1 + Real.exp (-(π * ζ.im)))
  injective : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → ∀ z, de ζ z = 0 → (∀ k ∉ I, z k = 0) → z = 0

/-- An automorphism read on the strip takes the open strip into the open disc and the closed
one into the closed disc. -/
theorem norm_stripAutomorphism {a c ζ : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    (ζ.re ∈ Icc (0 : ℝ) 1 → ‖stripAutomorphism a c ζ‖ ≤ 1) ∧
      (ζ.re ∈ Ioo (0 : ℝ) 1 → ‖stripAutomorphism a c ζ‖ < 1) := by
  simp only [stripAutomorphism, norm_mul, hc, one_mul]
  exact ⟨fun h => norm_blaschke_le_one ha (norm_stripMap_le h.1 h.2),
    fun h => norm_blaschke_lt_one ha (norm_stripMap_lt h.1 h.2)⟩

/-- A coordinate of a vector has norm at most one as a linear form. -/
theorem norm_proj_le (i : Fin d) :
    ‖(ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using norm_le_pi_norm z i

/-- A linear form times an analytic vector is an analytic linear map. -/
theorem analyticAt_smulRight (f : (Fin d → ℂ) →L[ℂ] ℂ) {g : ℂ → Fin n → ℂ} {ζ : ℂ}
    (hg : AnalyticAt ℂ g ζ) :
    AnalyticAt ℂ (fun w => f.smulRight (g w)) ζ :=
  ((ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) (Fin n → ℂ) f).analyticAt _).comp hg

/-- **The family of a bigon.** -/
theorem exists_isMovingFamily_bigon (i : Fin d) {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    ∃ de Λ, IsMovingFamily {i} (fun ζ => ![-stripAutomorphism a c ζ]) de Λ := by
  set P := stripAutomorphism a c
  have hd : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
      deriv (fun ζ => ![-P ζ]) ζ = ![-deriv P ζ] := fun ζ h =>
    HasDerivAt.deriv (hasDerivAt_pi.2 fun k => by
      fin_cases k
      exact (analyticAt_stripAutomorphism ha h.1 h.2).differentiableAt.hasDerivAt.neg)
  refine ⟨fun ζ => (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).smulRight
    ![-(I * deriv P ζ)], fun _ _ => ContinuousLinearMap.proj i, ?_⟩
  refine
    { analyticAt := fun ζ h => analyticAt_pi_iff.2 fun k => by
        fin_cases k; exact (analyticAt_stripAutomorphism ha h.1 h.2).neg
      analyticAt_field := fun ζ h => analyticAt_smulRight _ (analyticAt_pi_iff.2 fun k => by
        fin_cases k
        exact (analyticAt_const.mul (analyticAt_stripAutomorphism ha h.1 h.2).deriv).neg)
      analyticAt_rate := fun _ _ _ _ => analyticAt_const
      norm_le := fun ζ h r hr => ?_
      norm_lt := fun ζ h r hr => ?_
      rate_eq := fun ζ h r hr z => ?_
      rate_real := fun ζ _ r _ v hv => hv i
      rate_le := ⟨1, fun ζ _ r _ => ?_⟩
      injective := fun ζ h z hz hk => ?_ }
  · rw [roots_monicPolynomial_one, Multiset.mem_singleton] at hr
    exact hr ▸ (norm_stripAutomorphism ha hc).1 h
  · rw [roots_monicPolynomial_one, Multiset.mem_singleton] at hr
    exact hr ▸ (norm_stripAutomorphism ha hc).2 h
  · rw [hd ζ (Ioo_subset_Icc_self h)]
    simp [lowerValue]
  · exact (norm_proj_le i).trans (by linarith [Real.exp_pos (-(π * ζ.im))])
  · funext k
    by_cases hki : k = i
    · have h0 := congrFun hz 0
      simp at h0
      rw [hki]
      exact h0.resolve_right (deriv_stripAutomorphism_ne_zero ha hc h.1.le h.2.le)
    · exact hk k (by simpa using hki)

/-- The roots of the coefficients of a pair: they are on the circle when the product is, in the
open disc when the product is, and always in the closed disc. -/
theorem Corners.norm_root (K : Corners) {p r : ℂ} (hp : ‖p‖ ≤ 1)
    (hr : r ∈ (monicPolynomial ![p, -(K.center + conj K.center * p)]).roots) :
    ‖r‖ ≤ 1 ∧ (‖p‖ = 1 → ‖r‖ = 1) ∧ (‖p‖ < 1 → ‖r‖ < 1) := by
  obtain ⟨ζ, η, h1, h2, hs, hm, he, hl⟩ := K.exists_add_mul_eq hp
  rw [← hs, ← hm, roots_monicPolynomial_two, Multiset.mem_cons, Multiset.mem_singleton] at hr
  rcases hr with rfl | rfl
  exacts [⟨h1, fun h => (he h).1, fun h => (hl h).1⟩, ⟨h2, fun h => (he h).2, fun h => (hl h).2⟩]

/-- **The family of a square**: besides moving along the strip, the pair varies by the field
`(b + conj b * p, 0)` in the coordinates (sum, product). -/
theorem exists_isMovingFamily_square (K : Corners) (i j : Fin d) {a c : ℂ}
    (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (htop : c * blaschke a Complex.I = circlePoint (K.θ₁ + K.θ₃)) :
    ∃ de Λ, IsMovingFamily {i, j}
      (fun ζ => ![stripAutomorphism a c ζ,
        -(K.center + conj K.center * stripAutomorphism a c ζ)]) de Λ := by
  set P := stripAutomorphism a c with hP
  set A := K.center with hA
  have hA1 : ‖A‖ < 1 := K.norm_center_lt_one
  obtain ⟨b, -, hb0, hbne⟩ := exists_field_vanishing (K.θ₁ + K.θ₃)
  obtain ⟨C, hC⟩ := exists_norm_slotFactor_le (a := a) (c := c) (b := b) hA1 ha hc (by rwa [htop])
  set v : ℂ → ℂ := fun ζ => I * deriv P ζ with hv
  set γ : ℂ → ℂ := fun ζ => b + conj b * P ζ with hγ
  have hPa : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ P ζ := fun ζ h =>
    analyticAt_stripAutomorphism ha h.1 h.2
  have hva : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ v ζ := fun ζ h =>
    analyticAt_const.mul (hPa ζ h).deriv
  have hγa : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ γ ζ := fun ζ h =>
    analyticAt_const.add (analyticAt_const.mul (hPa ζ h))
  have hv0 : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → v ζ ≠ 0 := fun ζ h =>
    mul_ne_zero I_ne_zero (deriv_stripAutomorphism_ne_zero ha hc h.1 h.2)
  have hAz : ∀ r : ℂ, ‖r‖ ≤ 1 → conj A * r - 1 ≠ 0 := fun r hr => by
    rw [← neg_sub]; exact neg_ne_zero.2 (one_sub_conj_mul_ne_zero hA1 hr)
  have hd : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
      deriv (fun ζ => ![P ζ, -(A + conj A * P ζ)]) ζ =
        ![deriv P ζ, -(conj A * deriv P ζ)] := fun ζ h =>
    HasDerivAt.deriv (hasDerivAt_pi.2 fun k => by
      fin_cases k
      · exact (hPa ζ h).differentiableAt.hasDerivAt
      · exact (((hPa ζ h).differentiableAt.hasDerivAt.const_mul (conj A)).const_add A).neg)
  have hr1 : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
      ∀ r ∈ (monicPolynomial ![P ζ, -(A + conj A * P ζ)]).roots, ‖r‖ ≤ 1 := fun ζ h r hr =>
    (K.norm_root ((norm_stripAutomorphism ha hc).1 h) hr).1
  refine ⟨fun ζ =>
      (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).smulRight ![v ζ, -(conj A * v ζ)] +
      (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).smulRight ![0, -γ ζ],
    fun ζ r => ContinuousLinearMap.proj i +
      slotFactor A b (P ζ) (v ζ) r • ContinuousLinearMap.proj j, ?_⟩
  refine
    { analyticAt := fun ζ h => analyticAt_pi_iff.2 fun k => by
        fin_cases k
        exacts [hPa ζ h, (analyticAt_const.add (analyticAt_const.mul (hPa ζ h))).neg]
      analyticAt_field := fun ζ h =>
        (analyticAt_smulRight _ (analyticAt_pi_iff.2 fun k => by
          fin_cases k
          exacts [hva ζ h, (analyticAt_const.mul (hva ζ h)).neg])).add
        (analyticAt_smulRight _ (analyticAt_pi_iff.2 fun k => by
          fin_cases k
          exacts [analyticAt_const, (hγa ζ h).neg]))
      analyticAt_rate := fun ζ h r hr => ?_
      norm_le := hr1
      norm_lt := fun ζ h r hr => (K.norm_root ((norm_stripAutomorphism ha hc).1
        (Ioo_subset_Icc_self h)) hr).2.2 ((norm_stripAutomorphism ha hc).2 h)
      rate_eq := fun ζ h r hr z => ?_
      rate_real := fun ζ h r hr z hz => ?_
      rate_le := ⟨1 + C, fun ζ h r hr => ?_⟩
      injective := fun ζ h z hz hk => ?_ }
  · have hne := mul_ne_zero (hv0 ζ h) (hAz r (hr1 ζ h r hr))
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => slotFactor A b (P p.1) (v p.1) p.2) (ζ, r) :=
      ((AnalyticAt.comp (g := γ) (hγa ζ h) analyticAt_fst).fun_mul analyticAt_snd).fun_div
        ((AnalyticAt.comp (g := v) (hva ζ h) analyticAt_fst).fun_mul
          ((analyticAt_const.fun_mul analyticAt_snd).fun_sub analyticAt_const)) hne
    exact analyticAt_const.fun_add (h1.fun_smul analyticAt_const)
  · have h' := Ioo_subset_Icc_self h
    rw [hd ζ h']
    have hne : deriv P ζ ≠ 0 := deriv_stripAutomorphism_ne_zero ha hc h'.1 h'.2
    have hAr := hAz r (hr1 ζ h' r hr)
    simp [lowerValue, slotFactor, hv, hγ]
    field_simp
    ring
  · have hP1 := edge_stripAutomorphism ha hc h
    have hI : ((I * deriv P ζ) / (I * P ζ)).im = 0 := by
      rw [mul_div_mul_left _ _ I_ne_zero]; exact hP1.2
    have hroot : r ^ 2 - (A + conj A * P ζ) * r + P ζ = 0 := by
      have := mem_roots_monicPolynomial_iff.1 hr
      simp [lowerValue] at this
      linear_combination this
    have h0 : (slotFactor A b (P ζ) (v ζ) r).im = 0 := im_slotFactor_eq_zero (b := b) hA1 hP1.1 hI
      ((K.norm_root hP1.1.le hr).2.1 hP1.1) hroot
    simp [hz i, hz j, h0]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add (norm_proj_le i) (mul_le_mul (hC ζ h.1 h.2 r (hr1 ζ h r hr))
      (norm_proj_le j) (norm_nonneg _) ((norm_nonneg _).trans
        (hC ζ h.1 h.2 r (hr1 ζ h r hr))))).trans ?_
    nlinarith [Real.exp_pos (-(π * ζ.im))]
  · have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp [hv0 ζ (Ioo_subset_Icc_self h)] at h0
    simp [h0] at h1
    have hzj : z j = 0 := h1.resolve_right (hbne _ ((norm_stripAutomorphism ha hc).2 h))
    funext k
    by_cases hki : k = i
    · exact hki ▸ h0
    by_cases hkj : k = j
    · exact hkj ▸ hzj
    exact hk k (by simp [hki, hkj])

/-- **The angle of a constant point**: a direction turned by some angle in `[0, π]` is a real
multiple of another direction. -/
theorem exists_angle {α τ : ℂ} (hα : α ≠ 0) (hτ : τ ≠ 0) :
    ∃ θ ∈ Icc (0 : ℝ) π, ∃ s : ℝ, cexp (Complex.I * θ) * τ = s * α := by
  set w := α / τ with hw
  have hw0 : w ≠ 0 := div_ne_zero hα hτ
  have hn : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
  have he : cexp (arg w * Complex.I) = w / ‖w‖ := by
    rw [eq_div_iff hn, mul_comm]
    exact norm_mul_exp_arg_mul_I w
  rcases le_or_gt 0 (arg w) with h | h
  · refine ⟨arg w, ⟨h, arg_le_pi w⟩, ‖w‖⁻¹, ?_⟩
    rw [mul_comm Complex.I, he, hw]
    push_cast
    field_simp
  · refine ⟨arg w + π, ⟨by linarith [neg_pi_lt_arg w], by linarith⟩, -‖w‖⁻¹, ?_⟩
    rw [mul_comm Complex.I]
    push_cast
    rw [add_mul, Complex.exp_add, exp_pi_mul_I, he, hw]
    field_simp

end NICE

end FloerAnalysis
