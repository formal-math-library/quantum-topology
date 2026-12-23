/-
Classification of the functions in the small disc of a free stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeExtension
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Functions with edges on the two circles are quotients `N (-z) / N z`

A function on the quadrant with edges on the two circles, with limit one at infinity and finitely
many preimages of the values near `∞`, `0` and the two centres, is `±N (-z) / N z` for a monic
polynomial `N` with weighted real coefficients, the weight being `1 - τ i`, whose zeros in the
closed quadrant are the poles.  The degree of `N` is at most the total number of preimages of the
four kinds, and gives the sign of the value at the corner.

## Main results

* `FloerAnalysis.Link.IsFreeFunction.exists_freePoly`: the classification.
-/

open Complex Filter Topology Set Bornology Polynomial
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

variable {τ : ℝ}

/-- The reflection is an involution off the centre. -/
theorem freeReflect_freeReflect {e : ℂ} (h : 1 + τ * I * conj e ≠ 0) :
    freeReflect τ (freeReflect τ e) = e := by
  have hT : (1 : ℂ) + (τ : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp [pow_two] at this
    nlinarith [mul_self_nonneg τ]
  have hd : 1 - τ * I * e ≠ 0 := fun h0 => h (by
    have := congrArg conj h0
    simpa [map_sub, map_mul, conj_ofReal, conj_I, sub_eq_add_neg] using this)
  have hc : conj (freeReflect τ e) = (e - τ * I) / (1 - τ * I * e) := by
    simp [freeReflect, map_div₀, conj_ofReal, sub_eq_add_neg]
  have e1 : (e - τ * I) / (1 - τ * I * e) + τ * I =
      e * (1 + (τ : ℂ) ^ 2) / (1 - τ * I * e) := by
    rw [div_add' _ _ _ hd]
    congr 1
    linear_combination (-(e * (τ : ℂ) ^ 2)) * I_sq
  have e2 : 1 + τ * I * ((e - τ * I) / (1 - τ * I * e)) =
      (1 + (τ : ℂ) ^ 2) / (1 - τ * I * e) := by
    rw [mul_div_assoc', add_div' _ _ _ hd]
    congr 1
    linear_combination (-((τ : ℂ) ^ 2)) * I_sq
  rw [freeReflect, hc, e1, e2, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ hT]

/-- A point of either circle and its inverse are bounded. -/
theorem norm_edge_le (hτ : τ ≠ 0) {e : ℂ}
    (h : 2 * e.im + τ * (normSq e - 1) = 0 ∨ normSq e - 2 * τ * e.im = 1) :
    ‖e‖ ≤ 2 + 2 / |τ| + 2 * |τ| ∧ ‖e⁻¹‖ ≤ 2 + 2 / |τ| + 2 * |τ| := by
  have ha : 0 < |τ| := abs_pos.2 hτ
  have h2 : 0 < 2 / |τ| := by positivity
  have key : ∀ e : ℂ, (2 * e.im + τ * (normSq e - 1) = 0 ∨ normSq e - 2 * τ * e.im = 1) →
      ‖e‖ ≤ 2 + 2 / |τ| + 2 * |τ| := by
    intro e h
    by_contra hlt
    push Not at hlt
    have hn := normSq_eq_norm_sq e
    have him := abs_im_le_norm e
    have h1 : 1 ≤ ‖e‖ := by linarith
    rcases h with h | h
    · have : |τ| * (‖e‖ ^ 2 - 1) = |2 * e.im| := by
        have hh : τ * (normSq e - 1) = -(2 * e.im) := by linarith
        rw [hn] at hh
        rw [← abs_neg (2 * e.im), ← hh, abs_mul,
          abs_of_nonneg (by nlinarith : 0 ≤ ‖e‖ ^ 2 - 1)]
      rw [abs_mul, abs_two] at this
      have e3 : 2 / |τ| * |τ| = 2 := by field_simp
      have h3 : (2 + 2 / |τ|) * |τ| ≤ ‖e‖ * |τ| := by gcongr; linarith
      nlinarith
    · have : |2 * τ * e.im| ≤ 2 * |τ| * ‖e‖ := by
        rw [abs_mul, abs_mul, abs_two]
        gcongr
      nlinarith [le_abs_self (2 * τ * e.im)]
  refine ⟨key e h, key e⁻¹ ?_⟩
  have he : e ≠ 0 := by
    rintro rfl
    rcases h with h | h <;> simp at h
    exact hτ h
  have hn : normSq e ≠ 0 := normSq_eq_zero.not.2 he
  rcases h with h | h
  · left
    rw [Complex.inv_im, map_inv₀]
    field_simp
    linarith
  · right
    rw [Complex.inv_im, map_inv₀]
    field_simp
    linarith

/-- Coefficients of a composite with `-X`. -/
theorem coeff_comp_neg_X (p : Polynomial ℂ) (j : ℕ) :
    (p.comp (-Polynomial.X)).coeff j = (-1) ^ j * p.coeff j := by
  rw [show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp,
    comp_C_mul_X_coeff, mul_comm]

namespace IsFreeFunction

variable {F : Finset ℂ} {e : ℂ → ℂ}

/-- **The classification.** -/
theorem exists_freePoly (h : IsFreeFunction τ F e) (hτ : τ ≠ 0) {nI n₀ nA nB : ℕ}
    (hI : ∀ᶠ w in cobounded ℂ, {z ∈ quadrant \ ↑F | e z = w}.Finite ∧
      {z ∈ quadrant \ ↑F | e z = w}.ncard ≤ nI)
    (h₀ : ∀ᶠ w in 𝓝 (0 : ℂ), {z ∈ quadrant \ ↑F | e z = w}.Finite ∧
      {z ∈ quadrant \ ↑F | e z = w}.ncard ≤ n₀)
    (hA : ∀ᶠ w in 𝓝 (-I / τ : ℂ), {z ∈ quadrant \ ↑F | e z = w}.Finite ∧
      {z ∈ quadrant \ ↑F | e z = w}.ncard ≤ nA)
    (hB : ∀ᶠ w in 𝓝 (τ * I : ℂ), {z ∈ quadrant \ ↑F | e z = w}.Finite ∧
      {z ∈ quadrant \ ↑F | e z = w}.ncard ≤ nB) :
    ∃ (m : ℕ) (x : Fin m → ℝ), e 0 = (-1) ^ m ∧ m ≤ nI + n₀ + nA + nB ∧
      (∀ z ∈ closedQuadrant, freePoly (1 - τ * I) x z = 0 ↔ z ∈ F) ∧
      ∀ z ∈ closedQuadrant \ ↑F,
        e z * freePoly (1 - τ * I) x z = (-1) ^ m * freePoly (1 - τ * I) x (-z) := by
  classical
  obtain ⟨P, E, hd, hpole, hinf, hPq, hEe, hE4, hE2, hE3, hEF⟩ := h.exists_extension hτ
    fun w hw => by
      rcases hw with rfl | rfl | rfl
      exacts [h₀.self_of_nhds.1, hA.self_of_nhds.1, hB.self_of_nhds.1]
  obtain ⟨W, T, hW, hWr, hTr, hdeg, hTlead, hWT⟩ := exists_polynomial_quotient P one_ne_zero hd hpole
    (n := 0) (by simpa using hinf)
  rw [add_zero] at hdeg
  set m := W.natDegree
  have hT : T.Monic := hTlead
  -- an open set on which the symmetries may be read
  set bad : Finset ℂ := F ∪ P ∪ P.image (fun z => conj z) ∪ P.image (fun z : ℂ => -z) ∪
    (hA.self_of_nhds.1).toFinset ∪ (h₀.self_of_nhds.1).toFinset
  set G : Set ℂ := quadrant \ ↑bad
  have hG : G.Infinite := by
    refine Infinite.sdiff (infinite_of_mem_nhds (1 + I) (isOpen_quadrant.mem_nhds ?_))
      bad.finite_toSet
    exact ⟨by simp, by simp⟩
  have hGprop : ∀ z ∈ G, z ∈ closedQuadrant \ ↑F ∧ z ∉ P ∧ conj z ∉ P ∧ -z ∉ P ∧
      e z ≠ -I / τ ∧ e z ≠ 0 := fun z hz => by
    obtain ⟨hzq, hzb⟩ := hz
    simp only [bad, Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe,
      Finite.coe_toFinset, not_or, not_exists, not_and] at hzb
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hzb
    exact ⟨⟨⟨hzq.1.le, hzq.2.le⟩, h1⟩, h2, fun hc => h3 _ hc (conj_conj z),
      fun hc => h4 _ hc (neg_neg z), fun he => h5 ⟨⟨hzq, h1⟩, he⟩,
      fun he => h6 ⟨⟨hzq, h1⟩, he⟩⟩
  have hcop : IsCoprime T W := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ T W).2 fun a => ?_
    by_cases ha : W.IsRoot a
    · exact Or.inl (by simpa using hTr a ((hWr a).1 ha))
    · exact Or.inr (by simpa using ha)
  -- the numerator is the denominator at the opposite point
  have hn1 : (-Polynomial.X : Polynomial ℂ).natDegree = 1 := by simp
  set Wn : Polynomial ℂ := Polynomial.C ((-1) ^ m) * W.comp (-Polynomial.X) with hWn
  have hWnm : Wn.Monic := by
    rw [hWn, Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hn1]; simp),
      hW.leadingCoeff, one_mul, leadingCoeff_neg, leadingCoeff_X, ← mul_pow]
    norm_num
  have hWnd : Wn.natDegree = m := by
    rw [hWn, natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_comp, hn1, mul_one]
  have hrel : T.comp (-Polynomial.X) * T = W.comp (-Polynomial.X) * W := by
    refine eq_of_infinite_eval_eq _ _ (hG.mono fun z hz => ?_)
    obtain ⟨hzq, hzP, -, hzn, -, he0⟩ := hGprop z hz
    have h1 : e z * W.eval z = T.eval z := by rw [← hEe z hzq]; exact hWT z hzP
    have h2 : (e z)⁻¹ * W.eval (-z) = T.eval (-z) := by rw [← hE3 z hzq hzn]; exact hWT _ hzn
    simp only [Set.mem_ofPred_eq, eval_mul, eval_comp, eval_neg, Polynomial.eval_X, ← h1, ← h2]
    field_simp
  have hTWn : T = Wn := by
    refine (eq_of_monic_of_dvd_of_natDegree_le hT hWnm ?_ (by rw [hWnd, hdeg])).symm
    refine (hcop.dvd_of_dvd_mul_right ?_).mul_left _
    exact ⟨T.comp (-Polynomial.X), by rw [← hrel]; ring⟩
  have hTc : ∀ j, T.coeff j = (-1) ^ (m + j) * W.coeff j := fun j => by
    rw [hTWn, hWn, Polynomial.coeff_C_mul, coeff_comp_neg_X, pow_add]
    ring
  have hTe : ∀ z, T.eval z = (-1) ^ m * W.eval (-z) := fun z => by
    rw [hTWn, hWn]
    simp [eval_comp]
  -- the symmetry under conjugation
  set Wb : Polynomial ℂ := W.map (starRingEnd ℂ)
  set Tb : Polynomial ℂ := T.map (starRingEnd ℂ)
  have hev : ∀ (p : Polynomial ℂ) (z : ℂ),
      (p.map (starRingEnd ℂ)).eval (conj z) = conj (p.eval z) := fun p z => by
    rw [eval_map, eval₂_hom]
  have hrel2 : T * (Wb + Polynomial.C (τ * I) * Tb) - W * (Tb + Polynomial.C (τ * I) * Wb) = 0 := by
    refine eq_of_infinite_eval_eq _ _ ((hG.image (starRingEnd ℂ).injective.injOn).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzq, hzP, hzc, -, hec, -⟩ := hGprop z hz
    have h1 : e z * W.eval z = T.eval z := by rw [← hEe z hzq]; exact hWT z hzP
    have h2 : freeReflect τ (e z) * W.eval (conj z) = T.eval (conj z) := by
      rw [← hE4 z hzq hzc]; exact hWT _ hzc
    have hden : 1 + τ * I * conj (e z) ≠ 0 := fun h0 => hec (by
      have := congrArg conj h0
      simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
      rw [eq_div_iff (ofReal_ne_zero.2 hτ)]
      linear_combination I * this + (τ : ℂ) * e z * I_sq)
    simp only [Set.mem_ofPred_eq, Wb, Tb, eval_sub, eval_mul, eval_add, eval_C, eval_zero, hev,
      ← h1, ← h2, map_mul]
    have h3 : freeReflect τ (e z) * (1 + τ * I * conj (e z)) = conj (e z) + τ * I :=
      div_mul_cancel₀ _ hden
    linear_combination (W.eval (conj z) * conj (W.eval z)) * h3
  -- the even and the odd part
  set γ : ℂ := 1 - τ * I with hγ
  have hγ0 : γ ≠ 0 := fun h0 => by simpa [hγ] using congrArg re h0
  set A : Polynomial ℂ := Polynomial.C 2⁻¹ * (W + T) with hAdef
  set O : Polynomial ℂ := Polynomial.C (2⁻¹ / γ) * (W - T) with hOdef
  set Ab : Polynomial ℂ := A.map (starRingEnd ℂ) with hAb
  set Ob : Polynomial ℂ := O.map (starRingEnd ℂ) with hOb
  have hdecW : W = A + Polynomial.C γ * O := by
    rw [hOdef, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hγ0, hAdef, ← mul_add,
      show W + T + (W - T) = Polynomial.C 2 * W by rw [Polynomial.C_ofNat]; ring, ← mul_assoc,
      ← Polynomial.C_mul]
    norm_num
  have hdecT : T = A - Polynomial.C γ * O := by
    rw [hOdef, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hγ0, hAdef, ← mul_sub,
      show W + T - (W - T) = Polynomial.C 2 * T by rw [Polynomial.C_ofNat]; ring, ← mul_assoc,
      ← Polynomial.C_mul]
    norm_num
  have hcross : A * Ob = O * Ab := by
    have hWb : Wb = Ab + Polynomial.C (conj γ) * Ob := by
      rw [hAb, hOb, show Wb = W.map (starRingEnd ℂ) from rfl, hdecW]; simp
    have hTb : Tb = Ab - Polynomial.C (conj γ) * Ob := by
      rw [hAb, hOb, show Tb = T.map (starRingEnd ℂ) from rfl, hdecT]; simp
    have hg : conj γ = 1 + τ * I := by simp [hγ, conj_ofReal]
    have hC : Polynomial.C (γ * conj γ * 2) ≠ 0 := by simp [hγ0]
    have := hrel2
    rw [hWb, hTb, hg, hdecW, hdecT, hγ] at this
    refine mul_left_cancel₀ hC ?_
    rw [hg, hγ]
    simp only [map_mul, map_sub, map_add, Polynomial.C_1, Polynomial.C_ofNat] at this ⊢
    linear_combination this
  have hAm : A.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one m ?_ ?_
    · rw [hAdef, natDegree_C_mul (by norm_num)]
      exact natDegree_add_le_of_degree_le le_rfl hdeg.le
    · have : T.coeff m = 1 := by rw [← hdeg]; exact hT.coeff_natDegree
      rw [hAdef, Polynomial.coeff_C_mul, coeff_add, this, hW.coeff_natDegree]
      norm_num
  have hcopA : IsCoprime A O := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ A O).2 fun a => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [coe_aeval_eq_eval] at ha hb
    exact hTr a ((hWr a).1 (by rw [IsRoot, hdecW]; simp [ha, hb])) (by
      rw [IsRoot, hdecT]; simp [ha, hb])
  have hAreal : Ab = A := eq_of_monic_of_dvd_of_natDegree_le hAm (hAm.map _)
    (hcopA.dvd_of_dvd_mul_left ⟨Ob, by rw [hcross]⟩) (by rw [hAb, natDegree_map])
  have hOreal : Ob = O := mul_left_cancel₀ hAm.ne_zero (by rw [hcross, hAreal]; ring)
  -- the coefficients
  let x : Fin m → ℝ := fun j => if Even (m + j) then (A.coeff j).re else (O.coeff j).re
  have hcoef : ∀ j : Fin m, (x j : ℂ) * freeWeight γ m j = W.coeff j := fun j => by
    have hre : ∀ p : Polynomial ℂ, p.map (starRingEnd ℂ) = p →
        ((p.coeff j).re : ℂ) = p.coeff j := fun p hp => by
      refine conj_eq_iff_re.1 ?_
      conv_rhs => rw [← hp, Polynomial.coeff_map]
    unfold freeWeight
    by_cases hpar : Even (m + j)
    · rw [if_pos hpar]
      simp only [x, if_pos hpar, hre A hAreal]
      simp only [hAdef, Polynomial.coeff_C_mul, coeff_add, hTc, hpar.neg_one_pow]
      ring
    · rw [if_neg hpar]
      simp only [x, if_neg hpar, hre O hOreal]
      simp only [hOdef, Polynomial.coeff_C_mul, coeff_sub, hTc,
        (Nat.not_even_iff_odd.1 hpar).neg_one_pow]
      field_simp
      ring
  have hfree : ∀ z, freePoly γ x z = W.eval z := fun z => by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hW.coeff_natDegree, one_mul, freePoly, add_comm,
      Finset.sum_range]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hcoef]
  refine ⟨m, x, ?_, ?_, fun z hz => by rw [hfree]; exact (hWr z).trans (hPq z hz),
    fun z hz => by
      rw [hfree, hfree, ← hTe, ← hEe z hz]
      exact hWT z fun hzP => hz.2 ((hPq z hz.1).1 hzP)⟩
  · have h0F : (0 : ℂ) ∉ F := fun hF => (h.subset hF).1.ne' rfl
    have h0q : (0 : ℂ) ∈ closedQuadrant := ⟨le_rfl, le_rfl⟩
    have h0P : (0 : ℂ) ∉ P := fun hP => h0F ((hPq 0 h0q).1 hP)
    have h1 := hWT 0 h0P
    rw [hEe 0 ⟨h0q, h0F⟩, hTe, neg_zero] at h1
    exact mul_right_cancel₀ (fun h0 => h0P ((hWr 0).1 h0)) h1
  -- a large regular value
  set Wr : Polynomial ℂ := derivative T * W - T * derivative W with hWrdef
  by_cases hWr0 : Wr = 0
  · have h1 : W ∣ derivative W := hcop.symm.dvd_of_dvd_mul_left
      ⟨derivative T, by rw [← sub_eq_zero.1 hWr0]; ring⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · have h2 := Polynomial.natDegree_derivative_lt h0.ne'
      have h3 : derivative W = 0 := by
        by_contra h3
        exact absurd (natDegree_le_of_dvd h1 h3) (not_le.2 h2)
      have := Polynomial.derivative_eq_zero.1 h3
      omega
  set R₀ : ℝ := 2 + 2 / |τ| + 2 * |τ|
  have hbad : ((fun z => T.eval z / W.eval z) '' ↑Wr.roots.toFinset).Finite :=
    (Finset.finite_toSet _).image _
  have hτI : (τ * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hτ) I_ne_zero
  have hcA : Tendsto (freeReflect τ) (cobounded ℂ) (𝓝 (-I / τ)) := by
    have heq : (-I / τ : ℂ) = (τ * I)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      have := ofReal_ne_zero.2 hτ
      field_simp
      linear_combination -I_sq
    rw [heq]
    exact tendsto_freeReflect_cobounded hτ
  have hcB : Tendsto (fun w => freeReflect τ w⁻¹) (cobounded ℂ) (𝓝 (τ * I)) := by
    have h0 : ContinuousAt (freeReflect τ) 0 := continuousAt_freeReflect hτ fun h0 => by
      rw [eq_comm, div_eq_zero_iff] at h0
      simp [hτ] at h0
    have := h0.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))
    rw [show freeReflect τ 0 = τ * I by simp [freeReflect]] at this
    exact this
  have hbad' : ∀ᶠ w in cobounded ℂ, w ∉ (fun z => T.eval z / W.eval z) '' ↑Wr.roots.toFinset := by
    rw [Metric.cobounded_eq_cocompact]
    exact hbad.isCompact.compl_mem_cocompact
  obtain ⟨w, hwI, hwA, hwB, hw0, hwbad, hwbig, hw1⟩ := ((hI.and ((hcA.eventually hA).and
    ((hcB.eventually hB).and (((tendsto_inv₀_cobounded (α := ℂ)).eventually h₀).and
    (hbad'.and
    ((tendsto_norm_cobounded_atTop.eventually_gt_atTop R₀).and
      (eventually_ne_cobounded (1 : ℂ)))))))).exists)
  have hw0' : w ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hwbig
    have : 0 ≤ R₀ := by positivity
    linarith
  set R : Polynomial ℂ := T - Polynomial.C w * W with hR
  have hRc : R.coeff m = 1 - w := by
    have : T.coeff m = 1 := by rw [← hdeg]; exact hT.coeff_natDegree
    rw [hR, coeff_sub, Polynomial.coeff_C_mul, this, hW.coeff_natDegree, mul_one]
  have hR0 : R ≠ 0 := fun h0 => by
    rw [h0, coeff_zero] at hRc
    exact hw1 (by linear_combination hRc)
  have hRd : R.natDegree = m := le_antisymm
    ((natDegree_sub_le _ _).trans (max_le hdeg.le (natDegree_C_mul_le _ _)))
    (le_natDegree_of_ne_zero (by rw [hRc]; exact sub_ne_zero.2 (Ne.symm hw1)))
  have hroot : ∀ z, R.IsRoot z → W.eval z ≠ 0 ∧ T.eval z = w * W.eval z := fun z hz => by
    have hz' : T.eval z = w * W.eval z := by
      rw [IsRoot, hR, eval_sub, eval_mul, eval_C, sub_eq_zero] at hz
      exact hz
    refine ⟨fun h0 => ?_, hz'⟩
    exact hTr z ((hWr z).1 h0) (by rw [IsRoot, hz', h0, mul_zero])
  have hnd : R.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun z => by
    by_contra hcon
    rw [count_roots, not_le, one_lt_rootMultiplicity_iff_isRoot hR0] at hcon
    obtain ⟨hW0, hTz⟩ := hroot z hcon.1
    refine hwbad ⟨z, ?_, by simp only; rw [hTz, mul_div_assoc, div_self hW0, mul_one]⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hWr0, IsRoot, hWrdef]
    have h2 := hcon.2
    rw [IsRoot, hR, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C,
      sub_eq_zero] at h2
    rw [eval_sub, eval_mul, eval_mul, h2, hTz]
    ring
  have hcard : R.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hRd]
    exact ((IsAlgClosed.splits R).natDegree_eq_card_roots).symm
  -- the roots lie over the preimages in the quadrant
  have hedge : ∀ u ∈ closedQuadrant, u ∉ quadrant → ‖e u‖ ≤ R₀ ∧ ‖(e u)⁻¹‖ ≤ R₀ ∧
      (freeReflect τ (e u) = e u ∨ freeReflect τ (e u) = (e u)⁻¹) := fun u hu huq => by
    simp only [quadrant, Set.mem_ofPred_eq, not_and, not_lt] at huq
    rcases hu.1.lt_or_eq with hr | hr
    · have hu' : u = (u.re : ℂ) := Complex.ext rfl (by simpa using le_antisymm (huq hr) hu.2)
      rw [hu']
      exact ⟨(norm_edge_le hτ (Or.inl (h.edge_real _ hu.1))).1,
        (norm_edge_le hτ (Or.inl (h.edge_real _ hu.1))).2,
        Or.inl (freeReflect_of_edge_real hτ (h.edge_real _ hu.1)).2.2.2.2⟩
    · have hu' : u = (u.im : ℂ) * I := Complex.ext (by simp [← hr]) (by simp)
      rw [hu']
      exact ⟨(norm_edge_le hτ (Or.inr (h.edge_imag _ hu.2))).1,
        (norm_edge_le hτ (Or.inr (h.edge_imag _ hu.2))).2,
        Or.inr (freeReflect_of_edge_imag hτ (h.edge_imag _ hu.2)).2.2.2.1⟩
  have hpτ : ‖(τ * I : ℂ)⁻¹‖ ≤ R₀ ∧ ‖(τ * I : ℂ)‖ ≤ R₀ := by
    have : 0 < |τ| := abs_pos.2 hτ
    have : 0 < |τ|⁻¹ := inv_pos.2 this
    constructor <;> simp [R₀, div_eq_mul_inv] <;> linarith
  have hσσ : ∀ u : ℂ, freeReflect τ u ≠ 0 → freeReflect τ (freeReflect τ u) = u := fun u hu =>
    freeReflect_freeReflect fun h0 => hu (by simp [freeReflect, h0])
  have hsub : R.roots.toFinset ⊆ hwI.1.toFinset ∪ hwA.1.toFinset.image (fun z => conj z) ∪
      hwB.1.toFinset.image (fun z => -conj z) ∪ hw0.1.toFinset.image (fun z : ℂ => -z) := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hR0] at hz
    obtain ⟨hW0, hTz⟩ := hroot z hz
    have hzP : z ∉ P := fun hP => hW0 ((hWr z).2 hP)
    have hEz : E z = w := mul_right_cancel₀ hW0 ((hWT z hzP).trans hTz)
    simp only [Finset.mem_union, Finset.mem_image, Finite.mem_toFinset, Set.mem_ofPred_eq]
    rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
    · have hzq : z ∈ closedQuadrant := ⟨hr, hi⟩
      have hzF : z ∉ F := fun hF => hzP ((hPq z hzq).2 hF)
      rw [hEe z ⟨hzq, hzF⟩] at hEz
      refine Or.inl (Or.inl (Or.inl ⟨⟨?_, hzF⟩, hEz⟩))
      by_contra hq
      have := (hedge z hzq hq).1
      rw [hEz] at this
      linarith
    · set u := conj z with hu
      have hzu : z = conj u := (conj_conj z).symm
      have huq : u ∈ closedQuadrant := ⟨by simpa [hu] using hr, by simpa [hu] using hi⟩
      by_cases huF : u ∈ F
      · rw [hzu, (hEF u huF).1] at hEz
        rw [← hEz] at hwbig
        linarith [hpτ.1]
      rw [hzu, hE4 u ⟨huq, huF⟩ (hzu ▸ hzP)] at hEz
      refine Or.inl (Or.inl (Or.inr ⟨u, ⟨⟨?_, huF⟩, ?_⟩, hzu.symm⟩))
      · by_contra hq
        obtain ⟨a, b, c⟩ := hedge u huq hq
        rcases c with c | c <;> rw [c] at hEz <;> rw [hEz] at * <;> linarith
      · rw [← hσσ (e u) (by rw [hEz]; exact hw0'), hEz]
    · set u := -conj z with hu
      have hzu : z = -conj u := by simp [hu]
      have huq : u ∈ closedQuadrant := ⟨by simpa [hu] using hr, by simpa [hu] using hi⟩
      by_cases huF : u ∈ F
      · rw [hzu, (hEF u huF).2.1] at hEz
        rw [← hEz] at hwbig
        linarith [hpτ.2]
      rw [hzu, hE2 u ⟨huq, huF⟩ (hzu ▸ hzP)] at hEz
      refine Or.inl (Or.inr ⟨u, ⟨⟨?_, huF⟩, ?_⟩, hzu.symm⟩)
      · by_contra hq
        obtain ⟨a, b, c⟩ := hedge u huq hq
        rcases c with c | c
        · rw [c] at hEz; rw [hEz] at b; linarith
        · rw [c, inv_inv] at hEz; rw [hEz] at a; linarith
      · rw [inv_eq_iff_eq_inv] at hEz
        rw [← hσσ (e u) (by rw [hEz]; exact inv_ne_zero hw0'), hEz]
    · set u := -z with hu
      have hzu : z = -u := by simp [hu]
      have huq : u ∈ closedQuadrant := ⟨by simpa [hu] using hr, by simpa [hu] using hi⟩
      by_cases huF : u ∈ F
      · rw [hzu, (hEF u huF).2.2] at hEz
        exact absurd hEz.symm hw0'
      rw [hzu, hE3 u ⟨huq, huF⟩ (hzu ▸ hzP)] at hEz
      refine Or.inr ⟨u, ⟨⟨?_, huF⟩, inv_eq_iff_eq_inv.1 hEz⟩, hzu.symm⟩
      by_contra hq
      have := (hedge u huq hq).2.1
      rw [hEz] at this
      linarith
  have hle : ∀ {s : Set ℂ} (hs : s.Finite) {n : ℕ}, s.ncard ≤ n → hs.toFinset.card ≤ n :=
    fun hs _ hn => by rwa [← ncard_eq_toFinset_card _ hs]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  refine this.trans ((Finset.card_union_le _ _).trans ?_)
  refine (add_le_add ((Finset.card_union_le _ _).trans (add_le_add
    ((Finset.card_union_le _ _).trans (add_le_add (hle _ hwI.2)
      (Finset.card_image_le.trans (hle _ hwA.2)))) (Finset.card_image_le.trans (hle _ hwB.2))))
    (Finset.card_image_le.trans (hle _ hw0.2))).trans ?_
  omega

end IsFreeFunction

end FloerAnalysis.Link
