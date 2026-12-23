/-
Power series near a square with a double zero.
-/
import Canon.Lemmas.BareCurves.Node.Equation
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Power series with two zeros

A power series near `U ^ 2 * s ^ 2`, for a function `U` near one, is the product of a square and a
quadratic polynomial.  Both depend smoothly on the series.

## Main definitions

* `BareCurves.Series.quadratic`: the quadratic polynomials.

## Main results

* `BareCurves.Series.exists_eq_mulInner_quadratic`: the factors.
-/

open Filter Function Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Series

/-- The power series `(s - m) ^ 2 + 4 * ρ`. -/
def quadratic (m ρ : ℝ) : Series :=
  monomial 2 - (2 * m) • monomial 1 + (m ^ 2 + 4 * ρ) • monomial 0

theorem mulInner_monomial_zero (a : Series) : mulInner (monomial 0) a = a := by
  have h : mulInner (monomial 0) = ContinuousLinearMap.id ℝ Series := ext_monomial fun i => by
    rw [mulInner_monomial, zero_add, ContinuousLinearMap.id_apply]
  rw [h, ContinuousLinearMap.id_apply]

/-- The multiplication by a function near one is bijective. -/
theorem bijective_mulInner {U : Series} (hU : ‖U - monomial 0‖ < 1) : Bijective (mulInner U) := by
  have h1 : ‖mulInner (monomial 0 - U)‖ < 1 := lt_of_le_of_lt
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_mulInner_apply_le _))
    (norm_sub_rev U _ ▸ hU)
  convert bijective_one_sub h1 using 2 with a
  rw [map_sub, sub_apply, mulInner_monomial_zero, sub_sub_cancel]

/-- The division by `s ^ 2` with a remainder. -/
theorem bijective_smul_add_mulInner :
    Bijective fun p : Series × ℝ × ℝ => (4 * p.2.2) • monomial 0 - (2 * p.2.1) • monomial 1 +
      mulInner ((2 : ℝ) • p.1) (monomial 2) := by
  have h2 (a : Series) : mulInner a (monomial 2) =
      mulInner (monomial 1) (mulInner (monomial 1) a) := by
    rw [← mulInner_assoc, mulInner_monomial, mulInner_comm]
  have h0 (a : Series) : mulInner (monomial 1) a 0 = 0 := by
    rw [mulInner_apply_zero, ← constantTerm_apply (monomial 1), constantTerm_monomial,
      if_neg one_ne_zero, zero_mul]
  refine bijective_iff_has_inverse.2
    ⟨fun a => ((1 / 2 : ℝ) • shift (shift a), -shift a 0 / 2, a 0 / 4), fun p => ?_, fun a => ?_⟩
  · obtain ⟨v, μ, c⟩ := p
    have h3 : shift ((4 * c) • monomial 0 - (2 * μ) • monomial 1 +
        mulInner ((2 : ℝ) • v) (monomial 2)) =
          -((2 * μ) • monomial 0) + mulInner (monomial 1) ((2 : ℝ) • v) := by
      rw [h2, map_add, map_sub, map_smul, map_smul, shift_mulInner, shift_monomial, shift_monomial]
      simp
    have h4 : constantTerm ((4 * c) • monomial 0 - (2 * μ) • monomial 1 +
        mulInner ((2 : ℝ) • v) (monomial 2)) = 4 * c := by
      rw [h2, map_add, map_sub, map_smul, map_smul, constantTerm_monomial, constantTerm_monomial,
        constantTerm_apply, h0]
      simp
    have h5 : constantTerm (-((2 * μ) • monomial 0) + mulInner (monomial 1) ((2 : ℝ) • v)) =
        -(2 * μ) := by
      rw [map_add, map_neg, map_smul, constantTerm_monomial, constantTerm_apply, h0]
      simp
    have h6 : shift (-((2 * μ) • monomial 0) + mulInner (monomial 1) ((2 : ℝ) • v)) =
        (2 : ℝ) • v := by
      rw [map_add, map_neg, map_smul, shift_mulInner, shift_monomial]
      simp
    simp only [← constantTerm_apply, h3, h4, h5, h6, smul_smul]
    norm_num
  · have h3 := mulInner_shift_add (shift a)
    have h4 := mulInner_shift_add a
    rw [← h3, map_add, map_smul, mulInner_monomial, ← h2] at h4
    refine Eq.trans ?_ h4
    simp only [smul_smul]
    rw [show 4 * (a 0 / 4) = a 0 by ring, show 2 * (-shift a 0 / 2) = -shift a 0 by ring,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, neg_smul, sub_neg_eq_add]
    abel

/-- **Weierstrass preparation** near a square with a double zero. -/
theorem exists_eq_mulInner_quadratic {U₀ : Series} (hU : ‖U₀ - monomial 0‖ ≤ 1 / 8) :
    ∃ q : Series → Series × ℝ × ℝ,
      (∀ᶠ a in 𝓝 (mulInner (mulInner U₀ U₀) (monomial 2)), ContDiffAt ℝ ∞ q a) ∧
      q (mulInner (mulInner U₀ U₀) (monomial 2)) = (U₀, 0, 0) ∧
      (∀ᶠ a in 𝓝 (mulInner (mulInner U₀ U₀) (monomial 2)),
        a = mulInner (mulInner (q a).1 (q a).1) (quadratic (q a).2.1 (q a).2.2)) ∧
      ∀ᶠ p in 𝓝 (U₀, (0 : ℝ), (0 : ℝ)),
        q (mulInner (mulInner p.1 p.1) (quadratic p.2.1 p.2.2)) = p := by
  set G : Series × ℝ × ℝ → Series := fun p =>
    mulInner (mulInner p.1 p.1) (quadratic p.2.1 p.2.2) with hG
  have hG0 : G (U₀, 0, 0) = mulInner (mulInner U₀ U₀) (monomial 2) := by
    simp [hG, quadratic]
  have hGc : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun p : Series × ℝ × ℝ => mulInner p.1 p.1 :=
      (mulInner.contDiff.comp contDiff_fst).clm_apply contDiff_fst
    refine (mulInner.contDiff.comp h1).clm_apply ?_
    unfold quadratic
    fun_prop
  have hB := bijective_mulInner (hU.trans_lt (by norm_num))
  have hL : Bijective (fderiv ℝ G (U₀, 0, 0)) := by
    have hb (B : Series →L[ℝ] Series →L[ℝ] Series) {f g : Series × ℝ × ℝ → Series}
        {f' g' : Series × ℝ × ℝ →L[ℝ] Series} (hf : HasFDerivAt f f' (U₀, 0, 0))
        (hg : HasFDerivAt g g' (U₀, 0, 0)) := (B.hasFDerivAt.comp (U₀, 0, 0) hf).clm_apply hg
    have h1 : HasFDerivAt (fun p : Series × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ _ _)
      (U₀, 0, 0) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : Series × ℝ × ℝ => p.2.1) _ (U₀, 0, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Series (ℝ × ℝ))).hasFDerivAt
    have h3 : HasFDerivAt (fun p : Series × ℝ × ℝ => p.2.2) _ (U₀, 0, 0) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Series (ℝ × ℝ))).hasFDerivAt
    have h4 := hb mulInner (hb mulInner h1 h1) (((hasFDerivAt_const (monomial 2) _).sub
      ((h2.const_mul 2).smul_const (monomial 1))).add
        (((h2.pow 2).add (h3.const_mul 4)).smul_const (monomial 0)))
    have h6 : HasFDerivAt G _ (U₀, 0, 0) := h4
    have h5 : fderiv ℝ G (U₀, 0, 0) ∘ Prod.map (mulInner U₀) id =
        mulInner (mulInner U₀ U₀) ∘ fun p : Series × ℝ × ℝ => (4 * p.2.2) • monomial 0 -
          (2 * p.2.1) • monomial 1 + mulInner ((2 : ℝ) • p.1) (monomial 2) := by
      funext p
      rw [h6.fderiv]
      simp [mulInner_comm (mulInner U₀ p.1) U₀, mulInner_assoc]
      module
    refine (Bijective.of_comp_iff _ (hB.prodMap bijective_id)).1 (h5 ▸ ?_)
    refine Bijective.comp ?_ bijective_smul_add_mulInner
    convert hB.comp hB using 1
    exact funext fun a => mulInner_assoc _ _ _
  have hLs := hGc.contDiffAt.hasStrictFDerivAt (x := (U₀, (0 : ℝ), (0 : ℝ))) (n := ∞) (by simp)
  obtain ⟨e, he⟩ : ∃ e : (Series × ℝ × ℝ) ≃L[ℝ] Series, fderiv ℝ G (U₀, 0, 0) = e :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hL.1)
      (LinearMap.range_eq_top.2 hL.2), ContinuousLinearMap.ext fun x => rfl⟩
  rw [he] at hLs
  rw [← hG0]
  exact ⟨_, eventually_contDiffAt_localInverse (.of_forall fun x => hGc.contDiffAt) hLs,
    hLs.localInverse_apply_image, hLs.eventually_right_inverse.mono fun a ha => ha.symm,
    hLs.eventually_left_inverse⟩

end BareCurves.Series
