/-
Fredholm operators and perturbations that are small relative to them.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation

/-!
# Relatively bounded perturbations

A Fredholm operator `u` stays Fredholm if we subtract an operator `E` with `‖E x‖ ≤ c ‖u x‖`, where
`c < 1`, up to compact operators and arbitrarily small multiples of `‖x‖`: the operators `u - t E`
with `0 ≤ t ≤ 1` have closed range and kernels of finite dimension.

## Main result

* `FloerAnalysis.isFredholm_sub_of_norm_le`
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- **Perturbations that are small relative to a Fredholm operator.** -/
theorem isFredholm_sub_of_norm_le {u E : X →L[𝕜] Y} (hu : IsFredholm u) {c : ℝ} (hc : c < 1)
    (h : ∀ ε > 0, ∃ K : X →L[𝕜] Z, IsCompactOperator K ∧
      ∀ x, ‖E x‖ ≤ c * ‖u x‖ + ε * ‖x‖ + ‖K x‖) : IsFredholm (u - E) := by
  obtain ⟨q, hq⟩ := hu.exists_isQuasiInverse
  set κ := q ∘L u - ContinuousLinearMap.id 𝕜 X
  have hκ : IsCompactOperator κ := isCompactOperator_sub_of_equiv
    (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hq.1)
  have hc' : 0 < 1 - c := sub_pos.2 hc
  have hq0 := norm_nonneg q
  set ε := (1 - c) / (2 * (‖q‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, hE⟩ := h ε hε
  have hκK : IsCompactOperator (κ.prod K) :=
    ((hκ.clm_comp (.inl 𝕜 X Z)).add (hK.clm_comp (.inr 𝕜 X Z)))
      |> (congrArg IsCompactOperator (funext fun x => by simp)).mp
  have h1 (t : unitInterval) := semiFredholm_of_norm_le (u - ((t : ℝ) : 𝕜) • E) (κ.prod K) hκK
    (C := 2 * ‖q‖ * (1 + ε) / (1 - c) + 1) fun x => ?_
  · have h2 := (isFredholm_index_eq_of_preconnected (u := fun t : unitInterval =>
      u - ((t : ℝ) : 𝕜) • E) (by fun_prop) h1 (t₀ := 0) (by simpa) 1).1
    simpa using h2
  · have e1 : ‖κ x‖ ≤ ‖(κ.prod K) x‖ := le_max_left _ _
    have e2 : ‖K x‖ ≤ ‖(κ.prod K) x‖ := le_max_right _ _
    have e3 : ‖x‖ ≤ ‖q‖ * ‖u x‖ + ‖κ x‖ := by
      have e : x = q (u x) - κ x := by simp [κ]
      exact (congrArg norm e).trans_le ((norm_sub_le _ _).trans (add_le_add_left (q.le_opNorm _) _))
    have e4 : ‖u x‖ ≤ ‖(u - ((t : ℝ) : 𝕜) • E) x‖ + ‖E x‖ := by
      have e : u x = (u - ((t : ℝ) : 𝕜) • E) x + ((t : ℝ) : 𝕜) • E x := by simp
      refine (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add_right ?_ _))
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    have e5 := hE x
    have e6 : ε * (2 * (‖q‖ + 1)) = 1 - c := div_mul_cancel₀ _ (by positivity)
    have ha := norm_nonneg (u x)
    have hw := norm_nonneg ((u - ((t : ℝ) : 𝕜) • E) x)
    generalize ‖(κ.prod K) x‖ = k at *
    generalize ‖(u - ((t : ℝ) : 𝕜) • E) x‖ = w at *
    have e7 : ‖u x‖ ≤ 2 * (1 + ε) / (1 - c) * (w + k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc']
      nlinarith [mul_le_mul_of_nonneg_left (e3.trans (add_le_add_right e1 _)) hε.le,
        mul_nonneg hε.le hw, mul_nonneg hε.le ha]
    have e8 := mul_le_mul_of_nonneg_left e7 hq0
    refine (e3.trans (add_le_add e8 (e1.trans (le_add_of_nonneg_left hw)))).trans_eq ?_
    ring

end FloerAnalysis
