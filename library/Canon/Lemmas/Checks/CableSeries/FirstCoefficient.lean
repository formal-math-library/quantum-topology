import Canon.Lemmas.Checks.CableSeries.Tree
import Canon.Lemmas.GukovManolescu.SeriesValue
import Canon.Lemmas.GukovManolescu.StarSeries
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The first coefficient of the series of the cable

At `x^{1/2}` the series of the second node of the tree has the coefficient
`-¼ ∑ q^{36 n² + 29 n + 25/4}`, the sum over all integers `n`.  It has no cancellation and is
unbounded as `q` goes to `1` from below.

## Main results

* `Checks.CableSeries.coeff_cableExponent`, `Checks.CableSeries.mem_range_of_coeff_ne_zero`: the
  coefficient.
* `Checks.CableSeries.hasSum_first`, `Checks.CableSeries.tendsto_first`: its values at `q = e^h`.

Lemma-level file: no notion of the library is defined here.
-/

open Matrix Plumbing Filter Topology

noncomputable section

namespace Checks.CableSeries

/-- The labels with the first power of `x^{1/2}`. -/
def firstLabel (n : ℤ) : Fin 9 → ℤ := ![-5 - 12 * n, 1, -1, 0, 2 * n + 1, 0, 0, 0, -1]

/-- The exponents of `q` in the first coefficient. -/
def cableExponent (n : ℤ) : ℚ := 36 * n ^ 2 + 29 * n + 25 / 4

/-- The degrees with one more edge at the second node. -/
theorem knotDegree_cableTree (v : Fin 9) :
    cableTree.knotDegree 4 v = ![3, 1, 1, 2, 3, 2, 2, 2, 1] v := by
  rw [Graph.knotDegree, degree_cableTree]
  fin_cases v <;> rfl

/-- The power of `x^{1/2}` at a label. -/
theorem knotPower_cableTree (l : Fin 9 → ℤ) : cableTree.knotPower 4 l =
    -(30 * l 0 + 15 * l 1 + 10 * l 2 + 35 * l 3 + 180 * l 4 + 144 * l 5 + 108 * l 6 + 72 * l 7 +
      36 * l 8) := by
  rw [Graph.knotPower, inv_linkingMatrix_cableTree, cableInverse]
  simp [mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The labels of the first power with a coefficient. -/
theorem exists_eq_firstLabel {l : Fin 9 → ℤ} (hl : cableTree.IsKnotLabel 4 l)
    (hp : cableTree.knotPower 4 l = 1) (hw : cableTree.knotWeight 4 l ≠ 0) :
    ∃ n, l = firstLabel n := by
  have hv : ∀ i, vertexCoeff (cableTree.knotDegree 4 i) (l i) ≠ 0 := fun i h =>
    hw (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hone : ∀ i, cableTree.knotDegree 4 i = 1 → l i = 1 ∨ l i = -1 := fun i hi => by
    have h := hv i
    rw [hi, vertexCoeff_one] at h
    by_contra hc
    rw [not_or] at hc
    exact h (by rw [if_neg hc.1, if_neg hc.2, sub_zero])
  have htwo : ∀ i, cableTree.knotDegree 4 i = 2 → l i = 0 := fun i hi => by
    have h := hv i
    rw [hi, vertexCoeff_two] at h
    by_contra hc
    exact h (if_neg hc)
  have h0 := hl 0
  have h4 := hl 4
  have h1 := hone 1 (knotDegree_cableTree 1)
  have h2 := hone 2 (knotDegree_cableTree 2)
  have h8 := hone 8 (knotDegree_cableTree 8)
  have h3 := htwo 3 (knotDegree_cableTree 3)
  have h5 := htwo 5 (knotDegree_cableTree 5)
  have h6 := htwo 6 (knotDegree_cableTree 6)
  have h7 := htwo 7 (knotDegree_cableTree 7)
  rw [knotDegree_cableTree] at h0 h4
  rw [knotPower_cableTree] at hp
  simp [Int.ModEq] at h0 h4
  refine ⟨(l 4 - 1) / 2, funext fun i => ?_⟩
  fin_cases i <;> simp [firstLabel] <;> omega

/-- The vectors `firstLabel n` are labels of the first power. -/
theorem isKnotLabel_firstLabel (n : ℤ) : cableTree.IsKnotLabel 4 (firstLabel n) ∧
    cableTree.knotPower 4 (firstLabel n) = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [knotDegree_cableTree]
    fin_cases i <;> (simp [firstLabel, Int.ModEq]; try omega)
  · rw [knotPower_cableTree]
    simp [firstLabel]
    ring

/-- All these labels have the same weight. -/
theorem knotWeight_firstLabel (n : ℤ) :
    cableTree.knotWeight 4 (firstLabel n) = -(1 / 4) := by
  have h0 : vertexCoeff 3 (-5 - 12 * n) = if 0 < -5 - 12 * n then -(1 / 2) else 1 / 2 :=
    vertexCoeff_three ⟨-3 - 6 * n, by ring⟩
  have h4 : vertexCoeff 3 (2 * n + 1) = if 0 < 2 * n + 1 then -(1 / 2) else 1 / 2 :=
    vertexCoeff_three ⟨n, rfl⟩
  rw [Graph.knotWeight]
  simp only [knotDegree_cableTree, Fin.prod_univ_succ, firstLabel]
  simp [vertexCoeff_one, vertexCoeff_two, h0, h4]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Their exponents. -/
theorem knotExponent_firstLabel (n : ℤ) :
    cableTree.knotExponent (firstLabel n) = cableExponent n := by
  rw [Graph.knotExponent, inv_linkingMatrix_cableTree, cableInverse, cableExponent]
  simp [mulVec, dotProduct, Fin.sum_univ_succ, firstLabel]
  ring

/-- The exponents are different. -/
theorem injective_cableExponent : Function.Injective cableExponent := by
  intro n m h
  have h1 : ((n - m : ℤ) : ℚ) * ((36 * (n + m) + 29 : ℤ) : ℚ) = 0 := by
    simp only [cableExponent] at h
    push_cast
    linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := Int.cast_eq_zero.1 h2
    omega
  · have := Int.cast_eq_zero.1 h2
    omega

/-- The series of the second node: its coefficient at `x^{k/2}` and `q^e` is the sum of the weights
of the labels with this power and exponent. -/
def IsCableSeries (φ : ℤ → HahnSeries ℚ ℚ) : Prop :=
  ∀ k e, (φ k).coeff e = 1 * ∑ᶠ l ∈ {l : Fin 9 → ℤ | cableTree.IsKnotLabel 4 l ∧
    cableTree.knotPower 4 l = k ∧ cableTree.knotExponent l + 0 = e}, cableTree.knotWeight 4 l

variable {φ : ℤ → HahnSeries ℚ ℚ}

/-- The exponents of the first coefficient. -/
theorem mem_range_of_coeff_ne_zero (hφ : IsCableSeries φ) {e : ℚ} (he : (φ 1).coeff e ≠ 0) :
    e ∈ Set.range cableExponent := by
  rw [hφ, one_mul] at he
  obtain ⟨l, ⟨hl, hp, hle⟩, hw⟩ := exists_ne_zero_of_finsum_mem_ne_zero he
  obtain ⟨n, rfl⟩ := exists_eq_firstLabel hl hp hw
  exact ⟨n, by rw [← hle, add_zero, knotExponent_firstLabel]⟩

/-- **The first coefficient.** -/
theorem coeff_cableExponent (hφ : IsCableSeries φ) (n : ℤ) :
    (φ 1).coeff (cableExponent n) = -(1 / 4) := by
  rw [hφ, one_mul, finsum_mem_def, finsum_eq_single _ (firstLabel n)]
  · rw [Set.indicator_of_mem, knotWeight_firstLabel]
    exact ⟨(isKnotLabel_firstLabel n).1, (isKnotLabel_firstLabel n).2, by
      rw [add_zero, knotExponent_firstLabel]⟩
  · intro l hne
    by_contra hc
    obtain ⟨⟨hl, hp, hle⟩, hw⟩ := Set.indicator_apply_ne_zero.1 hc
    obtain ⟨m, rfl⟩ := exists_eq_firstLabel hl hp hw
    rw [add_zero, knotExponent_firstLabel] at hle
    exact hne (by rw [injective_cableExponent hle])

/-- The powers of `q` in the first coefficient have a sum. -/
theorem summable_exp_cableExponent {h : ℝ} (hh : h < 0) :
    Summable fun n : ℤ => Real.exp (cableExponent n * h) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 (T := -7 * h / Real.pi)
    (div_pos (by linarith) Real.pi_pos) 0).of_nonneg_of_le (fun n => (Real.exp_pos _).le)
    fun n => ?_
  rw [pow_zero, one_mul, Real.exp_le_exp, cableExponent]
  have h1 : (-(n : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have : -n ≤ n ^ 2 := by nlinarith [sq_nonneg (n + 1), Int.le_self_sq (-n)]
    exact_mod_cast this
  have h2 : -Real.pi * (-7 * h / Real.pi * (n : ℝ) ^ 2 - 2 * 0 * |n|) = 7 * (n : ℝ) ^ 2 * h := by
    field_simp
    ring
  rw [h2]
  push_cast
  nlinarith

/-- The first coefficient converges for `0 < q < 1`. -/
theorem hasSum_first (hφ : IsCableSeries φ) {h : ℝ} (hh : h < 0) :
    HasSum (fun e : ℚ => ((φ 1).coeff e : ℝ) * Real.exp (e * h))
      (-(1 / 4) * ∑' n : ℤ, Real.exp (cableExponent n * h)) := by
  refine (injective_cableExponent.hasSum_iff fun e he => ?_).1 ?_
  · by_contra hc
    exact he (mem_range_of_coeff_ne_zero hφ fun h0 => hc (by rw [h0, Rat.cast_zero, zero_mul]))
  · have e : (fun e : ℚ => ((φ 1).coeff e : ℝ) * Real.exp (e * h)) ∘ cableExponent =
        fun n => -(1 / 4) * Real.exp (cableExponent n * h) := funext fun n => by
      rw [Function.comp_apply, coeff_cableExponent hφ]
      push_cast
      ring
    rw [e]
    exact (summable_exp_cableExponent hh).hasSum.mul_left _

/-- **The first coefficient diverges** as `q` goes to `1` from below. -/
theorem tendsto_first (hφ : IsCableSeries φ) :
    Tendsto (GukovManolescu.evalExp (φ 1) : ℝ → ℝ) (𝓝[<] 0) atBot := by
  refine tendsto_atBot.2 fun b => ?_
  obtain ⟨J, hJ⟩ := exists_nat_gt (-4 * b)
  have hlim : Tendsto (fun h : ℝ => ∑ j ∈ Finset.range J, Real.exp (cableExponent j * h))
      (𝓝[<] 0) (𝓝 J) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp
  filter_upwards [hlim.eventually_const_lt hJ, self_mem_nhdsWithin] with h h1 h2
  rw [GukovManolescu.evalExp_eq_tsum_exp, (hasSum_first hφ h2).tsum_eq]
  have h3 := (summable_exp_cableExponent h2).sum_le_tsum
    ((Finset.range J).map ⟨fun j : ℕ => (j : ℤ), Nat.cast_injective⟩)
    fun i _ => (Real.exp_pos _).le
  rw [Finset.sum_map] at h3
  simp only [Function.Embedding.coeFn_mk] at h3
  linarith

end Checks.CableSeries

end
