/-
Rules for the wrong bonds, and a witness who has seen a part of the bonds.
-/
import Canon.Lemmas.FerromagneticPoint.Degradation
import Mathlib.Logic.Function.DependsOn

/-!
# Gluing of rules by a witness

A *rule* decides between two alternatives from what the bonds of a network show.  It is described by
a function `F` of the wrong bonds `c`, the probability of a wrong decision: if `g` leads from one
alternative to the other then `F c + F (c + g) ≥ 1`.  The mean of `F` is the error of the rule.

A witness has seen a part `H` of the bonds only and gives a sample of the posterior.  Where the
witness and the truth agree along suitable paths, the truth may be replaced by the sample on one
side of these paths, so that rules for windows that overlap in `H` can be put together to a rule for
their union.

## Main definitions

* `ComparisonTheorems.RandomBond.noiseMean`: the mean of a function of the wrong bonds.
* `ComparisonTheorems.RandomBond.witnessMean`: the mean of a function of the wrong bonds and of the
  difference between the truth and the sample of a witness.

## Main results

* `ComparisonTheorems.RandomBond.witnessMean_exchange_le`: the truth and the sample can be exchanged.
* `ComparisonTheorems.RandomBond.witnessMean_le_two_mul`: what a rule says about the witness.
* `ComparisonTheorems.RandomBond.exists_rule_of_witness`: gluing of rules.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {V E : Type*}

/-- The noise for a witness who has seen the bonds in `H` only. -/
noncomputable def seen (p : E → ℝ) (H : Set E) (e : E) : ℝ :=
  if e ∈ H then p e else 1 / 2

variable [Fintype E] [DecidableEq E]

/-- The mean of a function of the wrong bonds. -/
noncomputable def noiseMean (p : E → ℝ) (F : (E → ZMod 2) → ℝ) : ℝ :=
  ∑ c, noise p c * F c

variable [Fintype V] [DecidableEq V]

/-- The mean of a function `Φ` of the wrong bonds and of the difference `τ` between the truth and a
sample of the posterior given the bonds in `H`. -/
noncomputable def witnessMean (ends : E → V × V) (p : E → ℝ) (H : Set E)
    (Φ : (E → ZMod 2) → (V → ZMod 2) → ℝ) : ℝ :=
  noiseMean p fun c => (∑ τ, noise (seen p H) (c + cut ends τ) * Φ c τ) /
    ∑ τ : V → ZMod 2, noise (seen p H) (c + cut ends τ)

variable {ends : E → V × V} {p : E → ℝ} {H : Set E} {F : (E → ZMod 2) → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The noise is positive. -/
theorem noise_pos (h : ∀ e, 0 < p e ∧ p e < 1) (c : E → ZMod 2) : 0 < noise p c :=
  prod_pos fun e _ => by split_ifs <;> linarith [h e]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The noise that a witness sees. -/
theorem seen_mem (h : ∀ e, 0 < p e ∧ p e < 1) (H : Set E) (e : E) :
    0 < seen p H e ∧ seen p H e < 1 := by
  unfold seen
  split_ifs
  exacts [h e, by norm_num]

omit [Fintype V] [DecidableEq V] in
/-- The mean is monotone. -/
theorem noiseMean_mono (h : ∀ e, 0 < p e ∧ p e < 1) {F F' : (E → ZMod 2) → ℝ}
    (hF : ∀ c, F c ≤ F' c) : noiseMean p F ≤ noiseMean p F' :=
  sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hF c) (noise_pos h c).le

omit [Fintype V] [DecidableEq V] in
/-- The mean of a nonnegative function. -/
theorem noiseMean_nonneg (h : ∀ e, 0 < p e ∧ p e < 1) (hF : ∀ c, 0 ≤ F c) : 0 ≤ noiseMean p F :=
  sum_nonneg fun c _ => mul_nonneg (noise_pos h c).le (hF c)

omit [DecidableEq E] in
/-- The weight of the posterior of the witness. -/
theorem sum_seen_pos (h : ∀ e, 0 < p e ∧ p e < 1) (H : Set E) (c : E → ZMod 2) :
    0 < ∑ τ, noise (seen p H) (c + cut ends τ) :=
  sum_pos (fun _ _ => noise_pos (seen_mem h H) _) univ_nonempty

/-- The mean is monotone. -/
theorem witnessMean_mono (h : ∀ e, 0 < p e ∧ p e < 1) {Φ Φ' : (E → ZMod 2) → (V → ZMod 2) → ℝ}
    (hΦ : ∀ c τ, Φ c τ ≤ Φ' c τ) : witnessMean ends p H Φ ≤ witnessMean ends p H Φ' :=
  noiseMean_mono h fun c => div_le_div_of_nonneg_right (sum_le_sum fun τ _ =>
    mul_le_mul_of_nonneg_left (hΦ c τ) (noise_pos (seen_mem h H) _).le) (sum_seen_pos h H c).le

/-- The mean is additive. -/
theorem witnessMean_add (Φ Φ' : (E → ZMod 2) → (V → ZMod 2) → ℝ) :
    witnessMean ends p H (fun c τ => Φ c τ + Φ' c τ) =
      witnessMean ends p H Φ + witnessMean ends p H Φ' := by
  simp only [witnessMean, noiseMean, mul_add, sum_add_distrib, add_div]

/-- The mean is additive. -/
theorem witnessMean_sum {J : Type*} (s : Finset J) (Φ : J → (E → ZMod 2) → (V → ZMod 2) → ℝ) :
    witnessMean ends p H (fun c τ => ∑ j ∈ s, Φ j c τ) = ∑ j ∈ s, witnessMean ends p H (Φ j) := by
  induction s using Finset.induction_on with
  | empty => simp [witnessMean, noiseMean]
  | insert j s hj ih => simp only [sum_insert hj, witnessMean_add, ih]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- If `g` changes a bond of `H` by zero or by the cut of `τ`, and no other bond, then the joint
weight of the truth and of the sample does not change. -/
theorem noise_mul_seen (τ : V → ZMod 2) {g : E → ZMod 2}
    (hg : ∀ e ∈ H, g e = 0 ∨ g e = cut ends τ e) (hg' : ∀ e ∉ H, g e = 0) (c : E → ZMod 2) :
    noise p (c + g) * noise (seen p H) (c + g + cut ends τ) =
      noise p c * noise (seen p H) (c + cut ends τ) := by
  simp only [noise, ← prod_mul_distrib, Pi.add_apply]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ H
  · rcases hg e he with h | h
    · simp only [h, add_zero]
    · simp only [seen, if_pos he, h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      ring
  · simp only [hg' e he, add_zero]

/-- **Exchange.** If `χ τ` is constant on the bonds outside `H` that the rule `F` looks at, and
changes a bond of `H` by zero or by the cut of `τ`, then the rule does not notice that the truth is
turned over on `χ τ`. -/
theorem witnessMean_exchange_le (h : ∀ e, 0 < p e ∧ p e < 1) {Q : Set E} (hF : ∀ c, 0 ≤ F c)
    (hQ : DependsOn F Q) {N : Set (V → ZMod 2)} {χ : (V → ZMod 2) → V → ZMod 2}
    (hχ : ∀ τ ∈ N, ∀ e ∈ H, cut ends (χ τ) e = 0 ∨ cut ends (χ τ) e = cut ends τ e)
    (hχ' : ∀ τ ∈ N, ∀ e ∈ Q, e ∉ H → cut ends (χ τ) e = 0) :
    witnessMean ends p H (fun c τ => if τ ∈ N then F (c + cut ends (χ τ)) else 0) ≤
      noiseMean p F := by
  -- the change of the bonds of `H`
  set g : (V → ZMod 2) → E → ZMod 2 := fun τ e => if e ∈ H then cut ends (χ τ) e else 0 with hg
  have hFg : ∀ τ ∈ N, ∀ c, F (c + cut ends (χ τ)) = F (c + g τ) := fun τ hτ c => hQ fun e he => by
    by_cases he' : e ∈ H
    · simp [hg, he']
    · simp [hg, he', hχ' τ hτ e he he']
  have hZ : ∀ τ c, ∑ s, noise (seen p H) (c + g τ + cut ends s) =
      ∑ s, noise (seen p H) (c + cut ends s) := fun τ c => by
    refine Fintype.sum_equiv (Equiv.addRight (χ τ)) _ _ fun s => prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ H
    · have : (c + g τ + cut ends s) e = (c + cut ends (s + χ τ)) e := by
        simp only [hg, Pi.add_apply, if_pos he, map_add]
        ring
      rw [this]
      rfl
    · simp only [seen, if_neg he]
      norm_num
  have hw := sum_seen_pos (ends := ends) h H
  have h1 : ∀ τ, ∑ c, noise p c * (noise (seen p H) (c + cut ends τ) *
        (if τ ∈ N then F (c + cut ends (χ τ)) else 0) / ∑ s, noise (seen p H) (c + cut ends s)) ≤
      ∑ c, noise p c * (noise (seen p H) (c + cut ends τ) * F c /
        ∑ s, noise (seen p H) (c + cut ends s)) := fun τ => by
    by_cases hτ : τ ∈ N
    · refine (Fintype.sum_equiv (Equiv.addRight (g τ)) _ _ fun c => ?_).le
      have h2 := noise_mul_seen (p := p) (ends := ends) τ (g := g τ)
        (fun e he => by simpa only [hg, if_pos he] using hχ τ hτ e he) (fun e he => if_neg he) c
      simp only [if_pos hτ, hFg τ hτ, Equiv.coe_addRight, hZ]
      rw [mul_div_assoc', mul_div_assoc', ← mul_assoc, ← mul_assoc, h2]
    · simp only [if_neg hτ, mul_zero, zero_div, sum_const_zero]
      exact sum_nonneg fun c _ => mul_nonneg (noise_pos h c).le
        (div_nonneg (mul_nonneg (noise_pos (seen_mem h H) _).le (hF c)) (hw c).le)
  have h3 : ∀ Φ : (E → ZMod 2) → (V → ZMod 2) → ℝ, witnessMean ends p H Φ =
      ∑ τ, ∑ c, noise p c * (noise (seen p H) (c + cut ends τ) * Φ c τ /
        ∑ s, noise (seen p H) (c + cut ends s)) := fun Φ => by
    rw [sum_comm]
    simp only [witnessMean, noiseMean, sum_div, mul_sum]
  rw [h3]
  refine (sum_le_sum fun τ _ => h1 τ).trans_eq ?_
  rw [← h3 fun c _ => F c, witnessMean, noiseMean, noiseMean]
  exact sum_congr rfl fun c _ => by rw [← sum_mul, mul_div_cancel_left₀ _ (hw c).ne']

/-- If the rule `F` sees the exchange whenever the difference between the truth and the sample lies
in `D`, then it lies there at most twice as often as the rule is wrong. -/
theorem witnessMean_le_two_mul (h : ∀ e, 0 < p e ∧ p e < 1) {Q : Set E} (hF : ∀ c, 0 ≤ F c)
    (hQ : DependsOn F Q) {D : Set (V → ZMod 2)} {χ : (V → ZMod 2) → V → ZMod 2}
    (hχ : ∀ τ ∈ D, ∀ e ∈ H, cut ends (χ τ) e = 0 ∨ cut ends (χ τ) e = cut ends τ e)
    (hχ' : ∀ τ ∈ D, ∀ e ∈ Q, e ∉ H → cut ends (χ τ) e = 0)
    (hD : ∀ τ ∈ D, ∀ c, 1 ≤ F c + F (c + cut ends (χ τ))) :
    witnessMean ends p H (fun _ τ => if τ ∈ D then 1 else 0) ≤ 2 * noiseMean p F := by
  have h1 := witnessMean_exchange_le (ends := ends) (H := H) (N := D) (χ := fun _ => 0) h hF hQ
    (fun _ _ _ _ => .inl (by simp)) fun _ _ _ _ _ => by simp
  have h2 := witnessMean_exchange_le h hF hQ hχ hχ'
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← witnessMean_add]
  refine witnessMean_mono h fun c τ => ?_
  by_cases hτ : τ ∈ D
  · simpa [hτ] using hD τ hτ c
  · simp [hτ]

/-- **Gluing by a witness.** The rules `F j` look at the bonds in `Q j`.  Let `N` be a set of
differences `τ` between the truth and a sample of a witness for the bonds in `H`, for which the
truth can be exchanged with the sample on `χ j τ` before the rule `F j` is asked.  If one of the
rules sees an alternative whenever two configurations with good differences to the sample differ by
`z`, then there is a rule for the alternatives `z`, and its error is at most the sum of the errors
of the given rules and of the probability of a bad difference. -/
theorem exists_rule_of_witness (h : ∀ e, 0 < p e ∧ p e < 1) {J : Type*} [Fintype J]
    {F : J → (E → ZMod 2) → ℝ} {Q : J → Set E} (hF : ∀ j c, 0 ≤ F j c)
    (hQ : ∀ j, DependsOn (F j) (Q j)) {N : Set (V → ZMod 2)} {χ : J → (V → ZMod 2) → V → ZMod 2}
    (hχ : ∀ j, ∀ τ ∈ N, ∀ e ∈ H, cut ends (χ j τ) e = 0 ∨ cut ends (χ j τ) e = cut ends τ e)
    (hχ' : ∀ j, ∀ τ ∈ N, ∀ e ∈ Q j, e ∉ H → cut ends (χ j τ) e = 0)
    {X : Set ((E → ZMod 2) × (V → ZMod 2))} (hX : ∀ z ∈ X, ∀ e ∈ H, z.1 e = cut ends z.2 e)
    (hN : ∀ z ∈ X, ∀ τ ∈ N, τ + z.2 ∈ N → ∃ j, ∀ c,
      1 ≤ F j (c + cut ends (χ j τ)) + F j (c + z.1 + cut ends (χ j (τ + z.2)))) :
    ∃ F' : (E → ZMod 2) → ℝ, (∀ c, 0 ≤ F' c) ∧ DependsOn F' (H ∪ ⋃ j, Q j) ∧
      (∀ z ∈ X, ∀ c, 1 ≤ F' c + F' (c + z.1)) ∧
      noiseMean p F' ≤ ∑ j, noiseMean p (F j) +
        witnessMean ends p H fun _ τ => if τ ∈ N then 0 else 1 := by
  have hw := sum_seen_pos (ends := ends) h H
  -- the sum of the wrong decisions
  set Φ : (E → ZMod 2) → (V → ZMod 2) → ℝ := fun c τ =>
    ∑ j, (if τ ∈ N then F j (c + cut ends (χ j τ)) else 0) + if τ ∈ N then 0 else 1 with hΦ
  have hΦ0 : ∀ c τ, 0 ≤ Φ c τ := fun c τ => by
    refine add_nonneg (sum_nonneg fun j _ => ?_) ?_ <;> split_ifs
    exacts [hF _ _, le_rfl, le_rfl, zero_le_one]
  have hΦ1 : ∀ z ∈ X, ∀ c τ, 1 ≤ Φ c τ + Φ (c + z.1) (τ + z.2) := fun z hz c τ => by
    by_cases hτ : τ ∈ N
    · by_cases hτ' : τ + z.2 ∈ N
      · obtain ⟨j, hj⟩ := hN z hz τ hτ hτ'
        simp only [hΦ, if_pos hτ, if_pos hτ', add_zero]
        exact (hj c).trans (add_le_add
          (single_le_sum (f := fun j => F j (c + cut ends (χ j τ))) (fun _ _ => hF _ _)
            (mem_univ j))
          (single_le_sum (f := fun j => F j (c + z.1 + cut ends (χ j (τ + z.2))))
            (fun _ _ => hF _ _) (mem_univ j)))
      · have := hΦ0 c τ
        have : Φ (c + z.1) (τ + z.2) = 1 := by simp [hΦ, hτ']
        linarith
    · have := hΦ0 (c + z.1) (τ + z.2)
      have : Φ c τ = 1 := by simp [hΦ, hτ]
      linarith
  refine ⟨fun c => (∑ τ, noise (seen p H) (c + cut ends τ) * Φ c τ) /
    ∑ τ, noise (seen p H) (c + cut ends τ), fun c => div_nonneg (sum_nonneg fun τ _ =>
      mul_nonneg (noise_pos (seen_mem h H) _).le (hΦ0 c τ)) (hw c).le, ?_, fun z hz c => ?_, ?_⟩
  · -- the new rule looks at the bonds in `H` and in the sets `Q j`
    intro c c' hc
    have h1 : ∀ τ, noise (seen p H) (c + cut ends τ) = noise (seen p H) (c' + cut ends τ) :=
      fun τ => prod_congr rfl fun e _ => by
        by_cases he : e ∈ H
        · simp only [Pi.add_apply, hc e (.inl he)]
        · simp only [seen, if_neg he]
          norm_num
    have h2 : ∀ τ, Φ c τ = Φ c' τ := fun τ => by
      refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
      have : F j (c + cut ends (χ j τ)) = F j (c' + cut ends (χ j τ)) := hQ j fun e he => by
        rw [Pi.add_apply, Pi.add_apply, hc e (.inr (Set.mem_iUnion.2 ⟨j, he⟩))]
      rw [this]
    simp only [h1, h2]
  · -- two configurations that differ by `z` can be compared with the same sample
    have h1 : ∀ τ, noise (seen p H) (c + z.1 + cut ends (τ + z.2)) =
        noise (seen p H) (c + cut ends τ) := fun τ => prod_congr rfl fun e _ => by
      by_cases he : e ∈ H
      · have : (c + z.1 + cut ends (τ + z.2)) e = (c + cut ends τ) e := by
          simp only [map_add, Pi.add_apply, hX z hz e he]
          linear_combination CharTwo.add_self_eq_zero (cut ends z.2 e)
        rw [this]
      · simp only [seen, if_neg he]
        norm_num
    have h2 : ∑ τ, noise (seen p H) (c + z.1 + cut ends τ) =
        ∑ τ, noise (seen p H) (c + cut ends τ) := by
      rw [← Equiv.sum_comp (Equiv.addRight z.2)]
      exact sum_congr rfl fun τ _ => h1 τ
    have h3 : ∑ τ, noise (seen p H) (c + z.1 + cut ends τ) * Φ (c + z.1) τ =
        ∑ τ, noise (seen p H) (c + cut ends τ) * Φ (c + z.1) (τ + z.2) := by
      rw [← Equiv.sum_comp (Equiv.addRight z.2)]
      exact sum_congr rfl fun τ _ => by rw [Equiv.coe_addRight, h1]
    simp only [h2, h3]
    rw [← add_div, ← sum_add_distrib, le_div_iff₀ (hw c), one_mul]
    refine sum_le_sum fun τ _ => ?_
    rw [← mul_add]
    exact le_mul_of_one_le_right (noise_pos (seen_mem h H) _).le (hΦ1 z hz c τ)
  · refine le_of_eq_of_le (witnessMean_add _ _) (add_le_add ?_ le_rfl)
    rw [witnessMean_sum]
    exact sum_le_sum fun j _ => witnessMean_exchange_le h (hF j) (hQ j) (hχ j) (hχ' j)

end ComparisonTheorems.RandomBond
