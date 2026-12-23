/-
Intersection numbers of cotangent classes are not negative, and some are positive.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.Vertex
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Dimension
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.StringEquation
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.MarkedGraphs
import Canon.Lemmas.Homfly.FangZong.DivisorEquation
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Open invariants of degree zero that do not vanish

All summands of the Virasoro recursion are non-negative, so each moduli space of stable curves with
a marked point has a positive intersection number.  The vertex of a torus-knot brane is a polynomial
in the windings with these numbers in its top degree, so in every genus and for every number of
boundaries some invariant of degree zero is not zero.

## Main results

* `Checks.TorusKnotMirror.psiNumber_pos`: a positive intersection number.
* `Checks.TorusKnotMirror.exists_openInvariant_ne_zero`: an invariant that is not zero.
-/

noncomputable section

namespace Checks.TorusKnotMirror

open Finset GromovWitten GromovWitten.TorusKnotBrane

/-- The right side of the recursion is not negative for numbers that are not. -/
theorem psiStep_nonneg {F : ℕ → Multiset ℕ → ℚ} (hF : ∀ g d, 0 ≤ F g d) (g : ℕ) (d : Multiset ℕ) :
    0 ≤ psiStep F g d := by
  have hm : ∀ {α : Type} (s : Multiset α) (f : α → ℚ), (∀ x, 0 ≤ f x) → 0 ≤ (s.map f).sum :=
    fun s f hf => Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hf y
  unfold psiStep
  refine div_nonneg (add_nonneg (hm _ _ fun j => ?_) (mul_nonneg (by norm_num)
    (sum_nonneg fun a _ => mul_nonneg (by positivity) (add_nonneg ?_
      (sum_nonneg fun g' _ => hm _ _ fun p => mul_nonneg (hF _ _) (hF _ _)))))) (by positivity)
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (hF _ _)
  · split_ifs
    · exact hF _ _
    · exact le_rfl

/-- **The intersection numbers are not negative.** -/
theorem psiNumber_nonneg (g : ℕ) (d : Multiset ℕ) : 0 ≤ psiNumber g d := by
  suffices h : ∀ N g d, 0 ≤ psiNumberAux N g d from h _ g d
  intro N
  induction N with
  | zero => exact fun g d => le_rfl
  | succ N ih =>
    intro g d
    rw [psiNumberAux_succ]
    split_ifs
    exacts [by norm_num, by norm_num, psiStep_nonneg ih g d, le_rfl]

/-- The string equation with a single exponent that is not zero. -/
theorem psiNumber_cons_replicate_succ (g k n : ℕ) :
    psiNumber g ((k + 1) ::ₘ Multiset.replicate (n + 1) 0) =
      psiNumber g (k ::ₘ Multiset.replicate n 0) := by
  have h : (k + 1) ::ₘ Multiset.replicate n 0 ≠ 0 ::ₘ {0} := fun h => by
    have := h ▸ Multiset.mem_cons_self (k + 1) (Multiset.replicate n 0)
    simp at this
  rw [Multiset.replicate_succ, Multiset.cons_swap, psiNumber_zero_cons, loweredSum, stringDefect]
  simp [h]

/-- The intersection number of one point is positive. -/
theorem psiNumber_singleton_pos (g : ℕ) : 0 < psiNumber (g + 1) {3 * g + 1} := by
  induction g with
  | zero =>
    rw [psiNumber_one_one]
    norm_num
  | succ g ih =>
    have h0 : 0 < psiNumber (g + 1) (0 ::ₘ (3 * g + 2) ::ₘ 0) := by
      rw [Multiset.cons_swap]
      exact ih.trans_eq (psiNumber_cons_replicate_succ (g + 1) (3 * g + 1) 0).symm
    rw [psiNumber_eq _ _ (by simp) (by simp; omega) (by simp) (by simp), psiStep]
    refine div_pos (add_pos_of_nonneg_of_pos (by simp) (mul_pos (by norm_num)
      (sum_pos' (fun a _ => mul_nonneg (by positivity) (add_nonneg ?_ (sum_nonneg fun g' _ => ?_)))
        ⟨0, by simp, mul_pos (by positivity) (add_pos_of_pos_of_nonneg ?_
          (sum_nonneg fun g' _ => ?_))⟩))) (by positivity)
    · simp [psiNumber_nonneg]
    · simp [psiNumber_nonneg, mul_nonneg]
    · simpa [show 3 * (g + 1) + 1 - 2 = 3 * g + 2 by omega] using h0
    · simp [psiNumber_nonneg, mul_nonneg]

/-- **A positive intersection number** on every moduli space with a marked point. -/
theorem psiNumber_pos {g n : ℕ} (h : 2 < 2 * g + (n + 1)) :
    0 < psiNumber g ((3 * g + n - 2) ::ₘ Multiset.replicate n 0) := by
  induction n with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    exact psiNumber_singleton_pos g
  | succ n ih =>
    rcases Nat.lt_or_ge 2 (2 * g + (n + 1)) with h2 | h2
    · rw [show 3 * g + (n + 1) - 2 = 3 * g + n - 2 + 1 by omega, psiNumber_cons_replicate_succ]
      exact ih h2
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 1 := by omega
      rw [psiNumber_zero_three _ (by simp) (by simp)]
      norm_num

/-- In the top dimension the three classes `Λ^∨` contribute only the product of the weights. -/
theorem hodgeIntegral_prod_dual_top (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → ℚ)
    (hd : d.sum + 3 = 3 * g + d.card) :
    hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)) = (∏ i, w i) ^ g * psiIntegral g d := by
  have h1 : hodgeIntegral g d (MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 0) =
      psiIntegral g d := by
    rw [mul_assoc, hodgeIntegral_X_zero_mul, hodgeIntegral_X_zero_mul,
      ← mul_one (MvPolynomial.X 0), hodgeIntegral_X_zero_mul, hodgeIntegral_one]
    rfl
  have h2 : ∀ i j k : ℕ, i + j + k ≠ 0 → hodgeIntegral g d
      (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k : MvPolynomial ℕ ℚ) = 0 :=
    fun i j k h => hodgeIntegral_eq_zero g d (isWeightedHomogeneous_X_mul_X_mul_X i j k) (by omega)
  rw [hodgeIntegral_prod_dualHodgePolynomial_eq_sum, sum_eq_single 0
    (fun i _ hi => sum_eq_zero fun j _ => sum_eq_zero fun k _ => by
      rw [h2 _ _ _ (by omega), mul_zero]) (by simp), sum_eq_single 0
    (fun i _ hi => sum_eq_zero fun j _ => by rw [h2 _ _ _ (by omega), mul_zero])
    (by simp), sum_eq_single 0 (fun i _ hi => by rw [h2 _ _ _ (by omega), mul_zero]) (by simp), h1]
  simp [Fin.prod_univ_three, mul_pow]

/-- The vertex polynomial of a stable vertex is not zero. -/
theorem vertexPolynomial_ne_zero {g n : ℕ} (h : 2 < 2 * g + (n + 1)) {w : Fin 3 → ℚ}
    (hw : ∏ i, w i ≠ 0) : vertexPolynomial g w (n + 1) ≠ 0 := by
  set k : Fin (n + 1) → ℕ := Fin.cons (3 * g + n - 2) 0 with hk
  have hval : univ.val.map k = (3 * g + n - 2) ::ₘ Multiset.replicate n 0 := by
    simp [hk, Fin.univ_succ, Function.comp_def]
    rfl
  have hc : (vertexPolynomial g w (n + 1)).coeff (Finsupp.equivFunOnFinite.symm k) =
      hodgeIntegral g (univ.val.map k) (∏ i, dualHodgePolynomial g (w i)) := by
    rw [vertexPolynomial, MvPolynomial.coeff_sum, sum_eq_single k]
    · simp
    · intro b _ hb
      rw [MvPolynomial.coeff_monomial,
        if_neg fun e => hb (Finsupp.equivFunOnFinite.symm.injective e)]
    · refine fun hn => absurd (Fintype.mem_piFinset.2 fun i => mem_range.2 ?_) hn
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hk]
        omega
      · simp [hk]
  intro h0
  rw [h0, MvPolynomial.coeff_zero, hval, hodgeIntegral_prod_dual_top _ _ _ (by simp; omega)] at hc
  rw [psiIntegral_eq_psiNumber] at hc
  exact mul_ne_zero (pow_ne_zero _ hw) (psiNumber_pos h).ne' hc.symm

/-- **In every genus and for every number of boundaries** some open invariant of degree zero is
not zero. -/
theorem exists_openInvariant_ne_zero {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {g n : ℕ}
    (h : 2 < 2 * g + (n + 1)) :
    ∃ μ : Fin (n + 1) → ℕ, (∀ i, 0 < μ i) ∧ openInvariant P Q g 0 μ ≠ 0 := by
  have hw : ∏ i, tangentWeights P Q 0 i ≠ 0 := by
    have h0 : tangentWeights P Q 0 0 ≠ 0 := neg_ne_zero.2 (by positivity)
    rw [Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero h0 (Nat.cast_ne_zero.2 hP.ne')) (Nat.cast_ne_zero.2 hQ.ne')
  obtain ⟨μ, hμ, he⟩ : ∃ μ : Fin (n + 1) → ℕ, (∀ i, 0 < μ i) ∧
      MvPolynomial.eval (fun i => (μ i : ℚ)) (vertexPolynomial g (tangentWeights P Q 0) (n + 1)) ≠
        0 := by
    by_contra hcon
    push Not at hcon
    refine vertexPolynomial_ne_zero h hw (MvPolynomial.funext_set
      (s := fun _ => Set.range fun m : ℕ => ((m + 1 : ℕ) : ℚ))
      (fun _ => Set.infinite_range_of_injective fun a b hab => by simpa using hab) fun x hx => ?_)
    choose m hm using fun i => hx i trivial
    rw [map_zero, ← hcon (fun i => m i + 1) fun i => Nat.succ_pos _]
    exact congrArg (fun y => MvPolynomial.eval y _) (funext fun i => (hm i).symm)
  have hd : ∀ j, diskFactor P Q (μ j) ≠ 0 := fun j =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.2 fun m hm => by
      rw [mem_Icc] at hm
      exact Nat.cast_ne_zero.2 (by omega))) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  refine ⟨μ, hμ, ?_⟩
  rw [openInvariant_nil hP hQ g 0 hμ]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun j _ => hd j) ?_
  rw [FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_disc,
    FurtherTheory.TorusKnotBrane.weightsAt_one, List.map_nil, List.map_nil, List.prod_nil, mul_one,
    Multiset.coe_nil, vertex_eq_polynomial_of_stable _ _ _ h]
  simp only [one_div, inv_inv]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hw) (prod_ne_zero_iff.2 fun j _ =>
    Nat.cast_ne_zero.2 (hμ j).ne')) he

end Checks.TorusKnotMirror
