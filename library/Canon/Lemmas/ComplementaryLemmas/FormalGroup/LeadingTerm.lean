import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalEquation

/-!
# Leading terms of differences

If the tuples `f ≡ g ≡ X` modulo degree `2` agree in degrees below `N`, and `f(φ)`, `g(ψ)` agree in
degrees below `N`, then so do `φ` and `ψ`, and their difference in degree `N` is the degree `N` part
of `f(φ) - g(ψ) - (f - g)(ψ)`, which sees only the linear part of `ψ`.
-/

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {κ τ R : Type*} [CommRing R] {N : ℕ}

/-- Products gain degrees of congruence from the orders of the factors. -/
theorem modEqDegree_mul_of_order {a b : ℕ} {u u' v v' : MvPowerSeries τ R}
    (hu : ModEqDegree (a + 1) u u') (hv : ModEqDegree (b + 1) v v') (hu0 : ModEqDegree a u 0)
    (hv0 : ModEqDegree b v 0) : ModEqDegree (a + b + 1) (u * v) (u' * v') := by
  classical
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hd : x.1.degree + x.2.degree = n.degree := by rw [← map_add, mem_antidiagonal.1 hx]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [← hu _ (by omega), hu0 _ h1, map_zero, zero_mul, zero_mul]
  rcases lt_or_ge x.2.degree b with h2 | h2
  · rw [← hv _ (by omega), hv0 _ h2, map_zero, mul_zero, mul_zero]
  rw [hu _ (by omega), hv _ (by omega)]

variable {φ ψ : κ → MvPowerSeries τ R}

/-- The part of degree `|n|` of the monomial `φⁿ` sees only the linear part of `φ`. -/
theorem modEqDegree_prod_of_linear (h : ∀ j, ModEqDegree 2 (φ j) (ψ j))
    (hφ : ∀ j, constantCoeff (φ j) = 0) (n : κ →₀ ℕ) :
    ModEqDegree (n.degree + 1) (n.prod fun s e ↦ φ s ^ e) (n.prod fun s e ↦ ψ s ^ e) := by
  have h0 (n : κ →₀ ℕ) : ModEqDegree n.degree (n.prod fun s e ↦ φ s ^ e) 0 := fun e he ↦ by
    rw [coeff_prod_pow_eq_zero hφ he, map_zero]
  induction n using Finsupp.induction_linear with
  | zero => exact fun _ _ ↦ rfl
  | add f g hf hg =>
    have hadd (χ : κ → MvPowerSeries τ R) : ((f + g).prod fun s e ↦ χ s ^ e) =
        (f.prod fun s e ↦ χ s ^ e) * g.prod fun s e ↦ χ s ^ e := by
      classical
      exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _
    rw [hadd, hadd, map_add]
    exact modEqDegree_mul_of_order hf hg (h0 f) (h0 g)
  | single a k =>
    have hs (χ : κ → MvPowerSeries τ R) (k : ℕ) :
        ((Finsupp.single a k).prod fun s e ↦ χ s ^ e) = χ a ^ k :=
      Finsupp.prod_single_index (pow_zero _)
    rw [hs, hs, Finsupp.degree_single]
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact fun _ _ ↦ rfl
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have h1 := h0 (Finsupp.single a k)
      rw [hs, Finsupp.degree_single] at h1
      refine modEqDegree_mul_of_order ih (h a) h1 fun e he ↦ ?_
      rw [(Finsupp.degree_eq_zero_iff e).1 (by omega), coeff_zero_eq_constantCoeff_apply, hφ,
        map_zero]

section Subst

variable [Finite κ]

/-- The part of degree `N` of `δ(φ)` sees only the linear part of `φ`, if `δ` has no terms in
degrees below `N`. -/
theorem modEqDegree_subst_of_order {δ : MvPowerSeries κ R} (hδ : ModEqDegree N δ 0)
    (h : ∀ j, ModEqDegree 2 (φ j) (ψ j)) (hφ : ∀ j, constantCoeff (φ j) = 0)
    (hψ : ∀ j, constantCoeff (ψ j) = 0) : ModEqDegree (N + 1) (δ.subst φ) (δ.subst ψ) := by
  intro e he
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hφ),
    coeff_subst (hasSubst_of_constantCoeff_zero hψ)]
  refine finsum_congr fun n ↦ ?_
  rcases lt_or_ge n.degree N with hn | hn
  · rw [hδ n hn, map_zero, zero_smul, zero_smul]
  · rw [modEqDegree_prod_of_linear h hφ n e (by omega)]

end Subst

variable [Fintype κ] {f g : κ → MvPowerSeries κ R}

/-- The difference of `φ` and `ψ` in degrees at most `N`, if `f ≡ g` and `f(φ) ≡ g(ψ)` modulo degree
`N`. -/
theorem coeff_sub_of_subst (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hfg : ∀ j, ModEqDegree N (f j) (g j)) (hφ : ∀ j, constantCoeff (φ j) = 0)
    (hψ : ∀ j, constantCoeff (ψ j) = 0)
    (h : ∀ j, ModEqDegree N ((f j).subst φ) ((g j).subst ψ)) (j : κ) {e : τ →₀ ℕ}
    (he : e.degree ≤ N) : coeff e (φ j - ψ j) =
      coeff e ((f j).subst φ - (g j).subst ψ) - coeff e ((f j - g j).subst ψ) := by
  have hsub (j : κ) : (f j - g j).subst ψ = (f j).subst ψ - (g j).subst ψ :=
    subst_sub (hasSubst_of_constantCoeff_zero hψ) _ _
  have hmod (M : ℕ) (hM : M ≤ N) (j : κ) : ModEqDegree M (φ j) (ψ j) := by
    induction M generalizing j with
    | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
    | succ M ih =>
      intro n hn
      have h1 := coeff_subst_sub_subst (hf j) (ih (by omega)) hφ hψ (Nat.lt_succ_iff.1 hn)
      have h2 := h j n (by omega)
      have h3 := modEqDegree_subst_left (hfg j) hψ n (by omega)
      rw [map_sub, map_sub] at h1
      rw [← sub_eq_zero, ← h1, h2, h3, sub_self]
  rw [← coeff_subst_sub_subst (hf j) (hmod N le_rfl) hφ hψ he, hsub]
  simp only [map_sub]
  ring

end ComplementaryLemmas.FunctionalEquation
