import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LeadingTerm
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmLaw

/-!
# Formal modules whose logarithms agree in low degrees

If the logarithms `f ≡ g ≡ X` modulo degree `2` differ by `δ` in degree `N` and agree in degrees
below `N`, then `f⁻¹(f(X) + f(Y))` and `g⁻¹(g(X) + g(Y))` differ by `δ(X) + δ(Y) - δ(X + Y)` in
degree `N`, and `f⁻¹(a f(X))` and `g⁻¹(a g(X))` by `a δ(X) - δ(a X)`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The coefficients of the monomials in `X + Y`. -/
theorem coeff_prod_add_pow (n : Fin m →₀ ℕ) (e : Fin 2 × Fin m →₀ ℕ) :
    coeff e (n.prod fun l k ↦ (X (0, l) + X (1, l) : MvPowerSeries (Fin 2 × Fin m) R) ^ k) =
      if ∀ l, n l = e (0, l) + e (1, l) then ((∏ l, (n l).choose (e (0, l)) : ℕ) : R) else 0 := by
  classical
  have hmon (p : Fin m → ℕ) : (∏ l, (X (0, l) : MvPowerSeries (Fin 2 × Fin m) R) ^ p l *
      X (1, l) ^ (n l - p l) * ((n l).choose (p l) : MvPowerSeries (Fin 2 × Fin m) R)) =
      monomial (Finsupp.equivFunOnFinite.symm fun c : Fin 2 × Fin m ↦
        ![p c.2, n c.2 - p c.2] c.1) ((∏ l, (n l).choose (p l) : ℕ) : R) := by
    rw [monomial_eq', Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fintype.prod_prod_type,
      Fin.prod_univ_two, ← prod_mul_distrib, prod_mul_distrib, mul_comm, map_natCast, Nat.cast_prod]
    rfl
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp only [add_pow]
  rw [prod_univ_sum, map_sum]
  simp only [hmon, coeff_monomial]
  have hiff (p : Fin m → ℕ) (hp : p ∈ Fintype.piFinset fun l ↦ range (n l + 1)) :
      (e = Finsupp.equivFunOnFinite.symm fun c : Fin 2 × Fin m ↦ ![p c.2, n c.2 - p c.2] c.1) ↔
        (p = fun l ↦ e (0, l)) ∧ ∀ l, n l = e (0, l) + e (1, l) := by
    rw [Fintype.mem_piFinset] at hp
    refine ⟨?_, fun ⟨h, h'⟩ ↦ Finsupp.ext fun ⟨c, l⟩ ↦ ?_⟩
    · rintro rfl
      refine ⟨rfl, fun l ↦ ?_⟩
      have := mem_range.1 (hp l)
      change n l = p l + (n l - p l)
      omega
    · fin_cases c
      · exact (congrFun h l).symm
      · have := h' l
        have := congrFun h l
        change e (1, l) = n l - p l
        omega
  rw [sum_congr rfl fun p hp ↦ if_congr (hiff p hp) rfl rfl]
  split_ifs with h
  · rw [sum_eq_single (fun l ↦ e (0, l)) (fun p _ hp ↦ if_neg fun h' ↦ hp h'.1) fun hp ↦ absurd
      (Fintype.mem_piFinset.2 fun l ↦ mem_range.2 (by have := h l; omega)) hp, if_pos ⟨rfl, h⟩]
  · exact sum_eq_zero fun p _ ↦ if_neg fun hp ↦ h hp.2

/-- The coefficients of `δ(X + Y)`. -/
theorem coeff_subst_add (δ : MvPowerSeries (Fin m) R) {n : Fin m →₀ ℕ} {e : Fin 2 × Fin m →₀ ℕ}
    (h : ∀ l, n l = e (0, l) + e (1, l)) :
    coeff e (δ.subst fun l ↦ (X (0, l) + X (1, l) : MvPowerSeries (Fin 2 × Fin m) R)) =
      ((∏ l, (n l).choose (e (0, l)) : ℕ) : R) * coeff n δ := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero fun l ↦ by
    rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]), finsum_eq_single _ n fun n' hn' ↦ ?_,
    coeff_prod_add_pow, if_pos h, smul_eq_mul, mul_comm]
  rw [coeff_prod_add_pow, if_neg fun h' ↦ hn' (Finsupp.ext fun l ↦ (h' l).trans (h l).symm),
    smul_zero]

/-- `δ(X)` has no mixed terms. -/
theorem coeff_subst_X_eq_zero (δ : MvPowerSeries (Fin m) R) {c c' : Fin 2} (hc : c ≠ c')
    {e : Fin 2 × Fin m →₀ ℕ} {l : Fin m} (h : e (c', l) ≠ 0) :
    coeff e (δ.subst fun l ↦ (X (c, l) : MvPowerSeries (Fin 2 × Fin m) R)) = 0 := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_zero fun l ↦ constantCoeff_X _)]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  have hn : (n.prod fun l k ↦ (X (c, l) : MvPowerSeries (Fin 2 × Fin m) R) ^ k) =
      monomial (n.mapDomain (Prod.mk c)) 1 := by
    rw [monomial_one_eq, Finsupp.prod_mapDomain_index_inj (Prod.mk_right_injective c)]
  rw [hn, coeff_monomial, if_neg, smul_zero]
  rintro rfl
  refine h (Finsupp.mapDomain_of_notMem_range _ _ ?_)
  rintro ⟨_, hx⟩
  exact hc (congrArg Prod.fst hx)

variable {f g : Fin m → MvPowerSeries (Fin m) R} {N : ℕ}

/-- The mixed coefficients of degree `N` of the difference of two laws whose logarithms agree in
degrees below `N`. -/
theorem coeff_lawOfLog_sub (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j)) (i : Fin m)
    {n : Fin m →₀ ℕ} {e : Fin 2 × Fin m →₀ ℕ} (hn : n.degree = N)
    (h : ∀ l, n l = e (0, l) + e (1, l)) {l l' : Fin m} (hl : e (0, l) ≠ 0) (hl' : e (1, l') ≠ 0) :
    coeff e (lawOfLog f i - lawOfLog g i) =
      -(((∏ l, (n l).choose (e (0, l)) : ℕ) : R) * coeff n (f i - g i)) := by
  have he : e.degree = N := by
    rw [← hn, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type,
      Fin.sum_univ_two, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ (h l).symm
  have hsum (j : Fin m) : ModEqDegree N ((f j).subst (lawOfLog f)) ((g j).subst (lawOfLog g)) := by
    intro e he
    rw [subst_lawOfLog hf, subst_lawOfLog hg, logSum, logSum, map_add, map_add,
      modEqDegree_subst_left (hfg j) (fun _ ↦ constantCoeff_X _) e he,
      modEqDegree_subst_left (hfg j) (fun _ ↦ constantCoeff_X _) e he]
  have hδ : ModEqDegree N (f i - g i) 0 := fun n hn ↦ by
    rw [map_sub, hfg i n hn, sub_self, map_zero]
  have hlog (k : Fin m → MvPowerSeries (Fin m) R) : coeff e (logSum k i) = 0 := by
    rw [logSum, map_add, coeff_subst_X_eq_zero _ zero_ne_one hl',
      coeff_subst_X_eq_zero _ one_ne_zero hl, add_zero]
  rw [coeff_sub_of_subst hf hfg (constantCoeff_lawOfLog hf) (constantCoeff_lawOfLog hg) hsum i
      he.le, subst_lawOfLog hf, subst_lawOfLog hg, map_sub, hlog, hlog, sub_self, zero_sub,
    modEqDegree_subst_of_order hδ (modEqDegree_lawOfLog hg) (constantCoeff_lawOfLog hg)
      (fun l ↦ by rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]) e (by omega),
    coeff_subst_add _ h]

/-- The coefficients of degree `N` of the difference of two endomorphisms whose logarithms agree in
degrees below `N`. -/
theorem coeff_smulOfLog_sub (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hg : ∀ j, ModEqDegree 2 (g j) (X j)) (hfg : ∀ j, ModEqDegree N (f j) (g j)) (a : R)
    (i : Fin m) {n : Fin m →₀ ℕ} (hn : n.degree = N) :
    coeff n (smulOfLog f a i - smulOfLog g a i) = (a - a ^ N) * coeff n (f i - g i) := by
  have hsum (j : Fin m) :
      ModEqDegree N ((f j).subst (smulOfLog f a)) ((g j).subst (smulOfLog g a)) := by
    intro e he
    rw [subst_smulOfLog hf, subst_smulOfLog hg, coeff_smul, coeff_smul, hfg j e he]
  have hδ : ModEqDegree N (f i - g i) 0 := fun n hn ↦ by
    rw [map_sub, hfg i n hn, sub_self, map_zero]
  have hresc : (f i - g i).subst (fun l ↦ a • (X l : MvPowerSeries (Fin m) R)) =
      rescale (fun _ ↦ a) (f i - g i) := (rescale_eq_subst _ _).symm
  rw [coeff_sub_of_subst hf hfg (constantCoeff_smulOfLog hf a) (constantCoeff_smulOfLog hg a) hsum i
      hn.le, subst_smulOfLog hf, subst_smulOfLog hg, ← smul_sub, coeff_smul,
    modEqDegree_subst_of_order hδ (modEqDegree_smulOfLog hg a) (constantCoeff_smulOfLog hg a)
      (fun l ↦ by rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]) n (by omega), hresc,
    coeff_rescale, Finsupp.prod, prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hn, sub_mul]

end ComplementaryLemmas.FunctionalEquation
