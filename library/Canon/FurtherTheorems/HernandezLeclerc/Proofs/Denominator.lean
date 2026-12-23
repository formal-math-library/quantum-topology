/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.ExpansionTruncated
import Canon.Lemmas.Cluster.Bipartite.Irreducible
import Canon.Lemmas.FurtherTheorems.HernandezLeclerc.RootExpansion
import Canon.QuantumGroup.HernandezLeclerc.Proofs.ExpansionMonomials

/-!
# Denominators at the seed of Hernandez and Leclerc

The expansion of an integer vector `γ`, times the least monomial in the frozen variables that
clears their denominators, is a polynomial in the indeterminates over `∏ x i ^ γ i`, and no `x i`
divides this polynomial: `γ` is its denominator vector.

## Main definitions

* `FurtherTheorems.HernandezLeclerc.rootElement`, `FurtherTheorems.HernandezLeclerc.rootNumerator`.

## Main statements

* `FurtherTheorems.HernandezLeclerc.rootElement_mul_prod`.
* `FurtherTheorems.HernandezLeclerc.denominator_unique`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open Cluster SkewSymmetrizableSeed Finset MvPolynomial

variable {n : ℕ} (g : (mutableLabels n → ℤ) → (mutableLabels n → ℕ) → ℕ)
  (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n)) (γ : Fin n → ℤ)

/-- The expansion of `γ` at the seed of Hernandez and Leclerc, times the least monomial in the
frozen variables that clears their denominators. -/
def rootElement : DoubledField n :=
  (∏ i, indeterminates (Fin.natAdd n i) ^ (γ i).toNat) *
    blockExpansion g univ (γ ∘ mutableVertex) (bipartiteSign I₀)
      ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀)

/-- The numerator of the expansion of `γ`. -/
def rootNumerator : MvPolynomial (Fin (n + n)) ℤ :=
  ∑ β ∈ expansionBox univ (γ ∘ mutableVertex), (g (γ ∘ mutableVertex) β : MvPolynomial _ ℤ) *
    ((∏ i, (∏ j ∈ neighbourVertices A i, X (Fin.castAdd n j)) ^ β (mutableEquiv n i)) *
      ∏ i, X (Fin.natAdd n i) ^ ((γ i).toNat - β (mutableEquiv n i)))

variable {g A I₀ γ}

/-- The expansion of `γ` is its numerator over `∏ x i ^ γ i`. -/
theorem rootElement_mul_prod (hI₀ : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    rootElement g A I₀ γ * ∏ i, indeterminates (Fin.castAdd n i) ^ γ i =
      eval₂ (Int.castRingHom (DoubledField n)) indeterminates (rootNumerator g A γ) := by
  have hx := indeterminates_ne_zero (n := n)
  have h1 : ∏ k : mutableLabels n, indeterminates (k : Fin (n + n)) ^ (-(γ ∘ mutableVertex) k) =
      (∏ i, indeterminates (Fin.castAdd n i) ^ γ i)⁻¹ := by
    rw [← (mutableEquiv n).prod_comp, ← prod_inv_distrib]
    exact prod_congr rfl fun i _ => by simp
  have h0 : ∏ i, indeterminates (Fin.castAdd n i) ^ γ i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx _)
  rw [rootElement, blockExpansion, h1, mul_left_comm, mul_right_comm, inv_mul_cancel₀ h0, one_mul,
    rootNumerator, eval₂_sum, mul_sum]
  refine sum_congr rfl fun β hβ => ?_
  simp only [eval₂_mul, eval₂_natCast, eval₂_prod, eval₂_pow, eval₂_X]
  rw [mul_left_comm, ← (mutableEquiv n).prod_comp fun k => bipartiteVar (bipartiteSign I₀)
    ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀) k ^ β k, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  have hle : β (mutableEquiv n i) ≤ (γ i).toNat := by
    simpa using mem_expansionBox.1 hβ (mutableEquiv n i)
  rw [bipartiteVar_hernandezLeclercMatrix hI₀, mutableVertex_mutableEquiv, div_pow,
    pow_sub₀ _ (hx _) hle]
  field_simp

/-- No exchangeable indeterminate divides the numerator. -/
theorem not_X_dvd_rootNumerator {a : mutableLabels n → mutableLabels n → ℕ}
    (hg : IsExpansionRule a g) (j : Fin n) :
    ¬ X (Fin.castAdd n j) ∣ rootNumerator g A γ := by
  intro h
  let φ : MvPolynomial (Fin (n + n)) ℤ →+* ℤ := eval₂Hom (RingHom.id ℤ) (Fin.addCases 0 1)
  have hl : ∀ i, φ (X (Fin.castAdd n i)) = 0 := fun i => by simp [φ]
  have hr : ∀ i, φ (X (Fin.natAdd n i)) = 1 := fun i => by
    simp only [φ, coe_eval₂Hom, eval₂_X, Fin.addCases_right, Pi.one_apply]
  have h1 : φ (rootNumerator g A γ) = 0 := by
    obtain ⟨r, hr⟩ := h
    rw [hr, map_mul, hl, zero_mul]
  have h2 : φ (rootNumerator g A γ) = ∑ β ∈ expansionBox univ (γ ∘ mutableVertex),
      (g (γ ∘ mutableVertex) β : ℤ) *
        ∏ i, (∏ j ∈ neighbourVertices A i, (0 : ℤ)) ^ β (mutableEquiv n i) := by
    simp only [rootNumerator, map_sum, map_mul, map_natCast, map_prod, map_pow, hl, hr, one_pow,
      prod_const_one, mul_one]
  have h3 := (sum_eq_zero_iff_of_nonneg fun β _ => by positivity).1 (h2.symm.trans h1) 0
    (zero_mem_expansionBox _ _)
  simp [hg.zero] at h3

/-- The evaluation of integral polynomials at the indeterminates is injective. -/
theorem eval₂_indeterminates_injective : Function.Injective
    (eval₂ (Int.castRingHom (DoubledField n)) indeterminates) := by
  have h : (eval₂Hom (Int.castRingHom (DoubledField n)) indeterminates) =
      (algebraMap (MvPolynomial (Fin (n + n)) ℚ) (DoubledField n)).comp
        (MvPolynomial.map (Int.castRingHom ℚ)) :=
    ringHom_ext (fun r => by simp) fun i => by simp [indeterminates]
  have h' := (IsFractionRing.injective (MvPolynomial (Fin (n + n)) ℚ) (DoubledField n)).comp
    (MvPolynomial.map_injective (σ := Fin (n + n)) (Int.castRingHom ℚ) Int.cast_injective)
  intro P Q hPQ
  refine h' ?_
  have h1 := RingHom.congr_fun h P
  have h2 := RingHom.congr_fun h Q
  simp only [coe_eval₂Hom, RingHom.comp_apply] at h1 h2
  exact h1.symm.trans (hPQ.trans h2)

/-- An exponent of a denominator vector is at most that of another one. -/
theorem denominator_le {z : DoubledField n} {d d' : Fin n → ℤ}
    {P P' : MvPolynomial (Fin (n + n)) ℤ} (hP' : ∀ i, ¬ X (Fin.castAdd n i) ∣ P')
    (h : z * ∏ i, indeterminates (Fin.castAdd n i) ^ d i =
      eval₂ (Int.castRingHom (DoubledField n)) indeterminates P)
    (h' : z * ∏ i, indeterminates (Fin.castAdd n i) ^ d' i =
      eval₂ (Int.castRingHom (DoubledField n)) indeterminates P') (i : Fin n) : d' i ≤ d i := by
  by_contra hi
  have hkey : P' * ∏ j, X (Fin.castAdd n j) ^ (d j - d' j).toNat =
      P * ∏ j, X (Fin.castAdd n j) ^ (d' j - d j).toNat := by
    refine eval₂_indeterminates_injective ?_
    simp only [eval₂_mul, eval₂_prod, eval₂_pow, eval₂_X, ← h, ← h', mul_assoc,
      ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun j _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (indeterminates_ne_zero _),
      ← zpow_add₀ (indeterminates_ne_zero _)]
    congr 1
    omega
  have hprime : Prime (X (Fin.castAdd n i) : MvPolynomial (Fin (n + n)) ℤ) := X_prime
  have hdvd : X (Fin.castAdd n i) ∣ P' * ∏ j, X (Fin.castAdd n j) ^ (d j - d' j).toNat := by
    rw [hkey]
    exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by omega)).trans
      (dvd_prod_of_mem (fun j => X (Fin.castAdd n j) ^ (d' j - d j).toNat) (mem_univ i))) _
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hprime _).1
    ((hprime.dvd_or_dvd hdvd).resolve_left (hP' i))
  have hji := hprime.dvd_of_dvd_pow hj
  rw [X_dvd_X] at hji
  obtain rfl : i = j := Fin.castAdd_injective n n hji
  rw [show (d i - d' i).toNat = 0 by omega, pow_zero] at hj
  exact hprime.not_dvd_one hj

/-- **A denominator vector is unique.** -/
theorem denominator_unique {z : DoubledField n} {d d' : Fin n → ℤ}
    {P P' : MvPolynomial (Fin (n + n)) ℤ} (hP : ∀ i, ¬ X (Fin.castAdd n i) ∣ P)
    (hP' : ∀ i, ¬ X (Fin.castAdd n i) ∣ P')
    (h : z * ∏ i, indeterminates (Fin.castAdd n i) ^ d i =
      eval₂ (Int.castRingHom (DoubledField n)) indeterminates P)
    (h' : z * ∏ i, indeterminates (Fin.castAdd n i) ^ d' i =
      eval₂ (Int.castRingHom (DoubledField n)) indeterminates P') : d = d' :=
  funext fun i => le_antisymm (denominator_le hP h' h i) (denominator_le hP' h h' i)

/-- A monomial in the members of a cluster that is `1` or `-1` has no factor. -/
theorem eq_zero_of_prod_pow_eq {T : Fin (n + n) → DoubledField n}
    (hT : AlgebraicIndependent ℤ T) {a : Fin (n + n) → ℕ}
    (h : ∏ u, T u ^ a u = 1 ∨ ∏ u, T u ^ a u = -1) (u : Fin (n + n)) : a u = 0 := by
  have hmon := aeval_monomial_eq_prod T (Finsupp.equivFunOnFinite.symm a) 1
  simp only [Int.cast_one, one_mul, Finsupp.equivFunOnFinite_symm_apply_apply] at hmon
  have key : ∀ s : ℤ, ∏ u, T u ^ a u = s → a u = 0 := fun s hs => by
    have h1 : (monomial (Finsupp.equivFunOnFinite.symm a) 1 : MvPolynomial (Fin (n + n)) ℤ) =
        monomial 0 s := (algebraicIndependent_iff_injective_aeval.1 hT) (by
      rw [hmon, hs, ← C_apply, aeval_C, eq_intCast])
    rcases (monomial_eq_monomial_iff _ _ _ _).1 h1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact DFunLike.congr_fun h u
    · exact absurd h one_ne_zero
  rcases h with h | h
  · exact key 1 (by simpa using h)
  · exact key (-1) (by simpa using h)

section Variables

variable (hg : IsExpansionRule (bipartiteAdjacency A) g) (hsym : ∀ i j, A i j = A j i)
  (hI₀ : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hdef : IsDefiniteBlock (bipartiteAdjacency A) univ)

include hg hsym hI₀ hdef

/-- The expansion of `γ` is a monomial in the exchangeable members of a cluster, with a single
factor exactly for an almost positive root. -/
theorem exists_rootElement_eq_prod (γ : Fin n → ℤ) :
    ∃ T, LabelledReachable ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀) T ∧
      ∃ e : Fin n → ℕ, rootElement g A I₀ γ = ∏ i, T.1 (Fin.castAdd n i) ^ e i ∧
        ((∃ i, ∀ k, e k = if k = i then 1 else 0) ↔
          IsAlmostPositive (bipartiteAdjacency A) univ (γ ∘ mutableVertex)) := by
  set x : Fin (n + n) → DoubledField n := indeterminates
  obtain ⟨w, e, -, he, -, hroot, heq⟩ := hasRootExpansion hg univ (bipartiteSign I₀)
    (-hernandezLeclercMatrix A I₀) (γ ∘ mutableVertex)
    (isBipartiteBlock_hernandezLeclercMatrix hsym hI₀) hdef
  have heq := heq _ x isPositiveFamily_X
  set T := mutateAlong w (x, -hernandezLeclercMatrix A I₀)
  have hT : LabelledReachable (x, -hernandezLeclercMatrix A I₀) T :=
    labelledReachable_mutateAlong w _
  have hTX : ∀ i, T.1 (Fin.natAdd n i) = x (Fin.natAdd n i) := fun i =>
    mutateAlong_fst_of_notMem _ fun k _ => by
      rw [← (mutableEquiv n).apply_symm_apply k, coe_mutableEquiv]
      exact (natAdd_ne_castAdd i _).symm
  have hfroz : ∀ s, e (Fin.natAdd n s) = -((γ s).toNat : ℤ) := fun s => by
    have hT1 := hasTropicalValue_of_labelledReachable (l := Fin.natAdd n s) (by
        simp [mutableLabels]) (fun u => hasTropicalValue_X (Fin.natAdd n s) u) hT
    have h1 := hasTropicalValue_prod_zpow univ e fun u _ => hT1 u
    rw [← heq] at h1
    simpa using h1.unique (hasTropicalValue_expansion hg hI₀ _ s)
  refine ⟨T, hT, fun i => (e (Fin.castAdd n i)).toNat, ?_, ?_⟩
  · rw [rootElement, heq, Fin.prod_univ_add, mul_left_comm, ← prod_mul_distrib]
    refine (congrArg _ (prod_eq_one fun i _ => ?_)).trans ((mul_one _).trans
      (prod_congr rfl fun i _ => ?_))
    · rw [hTX, hfroz, zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero _ (indeterminates_ne_zero _))
    · rw [← zpow_natCast, Int.toNat_of_nonneg]
      exact he (mutableEquiv n i) (mem_univ _)
  · rw [← hroot]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨mutableEquiv n i, mem_univ _, fun k _ => ?_⟩
      obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
      have h0 : 0 ≤ e (Fin.castAdd n k) := he (mutableEquiv n k) (mem_univ _)
      have h : (e (Fin.castAdd n k)).toNat = if k = i then 1 else 0 := hi k
      rw [coe_mutableEquiv, ← Int.toNat_of_nonneg h0, h]
      simp only [EmbeddingLike.apply_eq_iff_eq]
      split_ifs <;> rfl
    · rintro ⟨i, -, hi⟩
      obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective i
      refine ⟨i, fun k => ?_⟩
      have h := hi (mutableEquiv n k) (mem_univ _)
      rw [coe_mutableEquiv] at h
      simp only [EmbeddingLike.apply_eq_iff_eq] at h
      show (e (Fin.castAdd n k)).toNat = _
      rw [h]
      split_ifs <;> rfl

/-- **An almost positive root is the denominator vector of a cluster variable.** -/
theorem exists_eq_rootElement {γ : Fin n → ℤ}
    (hγ : IsAlmostPositive (bipartiteAdjacency A) univ (γ ∘ mutableVertex)) :
    ∃ T, LabelledReachable ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀) T ∧
      ∃ i, T.1 (Fin.castAdd n i) = rootElement g A I₀ γ := by
  obtain ⟨T, hT, e, heq, h⟩ := exists_rootElement_eq_prod hg hsym hI₀ hdef γ
  obtain ⟨i, hi⟩ := h.2 hγ
  refine ⟨T, hT, i, ?_⟩
  rw [heq, prod_eq_single i (fun k _ hk => by rw [hi, if_neg hk, pow_zero]) (by simp), hi,
    if_pos rfl, pow_one]

/-- **The denominator vector of a cluster variable is an almost positive root.** -/
theorem exists_rootElement_eq {T} (hT : LabelledReachable
    ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀) T) (i : Fin n) :
    ∃ γ : Fin n → ℤ, IsAlmostPositive (bipartiteAdjacency A) univ (γ ∘ mutableVertex) ∧
      T.1 (Fin.castAdd n i) = rootElement g A I₀ γ := by
  classical
  set x : Fin (n + n) → DoubledField n := indeterminates
  have hskew : (Matrix.of fun i j => (-hernandezLeclercMatrix A I₀) (Fin.castAdd n i)
      (mutableEquiv n j)).IsSkewSymmetrizable :=
    ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
      simpa using hernandezLeclercMatrix_skew hsym hI₀ i j⟩
  -- the variable is an expansion without frozen factor
  obtain ⟨γ', f, hγf, hz⟩ := (clusterMonomials_hernandezLeclercMatrix hg hsym hI₀ hdef).le
    (show T.1 (Fin.castAdd n i) ∈ clusterMonomials (x, -hernandezLeclercMatrix A I₀) from
      ⟨T, hT, Pi.single (Fin.castAdd n i) 1, by
        rw [prod_eq_single (Fin.castAdd n i) (fun l _ hl => by simp [hl]) (by simp)]
        simp⟩)
  have hf : ∀ s, f s = (γ' (mutableEquiv n s)).toNat := fun s => by
    have h1 := hasTropicalValue_of_labelledReachable (l := Fin.natAdd n s) (by
        simp [mutableLabels]) (fun u => hasTropicalValue_X (Fin.natAdd n s) u) hT
        (Fin.castAdd n i)
    rw [if_neg (natAdd_ne_castAdd s i).symm, hz] at h1
    have h2 := (hasTropicalValue_prod_zpow univ (fun s => (f s : ℤ)) fun s' _ =>
      hasTropicalValue_X (Fin.natAdd n s) (Fin.natAdd n s')).mul
        (hasTropicalValue_expansion hg hI₀ γ' s)
    simp only [zpow_natCast] at h2
    have h3 := h1.unique h2
    simp only [(Fin.natAdd_injective n n).eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      if_true] at h3
    omega
  let γ : Fin n → ℤ := γ' ∘ mutableEquiv n
  have hγ : γ ∘ mutableVertex = γ' := funext fun k =>
    congrArg γ' ((mutableEquiv n).apply_symm_apply k)
  have hroot : T.1 (Fin.castAdd n i) = rootElement g A I₀ γ := by
    rw [hz, rootElement, hγ]
    exact congrArg (· * _) (prod_congr rfl fun s _ => by rw [hf]; rfl)
  refine ⟨γ, ?_, hroot⟩
  obtain ⟨T', hT', e, heq, h⟩ := exists_rootElement_eq_prod hg hsym hI₀ hdef γ
  rw [← h]
  -- it is irreducible, so there is a single factor
  have hy := algebraicIndependent_int_of_labelledReachable hskew hT
  have hy' := algebraicIndependent_int_of_labelledReachable hskew hT'
  have hpow : ∀ (T : Fin (n + n) → DoubledField n) (e : Fin n → ℕ),
      ∏ k, T (Fin.castAdd n k) ^ e k = ∏ u, T u ^ (Fin.addCases e 0 : Fin (n + n) → ℕ) u :=
    fun T e => by
      rw [Fin.prod_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, pow_zero, prod_const_one,
        mul_one]
  have hsingle : ∀ (T : Fin (n + n) → DoubledField n) (k : Fin n),
      T (Fin.castAdd n k) = ∏ l, T (Fin.castAdd n l) ^ (Pi.single k 1 : Fin n → ℕ) l :=
    fun T k => by
      rw [prod_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
      simp
  have hne : ∀ {T : Fin (n + n) → DoubledField n}, AlgebraicIndependent ℤ T → ∀ k,
      ¬ (T (Fin.castAdd n k) = 1 ∨ T (Fin.castAdd n k) = -1) := fun {T} hT k hk => by
    rw [hsingle T k, hpow] at hk
    simpa using eq_zero_of_prod_pow_eq hT hk (Fin.castAdd n k)
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne hy i (.inl (by rw [hroot, heq]; exact prod_eq_one fun k _ => by rw [hall, pow_zero]))
  have hsplit : T'.1 (Fin.castAdd n k) *
      ∏ l, T'.1 (Fin.castAdd n l) ^ (e - Pi.single k 1 : Fin n → ℕ) l =
        T.1 (Fin.castAdd n i) := by
    rw [hroot, heq, hsingle T'.1 k, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [← pow_add]
    congr 1
    rcases eq_or_ne l k with rfl | hlk
    · simp only [Pi.single_eq_same, Pi.sub_apply]
      omega
    · simp [hlk]
  have hmem : ∀ l, T'.1 l ∈ clusterSubring (x, -hernandezLeclercMatrix A I₀) := fun l =>
    Subring.subset_closure ⟨T', hT', l, rfl⟩
  have hb : e - Pi.single k 1 = 0 := by
    rcases eq_one_or_neg_one_of_mul_eq_clusterVariable hskew hT (hmem _)
      (prod_mem fun l _ => pow_mem (hmem _) _) hsplit with h | h | h
    · exact absurd (.inl h) (hne hy' k)
    · exact absurd (.inr h) (hne hy' k)
    · rw [hpow] at h
      exact funext fun l => by simpa using eq_zero_of_prod_pow_eq hy' h (Fin.castAdd n l)
  refine ⟨k, fun l => ?_⟩
  have hl := congrFun hb l
  rcases eq_or_ne l k with rfl | hlk
  · simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at hl
    rw [if_pos rfl]
    omega
  · rw [if_neg hlk]
    simpa [hlk] using hl

end Variables

end FurtherTheorems.HernandezLeclerc
