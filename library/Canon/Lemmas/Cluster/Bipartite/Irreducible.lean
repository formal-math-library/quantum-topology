/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.GeneratingSubring
import Canon.Lemmas.Cluster.FreeGeneratingSet
import Canon.Lemmas.Cluster.RationalFunctionField
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Factorisations of cluster monomials in a cluster algebra with non-inverted frozen variables

In the cluster algebra of a seed on the labels `Fin (n + n)`, the last `n` frozen, whose members
are the indeterminates, two elements whose product is a cluster monomial are cluster monomials of
the same cluster up to sign. So every cluster variable, frozen ones included, is irreducible.

Both factors are Laurent monomials in the cluster.  The exponent of a frozen variable is not
negative as every cluster variable has least exponent at least `0` in it.  The exponent of an
exchangeable variable is not negative as both factors are Laurent polynomials in the neighbouring
cluster, where the exchange binomial is not a unit: it is even at the point with all coordinates
`1`.

## Main statements

* `Cluster.isTranscendenceBasis_of_labelledReachable`: every extended cluster is a transcendence
  basis that generates the field.
* `Cluster.exists_eq_prod_pow_of_mul_eq`: factors of cluster monomials are cluster monomials up to
  sign.
* `Cluster.eq_one_or_neg_one_of_mul_eq_clusterVariable`: cluster variables are irreducible.
-/

noncomputable section

namespace Cluster

open MvPolynomial SkewSymmetrizableSeed

/-- A product of two polynomials over the integers that is a monomial has a monomial with
coefficient `±1` as first factor. -/
theorem exists_eq_monomial_of_mul_eq_monomial {σ : Type*} {P Q : MvPolynomial σ ℤ}
    {e : σ →₀ ℕ} (h : P * Q = monomial e 1) : ∃ (d : σ →₀ ℕ) (s : ℤˣ), P = monomial d (s : ℤ) := by
  obtain ⟨d, r, -, hr, rfl⟩ := (dvd_monomial_mul_iff_exists (q := 1)).1
    (show P ∣ monomial e 1 * 1 from ⟨Q, by rw [mul_one, h]⟩)
  obtain ⟨s, hs, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 (isUnit_of_dvd_one hr)
  exact ⟨d, hs.unit, by rw [mul_comm, C_mul_monomial, mul_one, IsUnit.unit_spec]⟩

/-- The evaluation of a monomial. -/
theorem aeval_monomial_eq_prod {σ K : Type*} [Fintype σ] [CommRing K] [Algebra ℤ K] (y : σ → K)
    (d : σ →₀ ℕ) (c : ℤ) : aeval y (monomial d c) = (c : K) * ∏ v, y v ^ d v := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast]

/-! ### Least exponents of a variable -/

section Regular

variable {σ : Type*} [DecidableEq σ]

/-- The polynomial in the variable `j`, the others put to one, with rational coefficients. -/
def ratAxisHom (j : σ) : MvPolynomial σ ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun i => if i = j then Polynomial.X else 1

/-- It agrees with the one with natural coefficients. -/
theorem ratAxisHom_map (j : σ) (p : MvPolynomial σ ℕ) :
    ratAxisHom j (MvPolynomial.map (Nat.castRingHom ℚ) p) =
      (axisHom j p).map (Nat.castRingHom ℚ) := by
  refine RingHom.congr_fun (f := (ratAxisHom j).comp (MvPolynomial.map (Nat.castRingHom ℚ)))
    (g := (Polynomial.mapRingHom (Nat.castRingHom ℚ)).comp (axisHom j))
    (MvPolynomial.ringHom_ext (fun r => by simp [ratAxisHom, axisHom]) fun i => ?_) p
  by_cases hi : i = j <;> simp [ratAxisHom, axisHom, hi]

/-- It does not kill a polynomial with natural coefficients. -/
theorem ratAxisHom_map_ne_zero (j : σ) {p : MvPolynomial σ ℕ} (hp : p ≠ 0) :
    ratAxisHom j (MvPolynomial.map (Nat.castRingHom ℚ) p) ≠ 0 := by
  rw [ratAxisHom_map]
  exact (Polynomial.map_ne_zero_iff Nat.cast_injective).2 (axisHom_ne_zero j hp)

/-- It keeps the least exponent. -/
theorem natTrailingDegree_ratAxisHom_map (j : σ) {p : MvPolynomial σ ℕ} (hp : p ≠ 0) :
    (ratAxisHom j (MvPolynomial.map (Nat.castRingHom ℚ) p)).natTrailingDegree =
      axisOrder j p := by
  rw [ratAxisHom_map, axisOrder]
  refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
    (Polynomial.le_natTrailingDegree
      ((Polynomial.map_ne_zero_iff Nat.cast_injective).2 (axisHom_ne_zero j hp)) fun m hm => ?_)
  · simpa [Polynomial.trailingCoeff] using
      Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (axisHom_ne_zero j hp)
  · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm]

/-- A polynomial is divisible by the power of its least exponent. -/
theorem X_pow_natTrailingDegree_dvd (p : Polynomial ℚ) :
    Polynomial.X ^ p.natTrailingDegree ∣ p :=
  Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd

/-- The rational functions with no pole along a variable when the others are put to one. -/
def regularAlong (j : σ) : Subring (FractionRing (MvPolynomial σ ℚ)) where
  carrier := {z | ∃ p q : MvPolynomial σ ℚ, ratAxisHom j q ≠ 0 ∧
    z * algebraMap _ _ q = algebraMap _ _ p ∧
      Polynomial.X ^ (ratAxisHom j q).natTrailingDegree ∣ ratAxisHom j p}
  one_mem' := ⟨1, 1, by simp, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
  mul_mem' := fun {a b} ⟨p, q, hq, e, h⟩ ⟨p', q', hq', e', h'⟩ => by
    refine ⟨p * p', q * q', by simpa [map_mul] using mul_ne_zero hq hq', ?_, ?_⟩
    · rw [map_mul, map_mul, ← e, ← e']
      ring
    · rw [map_mul, map_mul, Polynomial.natTrailingDegree_mul hq hq', pow_add]
      exact mul_dvd_mul h h'
  add_mem' := fun {a b} ⟨p, q, hq, e, h⟩ ⟨p', q', hq', e', h'⟩ => by
    refine ⟨p * q' + p' * q, q * q', by simpa [map_mul] using mul_ne_zero hq hq', ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']
      ring
    · rw [map_mul, Polynomial.natTrailingDegree_mul hq hq', pow_add, map_add, map_mul, map_mul]
      refine dvd_add (mul_dvd_mul h (X_pow_natTrailingDegree_dvd _)) ?_
      rw [mul_comm]
      exact mul_dvd_mul h' (X_pow_natTrailingDegree_dvd _)
  neg_mem' := fun {a} ⟨p, q, hq, e, h⟩ =>
    ⟨-p, q, hq, by rw [map_neg, neg_mul, e], by rw [map_neg]; exact dvd_neg.2 h⟩

variable {j : σ} {z : FractionRing (MvPolynomial σ ℚ)} {v : ℤ}

/-- An element of least exponent at least `0` is regular. -/
theorem HasTropicalValue.mem_regularAlong (h : HasTropicalValue j z v) (hv : 0 ≤ v) :
    z ∈ regularAlong j := by
  obtain ⟨p, q, hp, hq, e, rfl⟩ := h
  refine ⟨_, _, ratAxisHom_map_ne_zero j hq, e, ?_⟩
  rw [natTrailingDegree_ratAxisHom_map j hq]
  refine dvd_trans (pow_dvd_pow _ ?_) (X_pow_natTrailingDegree_dvd _)
  change _ ≤ (ratAxisHom j (MvPolynomial.map (Nat.castRingHom ℚ) p)).natTrailingDegree
  rw [natTrailingDegree_ratAxisHom_map j hp]
  omega

/-- A regular element has least exponent at least `0`. -/
theorem HasTropicalValue.nonneg_of_mem_regularAlong (h : HasTropicalValue j z v)
    (hz : z ∈ regularAlong j) : 0 ≤ v := by
  obtain ⟨p, q, hp, hq, e, rfl⟩ := h
  obtain ⟨p', q', hq', e', hdvd⟩ := hz
  have hkey : MvPolynomial.map (Nat.castRingHom ℚ) p * q' =
      p' * MvPolynomial.map (Nat.castRingHom ℚ) q := by
    refine IsFractionRing.injective (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) ?_
    rw [map_mul, map_mul, ← e']
    change natFractionHom σ p * _ = _ * natFractionHom σ q
    rw [← e]
    ring
  have hkey' := congrArg (ratAxisHom j) hkey
  rw [map_mul, map_mul] at hkey'
  have hp₀ := ratAxisHom_map_ne_zero j hp
  have hq₀ := ratAxisHom_map_ne_zero j hq
  have hp'₀ : ratAxisHom j p' ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hkey'
    exact mul_ne_zero hp₀ hq' hkey'
  have hle : (ratAxisHom j q').natTrailingDegree ≤ (ratAxisHom j p').natTrailingDegree :=
    Polynomial.le_natTrailingDegree hp'₀ fun m hm => Polynomial.X_pow_dvd_iff.1 hdvd m hm
  have hdeg := congrArg Polynomial.natTrailingDegree hkey'
  rw [Polynomial.natTrailingDegree_mul hp₀ hq', Polynomial.natTrailingDegree_mul hp'₀ hq₀,
    natTrailingDegree_ratAxisHom_map j hp, natTrailingDegree_ratAxisHom_map j hq] at hdeg
  omega

end Regular

/-! ### The factorisations -/

variable {n : ℕ}

variable {B : Matrix (Fin (n + n)) (mutableLabels n) ℤ}
  {T : (Fin (n + n) → DoubledField n) × Matrix (Fin (n + n)) (mutableLabels n) ℤ}
  (hB : (Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j)).IsSkewSymmetrizable)
  (hT : LabelledReachable (indeterminates, B) T)

include hB hT

/-- The matrices of the reachable pairs have no loops. -/
theorem diag_eq_zero_of_labelledReachable (k : mutableLabels n) : T.2 k k = 0 := by
  obtain ⟨S, f, hS, hf⟩ := exists_isCoefficientImage B hB
  obtain ⟨S', -, hT'⟩ := hS.exists_of_reachable hf (fun s => indeterminates_ne_zero _) hT
  obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
  rw [coe_mutableEquiv, hT'.principal, SemifieldSeed.B_self]

/-- Every extended cluster is a transcendence basis and generates the field. -/
theorem isTranscendenceBasis_of_labelledReachable :
    IsTranscendenceBasis ℚ T.1 ∧ IntermediateField.adjoin ℚ (Set.range T.1) = ⊤ := by
  classical
  induction hT with
  | refl =>
    have key : ∀ alg : Algebra ℚ (DoubledField n),
        @IsTranscendenceBasis _ ℚ (DoubledField n) _ _ alg indeterminates ∧
          @IntermediateField.adjoin ℚ _ (DoubledField n) _ alg (Set.range indeterminates) = ⊤ :=
        fun alg => by
      obtain rfl : alg = OreLocalization.instAlgebra := Subsingleton.elim _ _
      exact ⟨isTranscendenceBasis_algebraMap_X (Fin (n + n)) ℚ,
        adjoin_range_algebraMap_X (Fin (n + n)) ℚ⟩
    exact key _
  | @tail U V hU hs ih =>
    obtain ⟨k, rfl⟩ := hs
    have hdiag := diag_eq_zero_of_labelledReachable hB hU k
    obtain ⟨hbasis, hgen⟩ := ih
    suffices h : IntermediateField.adjoin ℚ
        (Set.range (SkewSymmetrizableSeed.mutationAt k U.1 U.2).1) = ⊤ from
      ⟨hbasis.of_adjoin_eq_top_of_finite h, h⟩
    set L := IntermediateField.adjoin ℚ (Set.range (SkewSymmetrizableSeed.mutationAt k U.1 U.2).1)
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    have hoth : ∀ i, i ≠ (k : Fin (n + n)) → U.1 i ∈ L := fun i hi =>
      IntermediateField.subset_adjoin ℚ _ ⟨i, by simp [SkewSymmetrizableSeed.mutationAt, hi]⟩
    have hmon : ∀ a : Fin (n + n) → ℕ, a k = 0 → ∏ i, U.1 i ^ a i ∈ L := fun a ha => by
      refine prod_mem fun i _ => ?_
      rcases eq_or_ne i (k : Fin (n + n)) with rfl | hi
      · rw [ha, pow_zero]
        exact one_mem L
      · exact pow_mem (hoth i hi) _
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne i (k : Fin (n + n)) with rfl | hi
    · have hne := hbasis.1.prod_pow_add_prod_pow_ne_zero
        (fun i => (U.2 i k).toNat) fun i => (-U.2 i k).toNat
      rw [SetLike.mem_coe, show U.1 k = (∏ i, U.1 i ^ (U.2 i k).toNat +
          ∏ i, U.1 i ^ (-U.2 i k).toNat) / (SkewSymmetrizableSeed.mutationAt k U.1 U.2).1 k by
        simp only [SkewSymmetrizableSeed.mutationAt, Function.update_self]
        field_simp]
      exact div_mem (add_mem (hmon _ (by simp [hdiag])) (hmon _ (by simp [hdiag])))
        (IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩)
    · exact hoth i hi

/-- An extended cluster is algebraically independent over the integers. -/
theorem algebraicIndependent_int_of_labelledReachable : AlgebraicIndependent ℤ T.1 := by
  have h := algebraicIndependent_int_of_injective
    (g := (aeval T.1 : MvPolynomial (Fin (n + n)) ℚ →ₐ[ℚ] DoubledField n).toRingHom)
    (algebraicIndependent_iff_injective_aeval.1
      (isTranscendenceBasis_of_labelledReachable hB hT).1.1) Function.injective_id
  have key : ∀ alg : Algebra ℤ (DoubledField n),
      @AlgebraicIndependent _ ℤ (DoubledField n) T.1 _ _ alg := fun alg => by
    obtain rfl : alg = Ring.toIntAlgebra (DoubledField n) := Subsingleton.elim _ _
    simpa using h
  exact key _

/-- The cluster algebra is inside the Laurent polynomials with integer coefficients in each
extended cluster. -/
theorem exists_aeval_eq_mul_prod_pow {a : DoubledField n}
    (ha : a ∈ clusterSubring (indeterminates, B)) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin (n + n)) ℤ), aeval T.1 P = a * (∏ v, T.1 v) ^ N := by
  classical
  set R := (aeval T.1 : MvPolynomial (Fin (n + n)) ℤ →ₐ[ℤ] DoubledField n).toRingHom.range
  have hmem : ∀ v, T.1 v ∈ R := fun v => ⟨X v, by simp⟩
  have hprod : ∏ v, T.1 v ∈ R := prod_mem fun v _ => hmem v
  suffices h : clusterSubring (indeterminates, B) ≤ powerQuotients R ⟨_, hprod⟩ by
    obtain ⟨N, P, hP⟩ := h ha
    exact ⟨N, P, hP⟩
  have hinv : ∀ v, (T.1 v)⁻¹ ∈ powerQuotients R ⟨_, hprod⟩ := fun v =>
    inv_mem_powerQuotients_prod (fun i _ => hmem i) _ (one_mem R) (mul_one _) (Finset.mem_univ v)
  obtain ⟨S, f, hS, hf⟩ := exists_isCoefficientImage B hB
  have hb : ∀ s : Fin n, indeterminates (Fin.natAdd n s) ≠ 0 := fun s => indeterminates_ne_zero _
  obtain ⟨S₁, hS₁, hT₁⟩ := hS.exists_of_reachable hf hb hT
  rw [clusterSubring, Subring.closure_le]
  rintro _ ⟨U, hU, u, rfl⟩
  obtain ⟨S₂, hS₂, hU₂⟩ := hS.exists_of_reachable hf hb hU
  induction u using Fin.addCases with
  | right s =>
    rw [SetLike.mem_coe, hU₂.frozen, ← hT₁.frozen]
    exact mem_powerQuotients_of_mem _ (hmem _)
  | left i =>
    rw [SetLike.mem_coe, hU₂.cluster]
    refine map_mem_of_mem_laurentRing hf
      (fun s => hT₁.frozen s ▸ mem_powerQuotients_of_mem _ (hmem _))
      (fun s => hT₁.frozen s ▸ hinv _)
        (fun i => hT₁.cluster i ▸ mem_powerQuotients_of_mem _ (hmem _))
      (fun i => hT₁.cluster i ▸ hinv _)
      (SemifieldSeed.mem_laurentRing_of_reachable (hS₁.symm.trans hS₂) i)

/-- A Laurent monomial in an extended cluster that is in the cluster algebra has no negative
exponent. -/
theorem nonneg_of_prod_zpow_mem {α : Fin (n + n) → ℤ}
    (hα : ∏ v, T.1 v ^ α v ∈ clusterSubring (indeterminates, B)) (u : Fin (n + n)) :
    0 ≤ α u := by
  classical
  induction u using Fin.addCases with
  | right s =>
    set j := Fin.natAdd n s
    have hj : j ∉ mutableLabels n := fun h =>
      absurd (Finset.mem_filter.1 h).2 (by simp [j])
    have hvar : ∀ {U : (Fin (n + n) → DoubledField n) ×
          Matrix (Fin (n + n)) (mutableLabels n) ℤ},
        LabelledReachable (indeterminates, B) U → ∀ i,
          HasTropicalValue j (U.1 i) (if i = j then 1 else 0) :=
      fun hU i => hasTropicalValue_of_labelledReachable hj (hasTropicalValue_X j) hU i
    have hle : clusterSubring (indeterminates, B) ≤ regularAlong j := by
      rw [clusterSubring, Subring.closure_le]
      rintro _ ⟨U, hU, i, rfl⟩
      exact (hvar hU i).mem_regularAlong (by split_ifs <;> omega)
    simpa using (hasTropicalValue_prod_zpow Finset.univ α fun i _ => hvar hT i)
      |>.nonneg_of_mem_regularAlong (hle hα)
  | left i =>
    by_contra hneg
    obtain ⟨k, hk⟩ : ∃ k : mutableLabels n, (k : Fin (n + n)) = Fin.castAdd n i :=
      ⟨mutableEquiv n i, rfl⟩
    rw [← hk] at hneg
    set m := (-α k).toNat
    have hm : m ≠ 0 := by omega
    have hT' : LabelledReachable (indeterminates, B)
        (SkewSymmetrizableSeed.mutationAt k T.1 T.2) := hT.tail ⟨k, rfl⟩
    have hdiag := diag_eq_zero_of_labelledReachable hB hT k
    have hy := algebraicIndependent_int_of_labelledReachable hB hT
    have hy' := algebraicIndependent_int_of_labelledReachable hB hT'
    obtain ⟨N, P, hP⟩ := exists_aeval_eq_mul_prod_pow hB hT' hα
    set y' := (SkewSymmetrizableSeed.mutationAt k T.1 T.2).1
    let mon : (Fin (n + n) → ℕ) → MvPolynomial (Fin (n + n)) ℤ := fun a => ∏ v, X v ^ a v
    have hsame : ∀ a : Fin (n + n) → ℕ, a k = 0 → aeval y' (mon a) = ∏ v, T.1 v ^ a v := by
      intro a ha
      simp only [mon, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      rcases eq_or_ne v (k : Fin (n + n)) with rfl | hv
      · rw [ha, pow_zero, pow_zero]
      · simp [y', SkewSymmetrizableSeed.mutationAt, hv]
    let ePos : Fin (n + n) → ℕ := fun v => if v = k then 0 else (α v).toNat
    let eNeg : Fin (n + n) → ℕ := fun v => if v = k then 0 else (-α v).toNat
    let binom : MvPolynomial (Fin (n + n)) ℤ :=
      mon (fun v => (T.2 v k).toNat) + mon fun v => (-T.2 v k).toNat
    have hbinom : aeval y' binom = T.1 k * y' k := by
      rw [map_add, hsame _ (by simp [hdiag]), hsame _ (by simp [hdiag])]
      simp only [y', SkewSymmetrizableSeed.mutationAt, Function.update_self]
      rw [mul_div_cancel₀ _ (hy.ne_zero _)]
    have hbal : (∏ v, T.1 v ^ α v) * (∏ v, T.1 v ^ eNeg v) * T.1 k ^ m =
        ∏ v, T.1 v ^ ePos v := by
      have hkm : T.1 k ^ m = ∏ v, T.1 v ^ (if v = (k : Fin (n + n)) then m else 0) := by
        rw [Finset.prod_eq_single (k : Fin (n + n)) (fun v _ hv => by simp [hv]) (by simp),
          if_pos rfl]
      rw [hkm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hy.ne_zero v),
        ← zpow_add₀ (hy.ne_zero v)]
      congr 1
      simp only [ePos, eNeg]
      split_ifs with hv
      · subst hv
        omega
      · omega
    have hkey : P * mon eNeg * binom ^ m = mon ePos * X (k : Fin (n + n)) ^ m * (∏ v, X v) ^ N := by
      refine (algebraicIndependent_iff_injective_aeval.1 hy') ?_
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hP, hbinom,
        hsame _ (by simp [eNeg]), hsame _ (by simp [ePos]), ← hbal, map_prod]
      simp only [aeval_X]
      ring
    -- the exchange binomial is even at the point with all coordinates one
    let ev : MvPolynomial (Fin (n + n)) ℤ →+* ZMod 2 :=
      eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => 1
    have hmon : ∀ a, ev (mon a) = 1 := fun a => by simp [ev, mon]
    have h := congrArg ev hkey
    simp only [map_mul, map_pow, map_prod, hmon, binom, map_add, show (1 : ZMod 2) + 1 = 0 from rfl,
      zero_pow hm, mul_zero] at h
    simp [ev] at h

/-- **Factors of cluster monomials.** If the product of two elements of the cluster algebra is a
cluster monomial, the first factor is, up to sign, a monomial in the same cluster with no larger
exponents. -/
theorem exists_eq_prod_pow_of_mul_eq {a b : DoubledField n}
    (ha : a ∈ clusterSubring (indeterminates, B))
    (hb : b ∈ clusterSubring (indeterminates, B)) (c : Fin (n + n) → ℕ)
    (hab : a * b = ∏ v, T.1 v ^ c v) :
    ∃ (d : Fin (n + n) → ℕ) (s : ℤˣ), (∀ v, d v ≤ c v) ∧ a = (s : ℤ) * ∏ v, T.1 v ^ d v := by
  classical
  obtain ⟨N, P, hP⟩ := exists_aeval_eq_mul_prod_pow hB hT ha
  obtain ⟨M, Q, hQ⟩ := exists_aeval_eq_mul_prod_pow hB hT hb
  have hy := algebraicIndependent_int_of_labelledReachable hB hT
  set e : Fin (n + n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => c v + (N + M)
  have hPQ : P * Q = monomial e 1 := by
    refine (algebraicIndependent_iff_injective_aeval.1 hy) ?_
    rw [map_mul, hP, hQ, aeval_monomial_eq_prod]
    simp only [Int.cast_one, one_mul, e, Finsupp.equivFunOnFinite_symm_apply_apply, pow_add,
      Finset.prod_mul_distrib, ← hab, Finset.prod_pow]
    ring
  obtain ⟨d, s, rfl⟩ := exists_eq_monomial_of_mul_eq_monomial hPQ
  obtain ⟨d', s', rfl⟩ := exists_eq_monomial_of_mul_eq_monomial ((mul_comm _ _).trans hPQ)
  rw [monomial_mul, monomial_eq_monomial_iff] at hPQ
  have hsum : ∀ v, d v + d' v = c v + (N + M) := fun v => by
    rcases hPQ with ⟨h, -⟩ | ⟨-, h⟩
    · simpa [e] using DFunLike.congr_fun h v
    · exact absurd h one_ne_zero
  have key : ∀ {z : DoubledField n} {f : Fin (n + n) →₀ ℕ} {t : ℤˣ} {L : ℕ},
      z ∈ clusterSubring (indeterminates, B) →
      aeval T.1 (monomial f (t : ℤ)) = z * (∏ v, T.1 v) ^ L →
        z = (t : ℤ) * ∏ v, T.1 v ^ ((f v : ℤ) - L) ∧ ∀ v, L ≤ f v := by
    intro z f t L hz h
    rw [aeval_monomial_eq_prod] at h
    have hval : z = (t : ℤ) * ∏ v, T.1 v ^ ((f v : ℤ) - L) := by
      refine mul_right_cancel₀ (pow_ne_zero L (Finset.prod_ne_zero_iff.2 fun v _ => hy.ne_zero v))
        (h.symm.trans ?_)
      rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hy.ne_zero v)]
      congr 1
      omega
    refine ⟨hval, fun v => ?_⟩
    have hmem : ∏ v, T.1 v ^ ((f v : ℤ) - L) ∈ clusterSubring (indeterminates, B) := by
      have h' : ((t : ℤ) : (DoubledField n)) * z ∈ clusterSubring (indeterminates, B) :=
        mul_mem (intCast_mem _ _) hz
      rwa [hval, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul] at h'
    have := nonneg_of_prod_zpow_mem hB hT hmem v
    omega
  obtain ⟨hval, hd⟩ := key ha hP
  obtain ⟨-, hd'⟩ := key hb hQ
  refine ⟨fun v => d v - N, s, fun v => ?_, ?_⟩
  · have := hd v; have := hd' v; have := hsum v
    show d v - N ≤ c v
    omega
  · rw [hval]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, Nat.cast_sub (hd v)]

/-- **Cluster variables are irreducible**, frozen ones included: in a factorisation in the cluster
algebra one factor is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_mul_eq_clusterVariable {a b : DoubledField n}
    (ha : a ∈ clusterSubring (indeterminates, B)) (hb : b ∈ clusterSubring (indeterminates, B))
    {u : Fin (n + n)} (hab : a * b = T.1 u) : a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1 := by
  classical
  have hu : T.1 u = ∏ v, T.1 v ^ (if v = u then 1 else 0) := by
    simp
  obtain ⟨d, s, hd, hs⟩ := exists_eq_prod_pow_of_mul_eq hB hT ha hb _ (hab.trans hu)
  have hoff : ∀ v, v ≠ u → d v = 0 := fun v hv => by simpa [hv] using hd v
  have hprod : ∏ v, T.1 v ^ d v = T.1 u ^ d u :=
    Finset.prod_eq_single u (fun v _ hv => by rw [hoff v hv, pow_zero]) (by simp)
  rw [hprod] at hs
  have hne : T.1 u ≠ 0 := (algebraicIndependent_int_of_labelledReachable hB hT).ne_zero u
  have hdu : d u = 0 ∨ d u = 1 := by have := hd u; rw [if_pos rfl] at this; omega
  rcases hdu with h | h <;> rw [h] at hs
  · rw [pow_zero, mul_one] at hs
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hs]
  · rw [pow_one] at hs
    have hb1 : ((s : ℤ) : (DoubledField n)) * b = 1 := by
      refine mul_right_cancel₀ hne ?_
      rw [one_mul, mul_right_comm, ← hs, hab]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simpa using hb1)))
    · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.1 (by simpa using hb1))))

end Cluster
