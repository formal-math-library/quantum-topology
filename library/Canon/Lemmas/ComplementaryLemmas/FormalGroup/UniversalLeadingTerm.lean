import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LeadingTerm
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalLogarithm

/-!
# Specialisations of the universal logarithm

If two specialisations `ρ, ρ'` of the indeterminates `S` agree on those of degree less than `N`,
then the specialised logarithms `ρ_* f^{S#}` and `ρ'_* f^{S#}` agree in degrees below `N`. Their
difference in degree `N` is that of the specialised indeterminates of degree `N`, up to the factor
`π⁻¹` if `N` is a power of `q`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The degree `|n|` of `S(n, i)`, and `n` of `S_n(i, j)`. -/
def indexDegree {m : ℕ} : SIdx m → ℕ
  | .inl s => s.1.1.degree
  | .inr s => s.1.1

/-- The monomial `Xⁿ` with coefficient `S(n, i)`, and `X_jⁿ` with coefficient `S_n(i, j)`. -/
def indexExponent {m : ℕ} : SIdx m → (Fin m →₀ ℕ)
  | .inl s => s.1.1
  | .inr s => Finsupp.single s.2.2 s.1.1

/-- The component `i` of the logarithm with coefficient `S(n, i)` or `S_n(i, j)`. -/
def indexComponent {m : ℕ} : SIdx m → Fin m
  | .inl s => s.2
  | .inr s => s.2.1

/-- The degree of the monomial of an indeterminate. -/
theorem degree_indexExponent {m : ℕ} (s : SIdx m) : (indexExponent s).degree = indexDegree s := by
  rcases s with s | s
  exacts [rfl, Finsupp.degree_single _ _]

/-- The indeterminates have degree at least `2`. -/
theorem two_le_indexDegree {m : ℕ} (s : SIdx m) : 2 ≤ indexDegree s := by
  rcases s with s | s
  exacts [s.1.2.1, s.1.2]

/-- Every coefficient of degree at least `2` belongs to an indeterminate. -/
theorem exists_index {m : ℕ} {n : Fin m →₀ ℕ} (hn : 2 ≤ n.degree) (i : Fin m) :
    ∃ s : SIdx m, indexExponent s = n ∧ indexComponent s = i := by
  by_cases h : ∀ (j : Fin m) (ℓ : ℕ), n ≠ Finsupp.single j ℓ
  · exact ⟨.inl (⟨n, hn, h⟩, i), rfl, rfl⟩
  · push Not at h
    obtain ⟨j, ℓ, rfl⟩ := h
    rw [Finsupp.degree_single] at hn
    exact ⟨.inr (⟨ℓ, hn⟩, i, j), rfl, rfl⟩

section Frobenius

variable {K I : Type*} [CommRing K] (q : ℕ)

/-- The iterates of `V ↦ V ^ q` on indeterminates. -/
theorem expand_pow_X (k : ℕ) (s : I) :
    ((MvPolynomial.expand q).toRingHom ^ k : MvPolynomial I K →+* MvPolynomial I K)
      (MvPolynomial.X s) = MvPolynomial.X s ^ q ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ k ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, map_pow]
    change MvPolynomial.expand q (MvPolynomial.X s) ^ q ^ k = _
    rw [MvPolynomial.expand_X, ← pow_mul, ← pow_succ']

/-- The iterates of `V ↦ V ^ q` fix the constants. -/
theorem expand_pow_C (k : ℕ) (c : K) :
    ((MvPolynomial.expand q).toRingHom ^ k : MvPolynomial I K →+* MvPolynomial I K)
      (MvPolynomial.C c) = MvPolynomial.C c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]
    exact MvPolynomial.expand_C _ _

end Frobenius

variable {A K R : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing R] {m : ℕ}

/-- Two specialisations of the indeterminates agree on constants and in degrees below `N`. -/
structure AgreeBelow (N : ℕ) (ρ ρ' : MvPolynomial (SIdx m) K →+* R) : Prop where
  /-- They agree on constants. -/
  apply_C (c : K) : ρ (MvPolynomial.C c) = ρ' (MvPolynomial.C c)
  /-- They agree on the indeterminates of degree less than `N`. -/
  apply_X (s : SIdx m) (hs : indexDegree s < N) : ρ (MvPolynomial.X s) = ρ' (MvPolynomial.X s)

variable {N : ℕ} {ρ ρ' : MvPolynomial (SIdx m) K →+* R}

/-- Agreement is stable under `V ↦ V ^ q`. -/
theorem AgreeBelow.comp_expand (h : AgreeBelow N ρ ρ') (q k : ℕ) :
    AgreeBelow N (ρ.comp ((MvPolynomial.expand q).toRingHom ^ k))
      (ρ'.comp ((MvPolynomial.expand q).toRingHom ^ k)) where
  apply_C c := by rw [RingHom.comp_apply, RingHom.comp_apply, expand_pow_C, h.apply_C]
  apply_X s hs := by
    rw [RingHom.comp_apply, RingHom.comp_apply, expand_pow_X, map_pow, map_pow, h.apply_X s hs]

/-- Agreement in fewer degrees. -/
theorem AgreeBelow.mono (h : AgreeBelow N ρ ρ') {M : ℕ} (hM : M ≤ N) : AgreeBelow M ρ ρ' :=
  ⟨h.apply_C, fun s hs ↦ h.apply_X s (hs.trans_le hM)⟩

/-- Specialisations that agree below `N` agree on the entries of `π⁻¹ S_{qᵏ}` for `qᵏ < N`. -/
theorem AgreeBelow.apply_sharpType (h : AgreeBelow N ρ ρ') (π : A) {q : ℕ} (hq : 2 ≤ q) (k : ℕ+)
    (hk : q ^ (k : ℕ) < N) (i j : Fin m) :
    ρ (sharpType K π hq m k i j) = ρ' (sharpType K π hq m k i j) := by
  rw [sharpType, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul, map_mul, h.apply_C]
  exact congrArg _ (h.apply_X _ hk)

/-- Specialisations that agree below `N` agree on the coefficients of degree less than `N` of the
integral part of `f^#`. -/
theorem AgreeBelow.apply_sharpBase (h : AgreeBelow N ρ ρ') (q : ℕ) (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree < N) : ρ (algebraMap _ _ (coeff n (sharpBase A q m i))) =
      ρ' (algebraMap _ _ (coeff n (sharpBase A q m i))) := by
  classical
  rw [coeff_sharpBase, map_add, map_add, map_add, map_sum, map_sum, map_sum, coeff_X,
    apply_ite (algebraMap (MvPolynomial (SIdx m) A) (MvPolynomial (SIdx m) K)), map_one, map_zero]
  congr 1
  · split_ifs <;> simp
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · change ρ (MvPolynomial.map _ (MvPolynomial.X _)) = ρ' (MvPolynomial.map _ (MvPolynomial.X _))
    rw [MvPolynomial.map_X]
    exact h.apply_X _ ((Finsupp.le_degree j n).trans_lt hn)
  · rw [map_zero, map_zero, map_zero]

/-- The degree of a quotient of a multi-index. -/
theorem mul_degree_quot {c : ℕ} {n : Fin m →₀ ℕ} (h : ∀ l, c ∣ n l) :
    c * (quot c n).degree = n.degree := by
  rw [← smul_eq_mul, ← map_nsmul, smul_quot h]

/-- The quotient of a nonzero multi-index is not zero. -/
theorem degree_quot_pos {c : ℕ} {n : Fin m →₀ ℕ} (h : ∀ l, c ∣ n l) (h0 : n ≠ 0) :
    0 < (quot c n).degree := Nat.pos_of_ne_zero fun h1 ↦ h0 <| by
  rw [← Finsupp.degree_eq_zero_iff, ← mul_degree_quot h, h1, mul_zero]

variable (π : A) {q : ℕ} (hq : 2 ≤ q)

/-- The coefficients of `f^#` of degree less than `N` see only the indeterminates of degree less
than `N`. -/
theorem AgreeBelow.modEqDegree_logSharp (h : AgreeBelow N ρ ρ') (i : Fin m) :
    ModEqDegree N (MvPowerSeries.map ρ (logSharp A K π hq m i))
      (MvPowerSeries.map ρ' (logSharp A K π hq m i)) := by
  intro n hn
  rw [coeff_map, coeff_map]
  induction hd : n.degree using Nat.strong_induction_on generalizing n ρ ρ' i with
  | _ d ih =>
  rcases eq_or_ne n 0 with rfl | h0
  · rw [coeff_zero_eq_constantCoeff_apply, logSharp_eq, constantCoeff_functionalEquationSeries,
      map_zero, map_zero]
  rw [logSharp_eq, coeff_functionalEquationSeries hq _ _ h0, ← logSharp_eq, map_add, map_add,
    h.apply_sharpBase q i hn, map_sum, map_sum]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hdeg := mul_degree_quot (mem_filter.1 hk).2
  have hpos := degree_quot_pos (mem_filter.1 hk).2 h0
  have hq1 : 2 ≤ q ^ (k + 1) := hq.trans (le_self_pow (by omega) k.succ_ne_zero)
  rw [map_sum, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, h.apply_sharpType π hq _ (by
    rw [Nat.succPNat_coe, Nat.succ_eq_add_one]; nlinarith)]
  congr 1
  exact ih _ (by nlinarith) (h.comp_expand q (k + 1)) j _ (by nlinarith) rfl

open scoped Classical in
/-- The difference of two specialisations of a coefficient of degree `N` of `f^#`. -/
theorem AgreeBelow.coeff_logSharp_sub (h : AgreeBelow N ρ ρ') (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) (h0 : n ≠ 0) :
    ρ (coeff n (logSharp A K π hq m i)) - ρ' (coeff n (logSharp A K π hq m i)) =
      ρ (algebraMap _ _ (coeff n (sharpBase A q m i))) -
        ρ' (algebraMap _ _ (coeff n (sharpBase A q m i))) +
      ∑ k ∈ (range N).filter fun k ↦ ∀ l, q ^ (k + 1) ∣ n l, ∑ j,
        (ρ (sharpType K π hq m k.succPNat i j) - ρ' (sharpType K π hq m k.succPNat i j)) *
          ρ' (((MvPolynomial.expand q).toRingHom ^ (k + 1))
            (coeff (quot (q ^ (k + 1)) n) (logSharp A K π hq m j))) := by
  subst hn
  rw [logSharp_eq, coeff_functionalEquationSeries hq _ _ h0, ← logSharp_eq, map_add, map_add,
    map_sum, map_sum, add_sub_add_comm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hdeg := mul_degree_quot (mem_filter.1 hk).2
  have hpos := degree_quot_pos (mem_filter.1 hk).2 h0
  have hq1 : 2 ≤ q ^ (k + 1) := hq.trans (le_self_pow (by omega) k.succ_ne_zero)
  rw [map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 := (h.comp_expand q (k + 1)).modEqDegree_logSharp π hq j (quot (q ^ (k + 1)) n)
    (by nlinarith)
  rw [coeff_map, coeff_map, RingHom.comp_apply, RingHom.comp_apply] at h1
  rw [map_mul, map_mul, h1, sub_mul]

/-- A multi-index of degree `1` is some `e(j)`. -/
theorem exists_eq_single_of_degree_eq_one {n : Fin m →₀ ℕ} (hn : n.degree = 1) :
    ∃ j, n = Finsupp.single j 1 :=
  (Finsupp.sum_eq_one_iff n).1 ((Finsupp.degree_apply n).symm.trans hn)

/-- A multi-index of degree `c` that is divisible by `c` is some `c e(j)`. -/
theorem exists_eq_single_of_dvd {c : ℕ} (hc : c ≠ 0) {n : Fin m →₀ ℕ} (hn : n.degree = c)
    (h : ∀ l, c ∣ n l) : ∃ j, quot c n = Finsupp.single j 1 ∧ n = Finsupp.single j c := by
  obtain ⟨j, hj⟩ := exists_eq_single_of_degree_eq_one (n := quot c n)
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) (by rw [mul_degree_quot h, hn, mul_one]))
  refine ⟨j, hj, ?_⟩
  rw [← smul_quot h, hj, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Mixed coefficients of degree `N` of `f^#` see only the indeterminates of degree less than `N`.
-/
theorem AgreeBelow.coeff_logSharp_of_mixed (h : AgreeBelow N ρ ρ') (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) (h0 : n ≠ 0) (hmix : ∀ j, n ≠ Finsupp.single j N) :
    ρ (coeff n (logSharp A K π hq m i)) = ρ' (coeff n (logSharp A K π hq m i)) := by
  classical
  have hbase : coeff n (sharpBase A q m i) = coeff n (X i) := by
    rw [coeff_sharpBase, sum_eq_zero, add_zero]
    intro j _
    refine dif_neg fun hj ↦ hmix j ?_
    rw [← hn, hj.1, Finsupp.degree_single, ← hj.1]
  have hX : ρ (algebraMap (MvPolynomial (SIdx m) A) _ (coeff n (X i))) =
      ρ' (algebraMap (MvPolynomial (SIdx m) A) _ (coeff n (X i))) := by
    rw [coeff_X]
    split_ifs <;> simp
  rw [← sub_eq_zero, h.coeff_logSharp_sub π hq i hn h0, hbase, hX, sub_self, zero_add]
  refine sum_eq_zero fun k hk ↦ sum_eq_zero fun j _ ↦ ?_
  rw [h.apply_sharpType π hq k.succPNat, sub_self, zero_mul]
  have hd := (mem_filter.1 hk).2
  refine lt_of_le_of_ne ?_ fun hc ↦ ?_
  · rw [← hn, ← mul_degree_quot hd]
    exact Nat.le_mul_of_pos_right _ (degree_quot_pos hd h0)
  · obtain ⟨j, -, hj⟩ := exists_eq_single_of_dvd (c := q ^ (k + 1)) (by positivity)
      (hn.trans hc.symm) hd
    exact hmix j (hj.trans (congrArg _ hc))

/-- The factor of the indeterminates `S_N(i, j)` in `f^#`: `π⁻¹` if `N` is a power of `q`, else
`1`. -/
def leadFactor (K : Type*) {A : Type*} [CommRing A] [Field K] [Algebra A K] (π : A) (q N : ℕ) : K :=
  if q ^ Nat.log q N = N then (algebraMap A K π)⁻¹ else 1

/-- The coefficients of `X_jᴺ` in `f^#` depend on `S_N(i, j)` linearly. -/
theorem AgreeBelow.coeff_logSharp_single (h : AgreeBelow N ρ ρ') (i j : Fin m) (hN : 2 ≤ N) :
    ρ (coeff (Finsupp.single j N) (logSharp A K π hq m i)) -
      ρ' (coeff (Finsupp.single j N) (logSharp A K π hq m i)) =
    ρ' (MvPolynomial.C (leadFactor K π q N)) * (ρ (MvPolynomial.X (.inr (⟨N, hN⟩, i, j))) -
      ρ' (MvPolynomial.X (.inr (⟨N, hN⟩, i, j)))) := by
  classical
  have h0 : Finsupp.single j N ≠ 0 := by simpa using by omega
  have hbase : coeff (Finsupp.single j N) (sharpBase A q m i) =
      if q ^ Nat.log q N = N then 0 else MvPolynomial.X (.inr (⟨N, hN⟩, i, j)) := by
    have hval := Finsupp.single_eq_same (a := j) (b := N)
    rw [coeff_sharpBase, coeff_X, if_neg, zero_add, sum_eq_single j]
    · split_ifs with h1 h2 h2
      · exact absurd (by rw [hval]; exact h2) h1.2.2
      · exact congrArg (fun k : {n : ℕ // 2 ≤ n} ↦
          (MvPolynomial.X (.inr (k, i, j)) : MvPolynomial (SIdx m) A)) (Subtype.ext hval)
      · rfl
      · exact absurd ⟨by rw [hval], by rwa [hval], by rwa [hval]⟩ h1
    · intro l _ hl
      refine dif_neg fun h ↦ ?_
      rw [Finsupp.single_eq_of_ne hl] at h
      omega
    · exact fun h ↦ absurd (mem_univ j) h
    · intro h
      have := congrArg Finsupp.degree h
      rw [Finsupp.degree_single, Finsupp.degree_single] at this
      omega
  have hlt (k : ℕ) (hk : q ^ (k + 1) ≠ N) (hd : ∀ l, q ^ (k + 1) ∣ Finsupp.single j N l)
      (l : Fin m) :
      ρ (sharpType K π hq m k.succPNat i l) - ρ' (sharpType K π hq m k.succPNat i l) = 0 := by
    rw [h.apply_sharpType π hq k.succPNat, sub_self]
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) ?_) hk
    rw [← Finsupp.single_eq_same (a := j) (b := N)]
    exact hd j
  rw [h.coeff_logSharp_sub π hq i (Finsupp.degree_single j N) h0, hbase, leadFactor]
  split_ifs with hpow
  · obtain ⟨k, hk⟩ : ∃ k, Nat.log q N = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
      rw [h, pow_zero] at hpow
      omega
    rw [hk] at hpow
    rw [map_zero, map_zero, map_zero, sub_self, zero_add, sum_eq_single k]
    · have hquot : quot (q ^ (k + 1)) (Finsupp.single j N) = Finsupp.single j 1 := by
        rw [quot, Finsupp.mapRange_single, hpow, Nat.div_self (by omega)]
      have hlin (l : Fin m) : coeff (Finsupp.single j 1) (logSharp A K π hq m l) =
          if l = j then 1 else 0 := by
        rw [modEqDegree_two_logSharp K π hq m l _ (by rw [Finsupp.degree_single]; omega), coeff_X]
        exact if_congr (by rw [Finsupp.single_left_inj one_ne_zero, eq_comm]) rfl rfl
      have hindex : (MvPolynomial.X (.inr (⟨q ^ (k.succPNat : ℕ),
          hq.trans (le_self_pow (by omega) k.succPNat.ne_zero)⟩, i, j)) : MvPolynomial (SIdx m) K) =
          MvPolynomial.X (.inr (⟨N, hN⟩, i, j)) :=
        congrArg (fun k : {n : ℕ // 2 ≤ n} ↦
          (MvPolynomial.X (.inr (k, i, j)) : MvPolynomial (SIdx m) K)) (Subtype.ext hpow)
      rw [hquot, sum_eq_single j]
      · rw [hlin, if_pos rfl, map_one, map_one, mul_one, sharpType, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, hindex, map_mul, map_mul, h.apply_C, mul_sub]
      · intro l _ hl
        rw [hlin, if_neg hl, map_zero, map_zero, mul_zero]
      · exact fun h ↦ absurd (mem_univ j) h
    · intro l hl hlk
      refine sum_eq_zero fun j' _ ↦ ?_
      rw [hlt l (fun h ↦ hlk ?_) (mem_filter.1 hl).2, zero_mul]
      exact Nat.succ_injective (Nat.pow_right_injective hq (h.trans hpow.symm))
    · refine fun hk ↦ absurd (mem_filter.2 ⟨mem_range.2 ?_, fun l ↦ ?_⟩) hk
      · have : k + 1 < q ^ (k + 1) := Nat.lt_pow_self hq
        omega
      · rw [hpow, Finsupp.single_apply]
        split_ifs
        exacts [dvd_rfl, dvd_zero _]
  · rw [map_one, map_one, one_mul, sum_eq_zero, add_zero]
    · change ρ (MvPolynomial.map _ (MvPolynomial.X _)) -
        ρ' (MvPolynomial.map _ (MvPolynomial.X _)) = _
      rw [MvPolynomial.map_X]
    · intro k hk
      refine sum_eq_zero fun l _ ↦ ?_
      rw [hlt k (fun h ↦ hpow ?_) (mem_filter.1 hk).2, zero_mul]
      rw [← h, Nat.log_pow hq]

/-- The coefficients of `f^S` of degree less than `N` see only the indeterminates of degree less
than `N`. -/
theorem AgreeBelow.modEqDegree_logS (h : AgreeBelow N ρ ρ') (i : Fin m) :
    ModEqDegree N (MvPowerSeries.map ρ (logS K m i)) (MvPowerSeries.map ρ' (logS K m i)) := by
  intro n hn
  rw [coeff_map, coeff_map]
  change ρ (logS K m i n) = ρ' (logS K m i n)
  rw [logS]
  split_ifs
  exacts [h.apply_X _ hn, by rw [map_one, map_one], by rw [map_zero, map_zero]]

/-- The specialised `f^{S#}` as a composition. -/
theorem map_logSSharp (ρ : MvPolynomial (SIdx m) K →+* R) (i : Fin m) :
    MvPowerSeries.map ρ (logSSharp A K π hq m i) =
      (MvPowerSeries.map ρ (logSharp A K π hq m i)).subst
        fun k ↦ MvPowerSeries.map ρ (logS K m k) :=
  map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_of_modEqDegree
    (modEqDegree_two_logS K m))) _

/-- The difference of two specialisations of a coefficient of degree `N` of `f^{S#}`. -/
theorem AgreeBelow.coeff_logSSharp_sub (h : AgreeBelow N ρ ρ') (i : Fin m) {n : Fin m →₀ ℕ}
    (hn : n.degree = N) :
    ρ (coeff n (logSSharp A K π hq m i)) - ρ' (coeff n (logSSharp A K π hq m i)) =
      ρ (coeff n (logSharp A K π hq m i)) - ρ' (coeff n (logSharp A K π hq m i)) +
        (ρ (coeff n (logS K m i)) - ρ' (coeff n (logS K m i))) := by
  have hc (ρ : MvPolynomial (SIdx m) K →+* R) (k : Fin m) :
      constantCoeff (MvPowerSeries.map ρ (logS K m k)) = 0 := by
    rw [constantCoeff_map, constantCoeff_of_modEqDegree (modEqDegree_two_logS K m), map_zero]
  have h1 := coeff_subst_sub_subst (modEqDegree_map_X ρ (modEqDegree_two_logSharp K π hq m i))
    h.modEqDegree_logS (hc ρ) (hc ρ') hn.le
  have h2 := modEqDegree_subst_of_order (N := N)
    (δ := MvPowerSeries.map ρ (logSharp A K π hq m i) -
      MvPowerSeries.map ρ' (logSharp A K π hq m i))
    (fun n hn ↦ by rw [map_sub, h.modEqDegree_logSharp π hq i n hn, sub_self, map_zero])
    (fun k ↦ modEqDegree_map_X ρ' (modEqDegree_two_logS K m k)) (hc ρ') (fun k ↦ constantCoeff_X k)
    n (by omega)
  rw [subst_self, id, subst_sub (hasSubst_of_constantCoeff_zero (hc ρ'))] at h2
  rw [← coeff_map, ← coeff_map, map_logSSharp, map_logSSharp]
  simp only [map_sub, coeff_map] at h1 h2 ⊢
  linear_combination h1 + h2

/-- The coefficients of `f^{S#}` of degree less than `N` see only the indeterminates of degree less
than `N`. -/
theorem AgreeBelow.modEqDegree_logSSharp (h : AgreeBelow N ρ ρ') (i : Fin m) :
    ModEqDegree N (MvPowerSeries.map ρ (logSSharp A K π hq m i))
      (MvPowerSeries.map ρ' (logSSharp A K π hq m i)) := by
  intro n hn
  have h1 := h.modEqDegree_logSharp π hq i n hn
  have h2 := h.modEqDegree_logS i n hn
  rw [coeff_map, coeff_map] at h1 h2 ⊢
  rw [← sub_eq_zero, (h.mono hn.le).coeff_logSSharp_sub π hq i rfl, h1, h2, sub_self, sub_self,
    add_zero]

/-- The factor of an indeterminate in `f^{S#}`. -/
def indexFactor (K : Type*) {A : Type*} [CommRing A] [Field K] [Algebra A K] (π : A) (q : ℕ)
    {m : ℕ} : SIdx m → K
  | .inl _ => 1
  | .inr s => leadFactor K π q s.1.1

/-- The coefficient of an indeterminate of degree `N` in `f^{S#}` depends on it linearly. -/
theorem AgreeBelow.coeff_logSSharp_index (h : AgreeBelow N ρ ρ') {s : SIdx m}
    (hs : indexDegree s = N) :
    ρ (coeff (indexExponent s) (logSSharp A K π hq m (indexComponent s))) -
      ρ' (coeff (indexExponent s) (logSSharp A K π hq m (indexComponent s))) =
    ρ' (MvPolynomial.C (indexFactor K π q s)) *
      (ρ (MvPolynomial.X s) - ρ' (MvPolynomial.X s)) := by
  rw [h.coeff_logSSharp_sub π hq _ ((degree_indexExponent s).trans hs)]
  rcases s with ⟨⟨n, hn⟩, i⟩ | ⟨⟨k, hk⟩, i, j⟩
  · have hS : coeff n (logS K m i) = MvPolynomial.X (.inl (⟨n, hn⟩, i)) := dif_pos hn
    change ρ (coeff n (logSharp A K π hq m i)) - ρ' (coeff n (logSharp A K π hq m i)) +
      (ρ (coeff n (logS K m i)) - ρ' (coeff n (logS K m i))) = ρ' (MvPolynomial.C 1) * _
    rw [h.coeff_logSharp_of_mixed π hq i hs (fun h0 ↦ absurd hn.1 (by
      rw [show n = 0 from h0, map_zero]; omega)) fun j ↦ hn.2 j N, sub_self, zero_add, hS, map_one,
      map_one, one_mul]
  · obtain rfl : k = N := hs
    have hS : coeff (Finsupp.single j k) (logS K m i) = 0 := by
      refine (dif_neg fun h ↦ h.2 j k rfl).trans (if_neg fun h ↦ ?_)
      have := congrArg Finsupp.degree h
      rw [Finsupp.degree_single, Finsupp.degree_single] at this
      omega
    change ρ (coeff (Finsupp.single j k) (logSharp A K π hq m i)) -
      ρ' (coeff (Finsupp.single j k) (logSharp A K π hq m i)) +
      (ρ (coeff (Finsupp.single j k) (logS K m i)) -
        ρ' (coeff (Finsupp.single j k) (logS K m i))) = _
    rw [hS, map_zero, map_zero, sub_self, add_zero, h.coeff_logSharp_single π hq i j hk]
    rfl

end ComplementaryLemmas.FunctionalEquation
