import Canon.AlgebraicTopology.Bordism.CharacteristicSeries
import Mathlib.Algebra.DualNumber

noncomputable section

open PowerSeries Bordism DualNumber

namespace BordismCharacteristicSeriesSanity

/-- The partition `(1, …, 1) ⊢ k`. -/
def ones (k : ℕ) : Nat.Partition k where
  parts := Multiset.replicate k 1
  parts_pos h := by rw [Multiset.eq_of_mem_replicate h]; exact one_pos
  parts_sum := by simp

theorem eq_ones {k : ℕ} (μ : Nat.Partition k) (h : ∀ i ∈ μ.parts, i = 1) : μ = ones k := by
  have hμ : μ.parts = Multiset.replicate (Multiset.card μ.parts) 1 :=
    Multiset.eq_replicate_card.2 h
  have hk : Multiset.card μ.parts = k := by
    simpa using (congrArg Multiset.sum hμ.symm).trans μ.parts_sum
  exact Nat.Partition.ext (hμ.trans (by rw [hk]; rfl))

theorem ones_ne_indiscrete (k : ℕ) : ones (k + 1 + 1) ≠ Nat.Partition.indiscrete (k + 1 + 1) := by
  intro h
  have := congrArg (fun p : Nat.Partition (k + 1 + 1) => Multiset.card p.parts) h
  simp [ones, Nat.Partition.indiscrete_parts] at this

/-- The genus `M⁴ᵏ ↦ cᵏ pₖ[M]`, `pₖ = s_{(1,…,1)}`: `⟨Πᵢ (1 + c xᵢ²), [M]⟩`. Multiplicative since
`(1, …, 1) ⊢ k + l` splits only as `(1, …, 1) ∪ (1, …, 1)`. -/
def scaleGenus {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) : HirzebruchGenus A where
  toFun k :=
    { toFun := fun s => c ^ k * algebraMap ℚ A (s (ones k))
      map_add' := fun s t => by simp [mul_add]
      map_smul' := fun r s => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
        ring }
  map_one := by simp
  map_mul k l s t := by
    have h : sNumbersProd s t (ones (k + l)) = s (ones k) * t (ones l) := by
      rw [sNumbersProd, Finset.sum_eq_single (ones k, ones l)]
      · rintro ⟨μ, ν⟩ hμν hne
        have hsum : μ.parts + ν.parts = Multiset.replicate (k + l) 1 := (Finset.mem_filter.1 hμν).2
        refine absurd (Prod.ext (eq_ones μ fun i hi => ?_) (eq_ones ν fun i hi => ?_)) hne
        · exact Multiset.eq_of_mem_replicate (by rw [← hsum]; exact Multiset.mem_add.2 (.inl hi))
        · exact Multiset.eq_of_mem_replicate (by rw [← hsum]; exact Multiset.mem_add.2 (.inr hi))
      · intro h
        refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) h
        show Multiset.replicate k 1 + Multiset.replicate l 1 = Multiset.replicate (k + l) 1
        rw [Multiset.replicate_add]
    show c ^ (k + l) * algebraMap ℚ A (sNumbersProd s t (ones (k + l))) =
      c ^ k * algebraMap ℚ A (s (ones k)) * (c ^ l * algebraMap ℚ A (t (ones l)))
    rw [h, pow_add, map_mul]
    ring

theorem one_add_C_mul_X_sq_sub_one_pow {A : Type*} [CommRing A] (c : A) (m : ℕ) :
    (1 + C c * X ^ 2 - 1 : A⟦X⟧) ^ m = C (c ^ m) * X ^ (2 * m) := by
  rw [add_sub_cancel_left, mul_pow, ← map_pow, ← pow_mul]

/-- On a series with constant term `1`, the coefficients of `logOf K = (log A).subst (K - 1)` are
finite sums: `[xᵈ] log K = Σ_{1 ≤ m ≤ d} (-1)^{m+1}/m [xᵈ] (K - 1)ᵐ`. -/
theorem coeff_logOf_eq_sum {A : Type*} [CommRing A] [Algebra ℚ A] {K : A⟦X⟧}
    (hK : constantCoeff K = 1) (d : ℕ) :
    coeff d (logOf K) =
      ∑ m ∈ Finset.Icc 1 d, ((-1) ^ (m + 1) / m : ℚ) • coeff d ((K - 1) ^ m) := by
  have h0 : constantCoeff (K - 1) = 0 := by rw [map_sub, map_one, hK, sub_self]
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' h0),
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 d) ?_]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_log, if_neg (by rw [Finset.mem_Icc] at hm; omega), algebraMap_smul]
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.coe_Icc, Set.mem_Icc]
    by_contra h
    apply hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [coeff_log, if_pos rfl, zero_smul]
    · have hX : (X : A⟦X⟧) ^ m ∣ (K - 1) ^ m := pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) m
      rw [X_pow_dvd_iff.1 hX d (by omega), smul_zero]

theorem constantCoeff_one_add_C_mul_X_sq {A : Type*} [CommRing A] (c : A) :
    constantCoeff (1 + C c * X ^ 2 : A⟦X⟧) = 1 := by
  rw [map_add, map_one, map_mul, constantCoeff_C, map_pow, constantCoeff_X,
    zero_pow two_ne_zero, mul_zero, add_zero]

/-- `1 + c x²`, an even series with constant term `1` (a point of the carrier of
`quadraticExpSetoid`). -/
def evenOneAdd {A : Type*} [CommRing A] (c : A) :
    {K : A⟦X⟧ // constantCoeff K = 1 ∧ ∀ n, Odd n → coeff n K = 0} :=
  ⟨1 + C c * X ^ 2, constantCoeff_one_add_C_mul_X_sq c, fun n hn => by
    have h2 : n ≠ 2 := fun h => Nat.not_even_iff_odd.2 hn (h ▸ even_two)
    rw [map_add, coeff_one, coeff_C_mul_X_pow, if_neg (Nat.ne_of_odd_add (by simpa using hn)),
      if_neg h2, add_zero]⟩

/-- The series `1`, the characteristic series of the trivial genus. -/
def evenOne {A : Type*} [CommRing A] :
    {K : A⟦X⟧ // constantCoeff K = 1 ∧ ∀ n, Odd n → coeff n K = 0} :=
  ⟨1, map_one _, fun n hn => by rw [coeff_one, if_neg (fun h => by subst h; simp at hn)]⟩

theorem derivative_log_mul_one_add_X {A : Type*} [CommRing A] [Algebra ℚ A] :
    d⁄dX A (log A) * (1 + X) = 1 := by
  rw [deriv_log]
  ext n
  rw [mul_add, mul_one, map_add, coeff_mk, coeff_one]
  rcases n with _ | n
  · rw [coeff_zero_mul_X, add_zero, if_pos rfl, pow_zero, map_one]
  · rw [coeff_succ_mul_X, coeff_mk, if_neg n.succ_ne_zero, pow_succ, mul_neg_one, map_neg,
      neg_add_cancel]

theorem subst_one {A : Type*} [CommRing A] [Algebra ℚ A] {b : A⟦X⟧} (hb : HasSubst b) :
    (1 : A⟦X⟧).subst b = (1 : A⟦X⟧) := by
  rw [← coe_substAlgHom hb, map_one]

theorem constantCoeff_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧}
    (hg : constantCoeff g = 0) : constantCoeff ((exp A).subst g) = 1 := by
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h : constantCoeff ((exp A - 1).subst g) = 0 :=
    constantCoeff_subst_eq_zero hg _ (by rw [map_sub, constantCoeff_exp, map_one, sub_self])
  rw [subst_sub hgs, subst_one hgs, map_sub, map_one, sub_eq_zero] at h
  exact h

/-- `log (exp g) = g` for `g(0) = 0`: both have constant term `0` and derivative `g'`. -/
theorem logOf_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧}
    (hg : constantCoeff g = 0) : logOf ((exp A).subst g) = g := by
  have : IsAddTorsionFree A := IsAddTorsionFree.of_module_rat A
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  set E : A⟦X⟧ := (exp A).subst g with hE
  have hEc : constantCoeff E = 1 := constantCoeff_subst_exp hg
  have hs : HasSubst (E - 1) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, map_one, hEc, sub_self])
  have hEX : (1 + X : A⟦X⟧).subst (E - 1) = E := by
    rw [subst_add hs, subst_X hs, subst_one hs, add_sub_cancel]
  refine derivative.ext ?_ (by rw [constantCoeff_logOf hEc, hg])
  rw [logOf_eq, derivative_subst hs, map_sub, Derivation.map_one_eq_zero, sub_zero, hE,
    derivative_subst hgs, derivative_exp, ← hE, ← mul_assoc]
  have key : (d⁄dX A (log A)).subst (E - 1) * E = 1 := by
    nth_rewrite 2 [← hEX]
    rw [← subst_mul hs, derivative_log_mul_one_add_X, subst_one hs]
  rw [key, one_mul]

/-- `exp(a x²) = (exp A).subst (a x²)`, an even series with constant term `1`. -/
def evenExp {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    {K : A⟦X⟧ // constantCoeff K = 1 ∧ ∀ n, Odd n → coeff n K = 0} :=
  ⟨(exp A).subst (C a * X ^ 2), constantCoeff_subst_exp (by
      rw [map_mul, map_pow, constantCoeff_X, zero_pow two_ne_zero, mul_zero]), fun n hn => by
    have hs : HasSubst (C a * X ^ 2 : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by
      rw [map_mul, map_pow, constantCoeff_X, zero_pow two_ne_zero, mul_zero])
    rw [coeff_subst' hs]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul_X_pow,
      if_neg (fun h => Nat.not_even_iff_odd.2 hn ⟨d, by omega⟩), smul_zero]⟩

/-- Test (Mercator series): `log(1 + c x²) = Σ_{m ≥ 1} (-1)^{m+1} cᵐ x^{2m}/m`, coefficientwise.
Catalogue: ht-def-characteristic-sequence-b2-b4-of-mspin-ko. -/
theorem coeff_logOf_one_add_C_mul_X_sq (c : ℚ) (d : ℕ) :
    coeff d (logOf (1 + C c * X ^ 2)) =
      ∑ m ∈ Finset.Icc 1 d, ((-1) ^ (m + 1) / m : ℚ) * (if d = 2 * m then c ^ m else 0) := by
  simp only [coeff_logOf_eq_sum (constantCoeff_one_add_C_mul_X_sq c),
    one_add_C_mul_X_sq_sub_one_pow, coeff_C_mul_X_pow, smul_eq_mul]

theorem logOf_one {A : Type*} [CommRing A] [Algebra ℚ A] : logOf (1 : A⟦X⟧) = 0 := by
  rw [logOf_eq, sub_self, subst_zero_of_constantCoeff_zero constantCoeff_log]

theorem sNumbersProd_indiscrete_two (s t : Nat.Partition 1 → ℚ) :
    sNumbersProd s t (Nat.Partition.indiscrete (1 + 1)) = 0 := by
  refine Finset.sum_eq_zero fun μν hμν => absurd (Finset.mem_filter.1 hμν).2 fun h => ?_
  rw [Nat.Partition.partition_one_parts, Nat.Partition.partition_one_parts,
    Nat.Partition.indiscrete_parts (by norm_num)] at h
  have := congrArg Multiset.card h
  simp at this

/-- `b₂` of `K = 1 + c x²` is `-c`: `log K = c x² + …` and `log K = -2 b₂ x²/2! + …`.
Catalogue: ht-def-characteristic-sequence-b2-b4-of-mspin-ko. -/
theorem characteristicSequence_two (c : ℚ) : characteristicSequence (1 + C c * X ^ 2) 2 = -c := by
  rw [characteristicSequence, coeff_logOf_one_add_C_mul_X_sq, smul_eq_mul,
    show Finset.Icc 1 2 = {1, 2} by decide]
  norm_num [Finset.sum_insert, Nat.factorial]

/-- `b₄` of `K = 1 + c x²` is `6c²`: the `x⁴` coefficient of `log K` is `-c²/2 = -2 b₄/4!`.
Catalogue: ht-def-characteristic-sequence-b2-b4-of-mspin-ko. -/
theorem characteristicSequence_four (c : ℚ) :
    characteristicSequence (1 + C c * X ^ 2) 4 = 6 * c ^ 2 := by
  rw [characteristicSequence, coeff_logOf_one_add_C_mul_X_sq, smul_eq_mul,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  norm_num [Finset.sum_insert, Nat.factorial]
  ring

/-- `b₆` of `K = 1 + c x²` is `-120c³`: the `x⁶` coefficient of `log K` is `c³/3 = -2 b₆/6!`.
Catalogue: ht-def-characteristic-sequence-b2-b4-of-mspin-ko. -/
theorem characteristicSequence_six (c : ℚ) :
    characteristicSequence (1 + C c * X ^ 2) 6 = -120 * c ^ 3 := by
  rw [characteristicSequence, coeff_logOf_one_add_C_mul_X_sq, smul_eq_mul,
    show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  norm_num [Finset.sum_insert, Nat.factorial]
  ring

/-- Degenerate case: the trivial genus, `K = 1`, has characteristic sequence `0`.
Catalogue: ht-def-characteristic-sequence-b2-b4-of-mspin-ko. -/
theorem characteristicSequence_one (n : ℕ) : characteristicSequence (1 : ℚ⟦X⟧) n = 0 := by
  rw [characteristicSequence, logOf_one, map_zero, smul_zero]

/-- `s_{(1)}[ℂP²] = p₁[ℂP²] = 3`, so `s_{(1,1)}[ℂP² × ℂP²] = 9` and
`s_{(2)}[ℂP² × ℂP²] = 0` (`s`-numbers `s_{(k)}` vanish on decomposables).
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
theorem sNumbersProd_cp2_cp2 :
    sNumbersProd (fun _ : Nat.Partition 1 => (3 : ℚ)) (fun _ => 3) (ones (1 + 1)) = 9 ∧
      sNumbersProd (fun _ : Nat.Partition 1 => (3 : ℚ)) (fun _ => 3)
        (Nat.Partition.indiscrete (1 + 1)) = 0 := by
  refine ⟨?_, sNumbersProd_indiscrete_two _ _⟩
  rw [sNumbersProd, Finset.sum_eq_single_of_mem (default, default)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) fun b _ hb => absurd (Subsingleton.elim b _) hb]
  · norm_num
  · rw [Nat.Partition.partition_one_parts]
    rfl

/-- Non-instance: `M ↦ s_{(k)}[M]` is additive but not multiplicative, so it is not a genus
(`s_{(2)}[ℂP² × ℂP²] = 0 ≠ s_{(1)}[ℂP²]²/9 = 1`).
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
theorem not_exists_sNumberGenus :
    ¬ ∃ φ : HirzebruchGenus ℚ, ∀ k s, φ.toFun k s = s (Nat.Partition.indiscrete k) := by
  rintro ⟨φ, hφ⟩
  have h := φ.map_mul 1 1 (fun _ => 1) (fun _ => 1)
  rw [hφ, hφ, sNumbersProd_indiscrete_two] at h
  norm_num at h

/-- Inhabitant: `HirzebruchGenus A` is inhabited (by `scaleGenus c`, any `c`).
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
theorem nonempty_hirzebruchGenus (A : Type*) [CommRing A] [Algebra ℚ A] :
    Nonempty (HirzebruchGenus A) :=
  ⟨scaleGenus 0⟩

/-- `K_φ(0) = 1`: the constant term is the genus of the point.
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
theorem constantCoeff_characteristicSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : HirzebruchGenus A) : constantCoeff φ.characteristicSeries = 1 := by
  have h : (Pi.single (Nat.Partition.indiscrete 0) 1 : Nat.Partition 0 → ℚ) = fun _ => 1 := by
    funext p
    rw [Subsingleton.elim p (Nat.Partition.indiscrete 0), Pi.single_eq_same]
  rw [← coeff_zero_eq_constantCoeff_apply, HirzebruchGenus.characteristicSeries, coeff_mk,
    if_pos Even.zero, Nat.zero_div, h, φ.map_one]

/-- The genus `cᵏ pₖ[M] = ⟨Πᵢ (1 + c xᵢ²), [M]⟩` has characteristic series `1 + c x²`.
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
theorem characteristicSeries_scaleGenus {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) :
    (scaleGenus c).characteristicSeries = 1 + C c * X ^ 2 := by
  ext d
  rw [HirzebruchGenus.characteristicSeries, coeff_mk, map_add, coeff_one, coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]
    change c ^ k * algebraMap ℚ A
      ((Pi.single (Nat.Partition.indiscrete k) 1 : Nat.Partition k → ℚ) (ones k)) = _
    rcases k with _ | _ | k
    · rw [Subsingleton.elim (ones 0) (Nat.Partition.indiscrete 0), Pi.single_eq_same]
      simp
    · rw [@Subsingleton.elim (Nat.Partition 1) _ (ones (0 + 1)) (Nat.Partition.indiscrete (0 + 1)),
        Pi.single_eq_same]
      simp
    · rw [Pi.single_apply, if_neg (ones_ne_indiscrete k), if_neg (by omega), if_neg (by omega)]
      simp
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), if_neg (by omega),
      if_neg (by omega)]
    simp

/-- `characteristicMap` starts at `b₂`: for `K = 1 + c x²`, `b₂ = -c`.
Catalogue: ht-con-the-characteristic-map-0-e-mspin-ko-b2-b4. -/
theorem characteristicMap_scaleGenus_zero (c : ℚ) : (scaleGenus c).characteristicMap 0 = -c := by
  rw [HirzebruchGenus.characteristicMap, characteristicSeries_scaleGenus]
  exact characteristicSequence_two c

/-- The second entry is `b₄`: for `K = 1 + c x²`, `b₄ = 6c²`.
Catalogue: ht-con-the-characteristic-map-0-e-mspin-ko-b2-b4. -/
theorem characteristicMap_scaleGenus_one (c : ℚ) :
    (scaleGenus c).characteristicMap 1 = 6 * c ^ 2 := by
  rw [HirzebruchGenus.characteristicMap, characteristicSeries_scaleGenus]
  exact characteristicSequence_four c

theorem logOf_one_add_eps : logOf (1 + C (ε : DualNumber ℚ) * X ^ 2) = C ε * X ^ 2 := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_logOf_eq_sum (constantCoeff_one_add_C_mul_X_sq _)]
  simp only [one_add_C_mul_X_sq_sub_one_pow, coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge d 1 with hd | hd
  · obtain rfl : d = 0 := by omega
    simp
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro m hm hm1
      have : (ε : DualNumber ℚ) ^ m = 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by rw [Finset.mem_Icc] at hm; omega⟩
        rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      simp [this]
    · exact fun h => absurd (Finset.mem_Icc.2 ⟨le_rfl, hd⟩) h

/-- The quadratic ambiguity: `scaleGenus ε` (`ε p₁` in degree 4) and the trivial genus agree on
string manifolds, and their series `1 + ε x² = exp(ε x²)` and `1` have the same class.
Catalogue: ht-def-characteristic-series-k-z-of-a-multiplicative-map-moh8i-tmf. -/
theorem stringCharacteristicSeries_scaleGenus_eps :
    (scaleGenus (ε : DualNumber ℚ)).stringCharacteristicSeries =
      (scaleGenus 0).stringCharacteristicSeries := by
  refine Quotient.sound ⟨-ε, ?_⟩
  change logOf (scaleGenus (0 : DualNumber ℚ)).characteristicSeries =
    logOf (scaleGenus ε).characteristicSeries + C (-ε) * X ^ 2
  rw [characteristicSeries_scaleGenus, characteristicSeries_scaleGenus, logOf_one_add_eps,
    map_zero, zero_mul, add_zero, logOf_one, map_neg]
  ring

/-- Non-instance: `1 + c x²`, `c ≠ 0`, is not `exp(a x²)`: its class is not that of `1`.
Catalogue: ht-def-characteristic-series-k-z-of-a-multiplicative-map-moh8i-tmf. -/
theorem mk_one_add_C_mul_X_sq_ne (c : ℚ) (hc : c ≠ 0) :
    Quotient.mk (quadraticExpSetoid ℚ) (evenOneAdd c) ≠ Quotient.mk _ evenOne := by
  intro h
  have h4 := congrArg (fun K : StringCharacteristicSeries ℚ =>
    StringCharacteristicSeries.characteristicSequence K 4 (by norm_num)) h
  change characteristicSequence (1 + C c * X ^ 2) 4 = characteristicSequence 1 4 at h4
  rw [characteristicSequence_four, characteristicSequence_one] at h4
  have h2 : c ^ 2 = 0 := by linarith
  exact hc ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- Degenerate case: `exp(a x²)` is `1 · exp(a x²)`, so its class is the class of `1`, for every
`a ∈ A`; the carrier contains no other identification of constants (`0`, `2` are not in it).
Catalogue: ht-def-characteristic-series-k-z-of-a-multiplicative-map-moh8i-tmf. -/
theorem mk_evenExp_eq_mk_one {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    Quotient.mk (quadraticExpSetoid A) (evenExp a) = Quotient.mk _ evenOne := by
  refine Quotient.sound ⟨-a, ?_⟩
  change logOf (1 : A⟦X⟧) = logOf ((exp A).subst (C a * X ^ 2)) + C (-a) * X ^ 2
  rw [logOf_one, logOf_subst_exp (by
      rw [map_mul, map_pow, constantCoeff_X, zero_pow two_ne_zero, mul_zero]), map_neg, neg_mul,
    add_neg_cancel]

/-- `g₄` of the class of `1 + c x²` is `6c²`.
Catalogue: ht-def-characteristic-sequence-g4-g6-of-a-multiplicative-map-moh8i. -/
theorem characteristicSequence_mk_four (c : ℚ) :
    StringCharacteristicSeries.characteristicSequence
      (Quotient.mk (quadraticExpSetoid ℚ) (evenOneAdd c)) 4 (by norm_num) = 6 * c ^ 2 :=
  characteristicSequence_four c

/-- Degenerate case: the class of `1` (the trivial string genus) has `gₙ = 0`.
Catalogue: ht-def-characteristic-sequence-g4-g6-of-a-multiplicative-map-moh8i. -/
theorem characteristicSequence_mk_one (n : ℕ) (hn : 2 < n) :
    StringCharacteristicSeries.characteristicSequence
      (Quotient.mk (quadraticExpSetoid ℚ) evenOne) n hn = 0 :=
  characteristicSequence_one n

/-- `stringCharacteristicMap` starts at `g₄`: for `K = 1 + c x²`, `g₄ = 6c²`.
Catalogue: ht-con-the-characteristic-map-0-e-moh8i-tmf-g2-g4. -/
theorem stringCharacteristicMap_scaleGenus_zero (c : ℚ) :
    (scaleGenus c).stringCharacteristicMap 0 = 6 * c ^ 2 := by
  change characteristicSequence (scaleGenus c).characteristicSeries 4 = _
  rw [characteristicSeries_scaleGenus]
  exact characteristicSequence_four c

/-- The second entry is `g₆`: for `K = 1 + c x²`, `g₆ = -120c³`.
Catalogue: ht-con-the-characteristic-map-0-e-moh8i-tmf-g2-g4. -/
theorem stringCharacteristicMap_scaleGenus_one (c : ℚ) :
    (scaleGenus c).stringCharacteristicMap 1 = -120 * c ^ 3 := by
  change characteristicSequence (scaleGenus c).characteristicSeries 6 = _
  rw [characteristicSeries_scaleGenus]
  exact characteristicSequence_six c

end BordismCharacteristicSeriesSanity
