import Canon.Lemmas.CyclicExpansion.Closure
import Canon.Lemmas.CyclicExpansion.CotTerm
import Canon.Lemmas.CyclicExpansion.InversePow

/-!
# Sums over a period of products of discrete cotangents

For shifts `c` from a finite set `E` the sum over `s` (the `s ≡ -e` left out) of
`Y ^ (n s) ∏_c cot(s + c)` is `O(r ^ k)` in the coefficient norm, `k` the number of factors.  The
addition law reduces it to power sums times products of cotangents at fixed integers, and `r ^ (-j)`
times such a product of `j ≥ 2` factors is a cyclic sum up to `O(1/r)`.

## Main results

* `CyclicExpansion.isOrder_prodSum`: the bound.
* `CyclicExpansion.isCyclic_prod_cotTerm_mul_prodSum`: the cyclic sums.
-/

noncomputable section

namespace CyclicExpansion

open Finset Polynomial Filter Closure

/-- The real form of the cyclotomic field of level `2r`. -/
abbrev LevelRing (r : ℕ) : Type :=
  AdjoinRoot (cyclotomic (2 * (2 * r)) ℝ)

/-- A family of norm `O(r ^ k)`. -/
def IsOrder (X : (r : ℕ) → LevelRing r) (k : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ r in atTop, coeffNorm (2 * r) (X r) ≤ C * (r : ℝ) ^ k

/-- A family that is a cyclic sum up to `O(1/r)`. -/
def IsCyclic (X : (r : ℕ) → LevelRing r) : Prop :=
  ∃ (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (C : ℝ), (∀ α, f α ∈ classC) ∧
    ∀ᶠ r in atTop, coeffNorm (2 * r) (X r - cyclicSum (2 * r) β f) ≤ C / r

/-- The norm is submultiplicative. -/
theorem coeffNorm_mul_le {p : ℕ} (hp : p ≠ 0) (y z : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (y * z) ≤ coeffNorm p y * coeffNorm p z := by
  have key : ∀ c : Fin (p + 1) → ℝ, ∑ n, c n • AdjoinRoot.root _ ^ (n : ℕ) = y →
      coeffNorm p (y * z) ≤ (∑ n, |c n|) * coeffNorm p z := fun c hc => by
    rw [← hc, sum_mul, sum_mul]
    refine (le_sum_of_subadditive (coeffNorm p) (coeffNorm_zero p).le (coeffNorm_add_le p hp)
      _ _).trans (sum_le_sum fun n _ => ?_)
    rw [smul_mul_assoc, coeffNorm_smul]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
    have h := coeffNorm_zpow_mul p hp ((n : ℕ) : ℤ) z
    rwa [zpow_natCast, Units.val_pow_eq_pow_val] at h
  rcases (coeffNorm_nonneg p z).eq_or_lt with hz | hz
  · obtain ⟨c, hc⟩ := exists_repr p hp y
    exact (key c hc).trans (by rw [← hz, mul_zero, mul_zero])
  rw [← div_le_iff₀ hz]
  exact le_sInf_sum_abs _ (exists_repr p hp y) fun c hc => (div_le_iff₀ hz).2 (key c hc)

/-- A scalar has norm at most its absolute value. -/
theorem coeffNorm_algebraMap_le {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    coeffNorm p (algebraMap ℝ (AdjoinRoot (cyclotomic (2 * p) ℝ)) t) ≤ |t| := by
  rw [Algebra.algebraMap_eq_smul_one, coeffNorm_smul, coeffNorm_one p hp, mul_one]

section Order

variable {X Z : (r : ℕ) → LevelRing r} {k l : ℕ}

/-- Families agreeing at the large ranks have the same order. -/
theorem IsOrder.congr (h : IsOrder X k) (he : ∀ᶠ r in atTop, X r = Z r) : IsOrder Z k :=
  h.imp fun _ hC => (hC.and he).mono fun _ hr => hr.2 ▸ hr.1

/-- The order may be raised. -/
theorem IsOrder.mono (h : IsOrder X k) (hkl : k ≤ l) : IsOrder X l := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, (hC.and (eventually_ge_atTop 1)).mono fun r hr => hr.1.trans ?_⟩
  exact mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by exact_mod_cast hr.2) hkl)
    (by positivity) (abs_nonneg C)

/-- Orders are stable under sums. -/
theorem IsOrder.add (h : IsOrder X k) (h' : IsOrder Z k) :
    IsOrder (fun r => X r + Z r) k := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', ((hC.and hC').and (eventually_ge_atTop 1)).mono fun r hr => ?_⟩
  rw [add_mul]
  exact (coeffNorm_add_le _ (by omega) _ _).trans (add_le_add hr.1.1 hr.1.2)

/-- Orders are stable under negation. -/
theorem IsOrder.neg (h : IsOrder X k) : IsOrder (fun r => -X r) k :=
  h.imp fun _ hC => hC.mono fun r hr => by rwa [coeffNorm_neg]

/-- Orders are stable under differences. -/
theorem IsOrder.sub (h : IsOrder X k) (h' : IsOrder Z k) :
    IsOrder (fun r => X r - Z r) k := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Orders add under products. -/
theorem IsOrder.mul (h : IsOrder X k) (h' : IsOrder Z l) :
    IsOrder (fun r => X r * Z r) (k + l) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨|C| * |C'|, ((hC.and hC').and (eventually_ge_atTop 1)).mono fun r hr => ?_⟩
  refine (coeffNorm_mul_le (by omega) _ _).trans ((mul_le_mul hr.1.1 hr.1.2
    (coeffNorm_nonneg _ _) ((coeffNorm_nonneg _ _).trans hr.1.1)).trans ?_)
  rw [pow_add, mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_mul C C').le) (by positivity)

/-- A scalar has order `0`. -/
theorem isOrder_const (t : ℝ) : IsOrder (fun r => algebraMap ℝ (LevelRing r) t) 0 :=
  ⟨|t|, (eventually_ge_atTop 1).mono fun r hr => by
    rw [pow_zero, mul_one]
    exact coeffNorm_algebraMap_le (by omega) t⟩

/-- A power of `Y` has order `0`. -/
theorem isOrder_zpow (a : ℤ) : IsOrder (fun r => ((fourthUnit r ^ a : _ˣ) : LevelRing r)) 0 :=
  ⟨1, (eventually_ge_atTop 1).mono fun r hr => by
    beta_reduce
    rw [pow_zero, mul_one, fourthUnit, ← zpow_natCast, ← zpow_mul]
    exact (coeffNorm_zpow _ (by omega) _).le⟩

/-- Orders are stable under multiplication by a power of `Y`. -/
theorem IsOrder.zpow_mul (h : IsOrder X k) (a : ℤ) :
    IsOrder (fun r => ((fourthUnit r ^ a : _ˣ) : LevelRing r) * X r) k := by
  simpa only [zero_add] using (isOrder_zpow a).mul h

/-- Orders are stable under scaling. -/
theorem IsOrder.const_mul (h : IsOrder X k) (t : ℝ) :
    IsOrder (fun r => algebraMap ℝ (LevelRing r) t * X r) k := by
  simpa only [zero_add] using (isOrder_const t).mul h

/-- A finite sum of families of order `k`. -/
theorem IsOrder.sum {ι : Type*} (s : Finset ι) {W : ι → (r : ℕ) → LevelRing r}
    (h : ∀ i ∈ s, IsOrder (W i) k) : IsOrder (fun r => ∑ i ∈ s, W i r) k := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, Eventually.of_forall fun r => by simp [coeffNorm_zero]⟩
  | cons a s ha ih =>
    simp only [sum_cons]
    exact (h a (mem_cons_self a s)).add (ih fun i hi => h i (mem_cons_of_mem hi))

/-- A fixed integer is not a multiple of a large rank, unless it is zero. -/
theorem eventually_not_dvd {d : ℤ} (hd : d ≠ 0) : ∀ᶠ r : ℕ in atTop, ¬(r : ℤ) ∣ d :=
  (eventually_gt_atTop d.natAbs).mono fun r hr h => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Int.natCast_dvd.1 h)
    omega

/-- The inverse `1/(Y ^ d - 1)` has order `1`, being the first Bernoulli sum. -/
theorem isOrder_inverse {d : ℤ} (hd : d ≠ 0) :
    IsOrder (fun r => Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1)) 1 := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun 1).continuousOn
  refine ⟨b, ((eventually_not_dvd hd).and (eventually_ge_atTop 1)).mono fun r ⟨hd', hr⟩ => ?_⟩
  have hr0 : r ≠ 0 := by omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d % r :=
    ⟨(d % r).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have hY : ((fourthUnit r ^ d : _ˣ) : LevelRing r) = AdjoinRoot.root _ ^ (4 * n) := by
    rw [fourthUnit_zpow_congr hr0 (x := (n : ℤ)) (x' := d)
      (by rw [hn]; exact Int.dvd_self_sub_emod),
      zpow_natCast, Units.val_pow_eq_pow_val, coe_fourthUnit, ← pow_mul]
  have hu := Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr0 hd')
  have hy : (((fourthUnit r ^ d : _ˣ) : LevelRing r)) ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      fourthUnit_zpow_of_dvd hr0 (dvd_mul_left _ _), Units.val_one]
  beta_reduce
  rw [← bernoulliSum_one hy hu hr0, hY, pow_one, mul_comm b]
  exact coeffNorm_bernoulliSum_le (by omega) hr0 _ _ hb

/-- The cotangent at a fixed integer has order `1`. -/
theorem isOrder_cotTerm (d : ℤ) : IsOrder (fun r => cotTerm r d) 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨0, (eventually_ge_atTop 1).mono fun r hr => ?_⟩
    beta_reduce
    rw [cotTerm_of_dvd (by omega) (dvd_zero _), coeffNorm_zero, zero_mul]
  refine (((isOrder_const (1 / 2)).mono zero_le_one).add (isOrder_inverse hd)).congr ?_
  exact ((eventually_not_dvd hd).and (eventually_ge_atTop 1)).mono fun r ⟨hd', hr⟩ =>
    (cotTerm_eq_half_add (by omega) hd').symm

/-- A product of cotangents at fixed integers has their number as order. -/
theorem isOrder_prod_cotTerm (ds : Multiset ℤ) :
    IsOrder (fun r => (ds.map (cotTerm r)).prod) ds.card := by
  induction ds using Multiset.induction_on with
  | empty => simpa using isOrder_const 1
  | cons d ds ih => simpa [add_comm] using (isOrder_cotTerm d).mul ih

end Order

section ProdSum

open scoped Classical in
/-- The sum over a period, less the `s ≡ -e` for `e ∈ E`, of `Y ^ (n s) ∏_c cot(s + c)`. -/
def prodSum (E : Finset ℤ) (cs : Multiset ℤ) (n : ℤ) (r : ℕ) : LevelRing r :=
  ∑ s ∈ (range r).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
    ((fourthUnit r ^ (n * (s : ℤ)) : _ˣ) : LevelRing r) *
      (cs.map fun c => cotTerm r ((s : ℤ) + c)).prod

variable {E : Finset ℤ}

/-- Without factors the sum has order `1`. -/
theorem isOrder_prodSum_zero (n : ℤ) : IsOrder (prodSum E 0 n) 1 := by
  refine ⟨1, (eventually_ge_atTop 1).mono fun r hr => ?_⟩
  classical
  rw [prodSum, one_mul, pow_one]
  refine (le_sum_of_subadditive (coeffNorm (2 * r)) (coeffNorm_zero _).le
    (coeffNorm_add_le _ (by omega)) _ _).trans ((sum_le_card_nsmul _ _ 1 fun s _ => ?_).trans ?_)
  · rw [Multiset.map_zero, Multiset.prod_zero, mul_one, fourthUnit, ← zpow_natCast, ← zpow_mul]
    exact (coeffNorm_zpow _ (by omega) _).le
  · rw [nsmul_eq_mul, mul_one]
    exact_mod_cast (card_filter_le _ _).trans (card_range r).le

/-- A step in the exponent, from `(Y ^ x - 1) cot x = (Y ^ x + 1)/2`. -/
theorem prodSum_cons_step {a : ℤ} (ha : a ∈ E) (cs : Multiset ℤ) (n : ℤ) :
    ∀ᶠ r in atTop, prodSum E (a ::ₘ cs) n r =
      ((fourthUnit r ^ (-a) : _ˣ) : LevelRing r) * prodSum E (a ::ₘ cs) (n - 1) r +
        algebraMap ℝ (LevelRing r) (1 / 2) * (prodSum E cs n r +
          ((fourthUnit r ^ (-a) : _ˣ) : LevelRing r) * prodSum E cs (n - 1) r) := by
  refine (eventually_ge_atTop 1).mono fun r hr => ?_
  classical
  simp only [prodSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hx := two_mul_sub_one_mul_cotTerm (by omega : r ≠ 0) ((mem_filter.1 hs).2 a ha)
  have h2 : (2 : LevelRing r) * algebraMap ℝ (LevelRing r) (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℝ (LevelRing r)) 2, ← map_mul]
    norm_num
  have hY : ((fourthUnit r ^ (n * (s : ℤ)) : _ˣ) : LevelRing r) =
      ((fourthUnit r ^ (-a) : _ˣ) : LevelRing r) * ((fourthUnit r ^ ((n - 1) *
        (s : ℤ)) : _ˣ) : LevelRing r) *
        ((fourthUnit r ^ ((s : ℤ) + a) : _ˣ) : LevelRing r) := by
    simp only [← Units.val_mul, ← zpow_add]
    congr 2
    ring
  simp only [Multiset.map_cons, Multiset.prod_cons]
  rw [hY]
  linear_combination
    (algebraMap ℝ (LevelRing r) (1 / 2) * ((fourthUnit r ^ (-a) : _ˣ) : LevelRing r) *
      ((fourthUnit r ^ ((n - 1) * (s : ℤ)) : _ˣ) : LevelRing r) *
        (cs.map fun c => cotTerm r ((s : ℤ) + c)).prod) * hx -
    (((fourthUnit r ^ (-a) : _ˣ) : LevelRing r) *
      ((fourthUnit r ^ ((n - 1) * (s : ℤ)) : _ˣ) : LevelRing r) *
        (cs.map fun c => cotTerm r ((s : ℤ) + c)).prod *
      (((fourthUnit r ^ ((s : ℤ) + a) : _ˣ) : LevelRing r) - 1) * cotTerm r ((s : ℤ) + a)) * h2

/-- Two different shifts reduce by the addition law. -/
theorem prodSum_cons_cons {a b : ℤ} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) (cs : Multiset ℤ) :
    ∀ᶠ r in atTop, prodSum E (a ::ₘ b ::ₘ cs) 0 r =
      cotTerm r (b - a) * (prodSum E (a ::ₘ cs) 0 r - prodSum E (b ::ₘ cs) 0 r) +
        algebraMap ℝ (LevelRing r) (1 / 4) * prodSum E cs 0 r := by
  refine ((eventually_not_dvd (sub_ne_zero.2 hab.symm)).and (eventually_ge_atTop 1)).mono
    fun r ⟨hd, hr⟩ => ?_
  classical
  simp only [prodSum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have h := cotTerm_mul_cotTerm (by omega : r ≠ 0) ((mem_filter.1 hs).2 a ha)
    ((mem_filter.1 hs).2 b hb) (by rwa [add_sub_add_left_eq_sub])
  rw [add_sub_add_left_eq_sub] at h
  simp only [Multiset.map_cons, Multiset.prod_cons]
  linear_combination (((fourthUnit r ^ (0 * (s : ℤ)) : _ˣ) : LevelRing r) *
    (cs.map fun c => cotTerm r ((s : ℤ) + c)).prod) * h

/-- With one shift only the sum is a power sum less finitely many cotangents. -/
theorem prodSum_replicate (a : ℤ) (k : ℕ) :
    ∀ᶠ r in atTop, prodSum E (Multiset.replicate k a) 0 r =
      ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k - ∑ e ∈ E, cotTerm r (a - e) ^ k := by
  have hsep : ∀ᶠ r : ℕ in atTop, ∀ e ∈ E, ∀ e' ∈ E, (r : ℤ) ∣ e - e' → e = e' := by
    simp only [eventually_all_finset]
    intro e _ e' _
    rcases eq_or_ne e e' with rfl | hne
    · exact Eventually.of_forall fun r _ => rfl
    · exact (eventually_not_dvd (sub_ne_zero.2 hne)).mono fun r h h' => absurd h' h
  refine (hsep.and (eventually_ge_atTop 1)).mono fun r ⟨hsep, hr⟩ => ?_
  classical
  have hr0 : r ≠ 0 := by omega
  have hr' : (r : ℤ) ≠ 0 := by omega
  simp only [prodSum, zero_mul, zpow_zero, Units.val_one, one_mul, Multiset.map_replicate,
    Multiset.prod_replicate]
  rw [eq_sub_iff_add_eq, ← sum_range_periodic_shift hr0 (fun x => cotTerm r x ^ k)
    (fun x x' h => by rw [cotTerm_congr hr0 h]) a,
    ← sum_filter_add_sum_filter_not (range r) (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e)]
  congr 1
  refine sum_nbij (fun e => ((-e) % (r : ℤ)).toNat) (fun e he => ?_) (fun e he e' he' h => ?_)
    (fun s hs => ?_) (fun e he => ?_)
  · simp only [mem_filter, mem_range]
    refine ⟨?_, fun h => h e he ?_⟩
    · have := Int.emod_lt_of_pos (-e) (by omega : (0 : ℤ) < r)
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hr')]
      simpa [sub_eq_add_neg, add_comm] using (Int.dvd_self_sub_emod (x := -e) (m := r)).neg_right
  · have h1 := congrArg (Nat.cast : ℕ → ℤ) h
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hr'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr')] at h1
    exact (hsep e' (by simpa using he') e (by simpa using he)
      ⟨(-e) / r - (-e') / r, by
        have := Int.mul_ediv_add_emod (-e) r
        have := Int.mul_ediv_add_emod (-e') r
        linarith⟩).symm
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_range, not_forall, not_not] at hs
    obtain ⟨hs, e, he, hd⟩ := hs
    refine ⟨e, by simpa using he, ?_⟩
    have : (-e) % (r : ℤ) = (s : ℤ) := by
      rw [← Int.emod_eq_of_lt (b := (r : ℤ)) (Int.natCast_nonneg s) (by exact_mod_cast hs)]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hd.neg_right))
    simp [this]
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hr'),
      cotTerm_congr hr0 (x := a - e) (x' := (-e) % (r : ℤ) + a)
        ⟨-((-e) / r), by linarith [Int.mul_ediv_add_emod (-e) r]⟩]

/-- A multiset of at least one shift has one value only or two different ones. -/
theorem exists_replicate_or_cons_cons {cs : Multiset ℤ} (h : 1 ≤ cs.card) :
    (∃ a, cs = Multiset.replicate cs.card a) ∨
      ∃ a b m, a ≠ b ∧ cs = a ::ₘ b ::ₘ m := by
  classical
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 h
  by_cases hall : ∀ b ∈ cs, b = a
  · exact Or.inl ⟨a, Multiset.eq_replicate.2 ⟨rfl, hall⟩⟩
  · simp only [not_forall] at hall
    obtain ⟨b, hb, hne⟩ := hall
    exact Or.inr ⟨a, b, (cs.erase a).erase b, Ne.symm hne,
      by rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne).2 hb), Multiset.cons_erase ha]⟩

/-- A sum of `k` cotangents has order `k`. -/
theorem isOrder_prodSum (cs : Multiset ℤ) (hcs : ∀ c ∈ cs, c ∈ E) (n : ℤ) :
    IsOrder (prodSum E cs n) (max cs.card 1) := by
  induction hcard : cs.card using Nat.strong_induction_on generalizing cs n with
  | _ k ih =>
    subst hcard
    rcases Nat.eq_zero_or_pos cs.card with h0 | h0
    · rw [Multiset.card_eq_zero.1 h0]
      exact (isOrder_prodSum_zero n).mono (le_max_right _ _)
    rw [max_eq_left h0]
    have hsmall : ∀ ds : Multiset ℤ, (∀ c ∈ ds, c ∈ E) → ds.card < cs.card → ∀ n,
        IsOrder (prodSum E ds n) cs.card := fun ds hds hlt n =>
      (ih _ hlt ds hds n rfl).mono (by omega)
    have base : IsOrder (prodSum E cs 0) cs.card := by
      rcases exists_replicate_or_cons_cons h0 with ⟨a, ha⟩ | ⟨a, b, m, hab, hm⟩
      · obtain ⟨κ, C, -, -, hq⟩ := exists_sum_cotTerm_pow (k := cs.card) h0
        have hσ : IsOrder (fun r => ∑ s ∈ range r, cotTerm r (s : ℤ) ^ cs.card) cs.card := by
          refine ⟨|C| + |κ|, (eventually_ge_atTop 1).mono fun r hr => ?_⟩
          obtain ⟨q, hqb, hqe⟩ := hq r (by omega)
          beta_reduce
          rw [hqe, add_mul]
          refine (coeffNorm_algebraMap_le (by omega) q).trans ?_
          have h1 : |q| ≤ |q - κ * (r : ℝ) ^ cs.card| + |κ * (r : ℝ) ^ cs.card| := by
            simpa using abs_add_le (q - κ * (r : ℝ) ^ cs.card) (κ * (r : ℝ) ^ cs.card)
          refine h1.trans (add_le_add (hqb.trans ?_) (le_of_eq ?_))
          · exact mul_le_mul (le_abs_self C)
              (pow_le_pow_right₀ (by exact_mod_cast hr) (by omega)) (by positivity) (abs_nonneg C)
          · rw [abs_mul, abs_pow, Nat.abs_cast]
        refine (hσ.sub (IsOrder.sum E (W := fun e r => cotTerm r (a - e) ^ cs.card)
          fun e _ => ?_)).congr ?_
        · simpa using isOrder_prod_cotTerm (Multiset.replicate cs.card (a - e))
        · conv in prodSum E cs => rw [ha]
          exact (prodSum_replicate a cs.card).mono fun r h => h.symm
      · have hc : cs.card = m.card + 1 + 1 := by simp [hm]
        have hm' : ∀ c ∈ a ::ₘ b ::ₘ m, c ∈ E := hm ▸ hcs
        simp only [Multiset.mem_cons, forall_eq_or_imp] at hm'
        have hA := ih (m.card + 1) (by omega) (a ::ₘ m)
          (by simpa using ⟨hm'.1, hm'.2.2⟩) 0 (by simp)
        have hB := ih (m.card + 1) (by omega) (b ::ₘ m) (by simpa using hm'.2) 0 (by simp)
        refine ((((isOrder_cotTerm (b - a)).mul (hA.sub hB)).mono (by omega)).add
          ((hsmall m hm'.2.2 (by omega) 0).const_mul (1 / 4))).congr ?_
        conv in prodSum E cs => rw [hm]
        exact (prodSum_cons_cons hm'.1 hm'.2.1 hab m).mono fun r h => h.symm
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 h0
    obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hlow : ∀ n, IsOrder (prodSum E m n) (a ::ₘ m).card :=
      hsmall m (fun c hc => hcs c (Multiset.mem_cons_of_mem hc)) (by simp)
    induction n using Int.induction_on with
    | zero => exact base
    | succ i hi =>
      refine ((hi.zpow_mul (-a)).add (((hlow (i + 1)).add ((hlow i).zpow_mul (-a))).const_mul
        (1 / 2))).congr ?_
      filter_upwards [prodSum_cons_step (hcs a ha) m ((i : ℤ) + 1)] with r h
      rw [h, add_sub_cancel_right]
    | pred i hi =>
      refine ((hi.sub (((hlow (-i)).add ((hlow (-i - 1)).zpow_mul (-a))).const_mul
        (1 / 2))).zpow_mul a).congr ?_
      filter_upwards [prodSum_cons_step (hcs a ha) m (-(i : ℤ))] with r h
      have h1 := congrArg Units.val
        (show fourthUnit r ^ a * fourthUnit r ^ (-a) = 1 by rw [zpow_neg, mul_inv_cancel])
      simp only [Units.val_mul, Units.val_one] at h1
      linear_combination ((fourthUnit r ^ a : _ˣ) : LevelRing r) * h +
        prodSum E (a ::ₘ m) (-(i : ℤ) - 1) r * h1

/-- The exponent only turns the sum by a power of `Y`, up to lower order. -/
theorem isOrder_prodSum_sub {a : ℤ} (ha : a ∈ E) (cs : Multiset ℤ) (hcs : ∀ c ∈ cs, c ∈ E)
    (hk : 1 ≤ cs.card) (n : ℤ) :
    IsOrder (fun r => prodSum E (a ::ₘ cs) n r -
      ((fourthUnit r ^ (-(a * n)) : _ˣ) : LevelRing r) * prodSum E (a ::ₘ cs) 0 r) cs.card := by
  have hlow : ∀ n, IsOrder (prodSum E cs n) cs.card := fun n => by
    simpa only [max_eq_left hk] using isOrder_prodSum cs hcs n
  have hstep : ∀ n : ℤ, IsOrder (fun r => prodSum E (a ::ₘ cs) n r -
      ((fourthUnit r ^ (-a) : _ˣ) : LevelRing r) * prodSum E (a ::ₘ cs) (n -
        1) r) cs.card := fun n =>
    (((hlow n).add ((hlow (n - 1)).zpow_mul (-a))).const_mul (1 / 2)).congr
      ((prodSum_cons_step ha cs n).mono fun r h => by rw [h]; ring)
  induction n using Int.induction_on with
  | zero => exact ⟨0, Eventually.of_forall fun r => by simp [coeffNorm_zero]⟩
  | succ i hi =>
    refine ((hstep (i + 1)).add (hi.zpow_mul (-a))).congr (Eventually.of_forall fun r => ?_)
    rw [add_sub_cancel_right, show -(a * ((i : ℤ) + 1)) = -a + -(a * i) by ring,
      zpow_add (fourthUnit r) (-a), Units.val_mul]
    ring
  | pred i hi =>
    refine ((hi.sub (hstep (-i))).zpow_mul a).congr (Eventually.of_forall fun r => ?_)
    rw [show -(a * (-(i : ℤ) - 1)) = a + -(a * -i) by ring, zpow_add (fourthUnit r) a,
      Units.val_mul]
    have h := congrArg Units.val
      (show fourthUnit r ^ a * fourthUnit r ^ (-a) = 1 by rw [zpow_neg, mul_inv_cancel])
    simp only [Units.val_mul, Units.val_one] at h
    linear_combination (prodSum E (a ::ₘ cs) (-(i : ℤ) - 1) r) * h

end ProdSum

section Cyclic

variable {X Z : (r : ℕ) → LevelRing r}

/-- A family of norm `O(1/r)` is cyclic. -/
theorem isCyclic_of_le (h : ∃ C : ℝ, ∀ᶠ r in atTop, coeffNorm (2 * r) (X r) ≤ C / r) :
    IsCyclic X := by
  obtain ⟨C, hC⟩ := h
  exact ⟨0, fun α => α.elim0, C, fun α => α.elim0, hC.mono fun r hr => by
    rwa [cyclicSum_zero, sub_zero]⟩

/-- A family of lower order, divided by the top power, is cyclic. -/
theorem IsOrder.isCyclic {k : ℕ} (h : IsOrder X k) :
    IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ (k + 1))⁻¹ * X r := by
  obtain ⟨C, hC⟩ := h
  refine isCyclic_of_le ⟨C, (hC.and (eventually_ge_atTop 1)).mono fun r ⟨hC, hr⟩ => ?_⟩
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Algebra.smul_def, coeffNorm_smul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hC (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- Cyclic families agreeing at the large ranks. -/
theorem IsCyclic.congr (h : IsCyclic X) (he : ∀ᶠ r in atTop, X r = Z r) : IsCyclic Z := by
  obtain ⟨β, f, C, hf, hC⟩ := h
  exact ⟨β, f, C, hf, (hC.and he).mono fun r hr => hr.2 ▸ hr.1⟩

/-- Cyclic families are stable under sums. -/
theorem IsCyclic.add (h : IsCyclic X) (h' : IsCyclic Z) : IsCyclic fun r => X r + Z r := by
  obtain ⟨β₁, f₁, C₁, hf₁, hC₁⟩ := h
  obtain ⟨β₂, f₂, C₂, hf₂, hC₂⟩ := h'
  have hmul : ∀ b, b = 0 ∨ b ∣ max β₁ 1 * max β₂ 1 ∨ b ≠ β₁ ∧ b ≠ β₂ := fun b => by
    rcases eq_or_ne b 0 with hb | hb
    · exact Or.inl hb
    rcases eq_or_ne b β₁ with rfl | h1
    · exact Or.inr (Or.inl (by rw [max_eq_left (by omega)]; exact dvd_mul_right _ _))
    rcases eq_or_ne b β₂ with rfl | h2
    · exact Or.inr (Or.inl (by rw [max_eq_left (a := b) (by omega)]; exact dvd_mul_left _ _))
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hne : max β₁ 1 * max β₂ 1 ≠ 0 := by positivity
  obtain ⟨g₁, D₁, hg₁, hd₁⟩ := exists_coeffNorm_cyclicSum_sub_cyclicSum_le β₁
    (max β₁ 1 * max β₂ 1) ((hmul β₁).imp_right fun h => h.elim (⟨·, hne⟩) (absurd rfl ·.1)) f₁ hf₁
  obtain ⟨g₂, D₂, hg₂, hd₂⟩ := exists_coeffNorm_cyclicSum_sub_cyclicSum_le β₂
    (max β₁ 1 * max β₂ 1) ((hmul β₂).imp_right fun h => h.elim (⟨·, hne⟩) (absurd rfl ·.2)) f₂ hf₂
  refine ⟨_, fun α t => g₁ α t + g₂ α t, C₁ + C₂ + (|D₁| + |D₂|),
    fun α => add_mem_classC (hg₁ α) (hg₂ α),
    ((hC₁.and hC₂).and (eventually_ge_atTop 1)).mono fun r ⟨⟨h1, h2⟩, hr⟩ => ?_⟩
  have hp : 2 * r ≠ 0 := by omega
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hD : ∀ D : ℝ, D / ((2 * r : ℕ) : ℝ) ≤ |D| / r := fun D => by
    refine (div_le_div_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg D) (by linarith) (by push_cast; linarith)
  beta_reduce
  rw [cyclicSum_add _ _ g₁ g₂ hg₁ hg₂, add_div, add_div, add_div,
    show X r + Z r - (cyclicSum (2 * r) _ g₁ + cyclicSum (2 * r) _ g₂) =
      ((X r - cyclicSum (2 * r) β₁ f₁) + (Z r - cyclicSum (2 * r) β₂ f₂)) +
      ((cyclicSum (2 * r) β₁ f₁ - cyclicSum (2 * r) _ g₁) +
        (cyclicSum (2 * r) β₂ f₂ - cyclicSum (2 * r) _ g₂)) by ring]
  exact (coeffNorm_add_le _ hp _ _).trans (add_le_add
    ((coeffNorm_add_le _ hp _ _).trans (add_le_add h1 h2))
    ((coeffNorm_add_le _ hp _ _).trans
      (add_le_add ((hd₁ _ hp).trans (hD D₁)) ((hd₂ _ hp).trans (hD D₂)))))

/-- Cyclic families are stable under scaling. -/
theorem IsCyclic.const_mul (h : IsCyclic X) (t : ℝ) :
    IsCyclic fun r => algebraMap ℝ (LevelRing r) t * X r := by
  obtain ⟨β, f, C, hf, hC⟩ := h
  refine ⟨β, fun α => t • f α, |t| * C, fun α => smul_mem_classC t (hf α),
    hC.mono fun r hr => ?_⟩
  have hc : cyclicSum (2 * r) β (fun α => t • f α) = t • cyclicSum (2 * r) β f := by
    simp only [cyclicSum, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [← smul_finsum, smul_comm]
  beta_reduce
  rw [hc, ← Algebra.smul_def, ← smul_sub, coeffNorm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hr (abs_nonneg t)

/-- Cyclic families are stable under negation. -/
theorem IsCyclic.neg (h : IsCyclic X) : IsCyclic fun r => -X r :=
  (h.const_mul (-1)).congr (Eventually.of_forall fun r => by rw [map_neg, map_one, neg_one_mul])

/-- Cyclic families are stable under multiplication by a power of `A`. -/
theorem IsCyclic.zpow_mul (h : IsCyclic X) (a : ℤ) :
    IsCyclic fun r => ((rootUnit (2 * r) ^ a : _ˣ) : LevelRing r) * X r := by
  obtain ⟨β, f, C, hf, hC⟩ := h
  obtain ⟨g, D, hg, hd⟩ := exists_coeffNorm_zpow_mul_cyclicSum_sub_le β f hf a
  refine ⟨β, g, C + |D|, hg, (hC.and (eventually_ge_atTop 1)).mono fun r ⟨hr, h1⟩ => ?_⟩
  have hp : 2 * r ≠ 0 := by omega
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast h1
  beta_reduce
  rw [add_div, show ((rootUnit (2 * r) ^ a : _ˣ) : LevelRing r) * X r - cyclicSum (2 * r) β g =
    ((rootUnit (2 * r) ^ a : _ˣ) : LevelRing r) * (X r - cyclicSum (2 * r) β f) +
      (((rootUnit (2 * r) ^ a : _ˣ) : LevelRing r) * cyclicSum (2 * r) β f - cyclicSum (2 *
        r) β g) by
    ring]
  refine (coeffNorm_add_le _ hp _ _).trans (add_le_add (by rwa [coeffNorm_zpow_mul _ hp]) ?_)
  refine (hd _ hp).trans ((div_le_div_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg _)).trans ?_)
  exact div_le_div_of_nonneg_left (abs_nonneg D) (by linarith) (by push_cast; linarith)

/-- Cyclic families are stable under multiplication by a power of `Y`. -/
theorem IsCyclic.fourthUnit_zpow_mul (h : IsCyclic X) (a : ℤ) :
    IsCyclic fun r => ((fourthUnit r ^ a : _ˣ) : LevelRing r) * X r :=
  (h.zpow_mul (4 * a)).congr (Eventually.of_forall fun r => by
    rw [fourthUnit, ← zpow_natCast, ← _root_.zpow_mul, Nat.cast_ofNat])

/-- A finite sum of cyclic families is cyclic. -/
theorem IsCyclic.sum {ι : Type*} (s : Finset ι) {W : ι → (r : ℕ) → LevelRing r}
    (h : ∀ i ∈ s, IsCyclic (W i)) : IsCyclic fun r => ∑ i ∈ s, W i r := by
  induction s using Finset.cons_induction with
  | empty => exact isCyclic_of_le ⟨0, Eventually.of_forall fun r => by simp [coeffNorm_zero]⟩
  | cons a s ha ih =>
    simp only [sum_cons]
    exact (h a (mem_cons_self a s)).add (ih fun i hi => h i (mem_cons_of_mem hi))

/-- A power of one inverse: the expansion of `InversePow`. -/
theorem isCyclic_inverse_pow {L : ℕ} (hL : 0 < L) {j : ℕ} (hj : 2 ≤ j) :
    IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ j)⁻¹ *
      Ring.inverse (((fourthUnit r ^ (L : ℤ) : _ˣ) : LevelRing r) - 1) ^ j := by
  obtain ⟨f, hf, C, hC⟩ := exists_inv_pow_sub_cyclicSum_le hL hj
  have hraw : IsCyclic fun r => algebraMap ℝ (LevelRing r) (((2 * r : ℕ) : ℝ) ^ j)⁻¹ *
      Ring.inverse (((fourthUnit r ^ (L : ℤ) : _ˣ) : LevelRing r) - 1) ^ j := by
    refine ⟨2 * L, fun α => if (α : ℕ) = 0 then f else 0, |C|, fun α => ?_,
      ((eventually_not_dvd (show (L : ℤ) ≠ 0 by omega)).and (eventually_ge_atTop 1)).mono
        fun r ⟨hd, hr⟩ => ?_⟩
    · show (if (α : ℕ) = 0 then f else 0) ∈ classC
      split
      exacts [hf, zero_mem_classC]
    have hu : (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℝ) ^ (4 * L) - 1) *
        Ring.inverse (((fourthUnit r ^ (L : ℤ) : _ˣ) : LevelRing r) - 1) = 1 := by
      have := Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one (by omega) hd)
      rwa [zpow_natCast, Units.val_pow_eq_pow_val, coe_fourthUnit, ← pow_mul] at this ⊢
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    beta_reduce
    rw [← Algebra.smul_def]
    refine (hC (2 * r) (by omega) (even_two_mul r) _ hu).trans ?_
    refine (div_le_div_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg C) (by linarith) (by push_cast; linarith)
  refine (hraw.const_mul (2 ^ j)).congr ((eventually_ge_atTop 1).mono fun r hr => ?_)
  rw [← mul_assoc (algebraMap ℝ (LevelRing r) _), ← map_mul]
  congr 2
  push_cast
  rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The inverse at a divisor of `L` is a finite sum of powers of `Y` times that at `L`. -/
theorem inverse_eq_sum_mul_inverse {r d q : ℕ} (hr : r ≠ 0) (hd : ¬(r : ℤ) ∣ (d : ℤ))
    (hL : ¬(r : ℤ) ∣ ((d * q : ℕ) : ℤ)) :
    Ring.inverse (((fourthUnit r ^ (d : ℤ) : _ˣ) : LevelRing r) - 1) =
      (∑ i ∈ range q, ((fourthUnit r ^ ((d * i : ℕ) : ℤ) : _ˣ) : LevelRing r)) *
        Ring.inverse (((fourthUnit r ^ ((d * q : ℕ) : ℤ) : _ˣ) : LevelRing r) - 1) := by
  refine (isUnit_fourthUnit_zpow_sub_one hr hd).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr hd),
    ← mul_assoc (((fourthUnit r ^ (d : ℤ) : _ˣ) : LevelRing r) - 1)]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
  rw [mul_geom_sum, ← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  exact (Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr hL)).symm

/-- The inverse at `-d` in terms of that at `d`. -/
theorem inverse_neg {r : ℕ} (hr : r ≠ 0) {d : ℤ} (hd : ¬(r : ℤ) ∣ d) :
    Ring.inverse (((fourthUnit r ^ (-d) : _ˣ) : LevelRing r) - 1) =
      -(((fourthUnit r ^ d : _ˣ) : LevelRing r) *
        Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1)) := by
  have hd' : ¬(r : ℤ) ∣ -d := fun h => hd (dvd_neg.1 h)
  refine (isUnit_fourthUnit_zpow_sub_one hr hd').mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr hd')]
  have h1 := congrArg Units.val (inv_mul_cancel (fourthUnit r ^ d))
  rw [Units.val_mul, Units.val_one] at h1
  have h2 := Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr hd)
  rw [zpow_neg]
  linear_combination Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1) * h1 - h2

/-- A product of at least two inverses, divided by the top power, is cyclic. -/
theorem isCyclic_prod_inverse (ds : Multiset ℤ) (hds : (0 : ℤ) ∉ ds) (hj : 2 ≤ ds.card) :
    IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ ds.card)⁻¹ *
      (ds.map fun d => Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1)).prod := by
  set L := (ds.map Int.natAbs).prod with hLdef
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by
    rw [hLdef, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨d, hd, hd0⟩ := h
    exact hds (Int.natAbs_eq_zero.1 hd0 ▸ hd)
  suffices key : ∀ es : Multiset ℤ, (∀ d ∈ es, d ∈ ds) → es.card ≤ ds.card → ∀ m : ℤ,
      IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ ds.card)⁻¹ *
        (((fourthUnit r ^ m : _ˣ) : LevelRing r) *
          (Ring.inverse (((fourthUnit r ^ (L : ℤ) : _ˣ) : LevelRing r) - 1) ^ (ds.card - es.card) *
            (es.map fun d => Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1)).prod)) by
    refine (key ds (fun _ h => h) le_rfl 0).congr (Eventually.of_forall fun r => ?_)
    rw [zpow_zero, Units.val_one, one_mul, Nat.sub_self, pow_zero, one_mul]
  intro es
  induction es using Multiset.induction_on with
  | empty =>
    intro _ _ m
    refine ((isCyclic_inverse_pow hL hj).fourthUnit_zpow_mul m).congr
      (Eventually.of_forall fun r => ?_)
    simp only [Multiset.card_zero, Nat.sub_zero, Multiset.map_zero, Multiset.prod_zero, mul_one]
    ring
  | cons d es ih =>
    intro hsub hcard m
    rw [Multiset.card_cons] at hcard
    have hd : d ∈ ds := hsub d (Multiset.mem_cons_self d es)
    have hd0 : d ≠ 0 := fun h => hds (h ▸ hd)
    obtain ⟨q, hq⟩ : d.natAbs ∣ L := Multiset.dvd_prod (Multiset.mem_map_of_mem _ hd)
    have key := ih (fun x hx => hsub x (Multiset.mem_cons_of_mem hx)) (by omega)
    -- `1/(Y^d - 1)` is `ε Y^e` times the sum times the inverse at `L`
    obtain ⟨ε, e, hε⟩ : ∃ (ε : ℝ) (e : ℤ), ∀ r : ℕ, r ≠ 0 → ¬(r : ℤ) ∣ d →
        Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1) =
          algebraMap ℝ (LevelRing r) ε * (((fourthUnit r ^ e : _ˣ) : LevelRing r) *
            Ring.inverse (((fourthUnit r ^ (d.natAbs : ℤ) : _ˣ) : LevelRing r) - 1)) := by
      rcases Int.natAbs_eq d with h | h
      · exact ⟨1, 0, fun r _ _ => by rw [← h, map_one, zpow_zero, Units.val_one, one_mul, one_mul]⟩
      · refine ⟨-1, (d.natAbs : ℤ), fun r hr hrd => ?_⟩
        rw [map_neg, map_one, neg_one_mul]
        conv_lhs => rw [h]
        exact inverse_neg hr fun h' => hrd (by rw [h]; exact dvd_neg.2 h')
    refine ((IsCyclic.sum (range q) fun i _ => key (m + e + ((d.natAbs * i : ℕ) : ℤ))).const_mul
      ε).congr (((eventually_not_dvd (show (L : ℤ) ≠ 0 by omega)).and
        ((eventually_not_dvd hd0).and (eventually_ge_atTop 1))).mono fun r ⟨hrL, hrd, hr⟩ => ?_)
    have hr0 : r ≠ 0 := by omega
    rw [Multiset.map_cons, Multiset.prod_cons, hε r hr0 hrd,
      inverse_eq_sum_mul_inverse hr0 (d := d.natAbs)
        (fun h => hrd (Int.natCast_dvd.2 (Int.natCast_dvd_natCast.1 h)))
        (q := q) (by rwa [← hq]), ← hq, Multiset.card_cons,
      show ds.card - es.card = ds.card - (es.card + 1) + 1 by omega, pow_succ]
    simp only [zpow_add (fourthUnit r), Units.val_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring

/-- A product of at least two cotangents at fixed integers, divided by the top power, is cyclic. -/
theorem isCyclic_prod_cotTerm (ds : Multiset ℤ) (hj : 2 ≤ ds.card) :
    IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ ds.card)⁻¹ *
      (ds.map (cotTerm r)).prod := by
  by_cases h0 : (0 : ℤ) ∈ ds
  · refine (isCyclic_of_le ⟨0, Eventually.of_forall fun r => ?_⟩ :
      IsCyclic fun r => (0 : LevelRing r)).congr ((eventually_ge_atTop 1).mono fun r hr => ?_)
    · rw [coeffNorm_zero, zero_div]
    · rw [Multiset.prod_eq_zero
        (Multiset.mem_map.2 ⟨0, h0, cotTerm_of_dvd (by omega) (dvd_zero _)⟩),
        mul_zero]
  suffices hlow : ∀ es : Multiset ℤ, (0 : ℤ) ∉ es → IsOrder (fun r => (es.map (cotTerm r)).prod -
      (es.map fun d => Ring.inverse (((fourthUnit r ^ d : _ˣ) : LevelRing r) - 1)).prod)
      (es.card - 1) by
    have h := (isCyclic_prod_inverse ds h0 hj).add (hlow ds h0).isCyclic
    rw [show ds.card - 1 + 1 = ds.card by omega] at h
    exact h.congr (Eventually.of_forall fun r => by ring)
  intro es
  induction es using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, Eventually.of_forall fun r => by simp [coeffNorm_zero]⟩
  | cons d es ih =>
    intro hd
    simp only [Multiset.mem_cons, not_or] at hd
    rw [Multiset.card_cons, Nat.add_sub_cancel]
    rcases Multiset.empty_or_exists_mem es with rfl | ⟨x, hx⟩
    · refine ((isOrder_const (1 / 2)).congr ((((eventually_not_dvd (Ne.symm hd.1))).and
        (eventually_ge_atTop 1)).mono fun r ⟨hrd, hr⟩ => ?_))
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
        mul_one, cotTerm_eq_half_add (by omega : r ≠ 0) hrd, add_sub_cancel_right]
    have hcard : 0 < es.card := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
    refine ((((isOrder_inverse (Ne.symm hd.1)).mul (ih hd.2)).mono (by omega)).add
      ((isOrder_prod_cotTerm es).const_mul (1 / 2))).congr
      (((eventually_not_dvd (Ne.symm hd.1)).and (eventually_ge_atTop 1)).mono
        fun r ⟨hrd, hr⟩ => ?_)
    simp only [Multiset.map_cons, Multiset.prod_cons,
      cotTerm_eq_half_add (by omega : r ≠ 0) hrd]
    ring

/-- The reduction: fixed cotangents times the sum, divided by the top power, are cyclic unless
there are no fixed ones and one shift only. -/
theorem isCyclic_prod_cotTerm_mul_prodSum {E : Finset ℤ} (cs : Multiset ℤ)
    (hcs : ∀ c ∈ cs, c ∈ E) (h1 : 1 ≤ cs.card) (ds : Multiset ℤ) (he : Even (ds.card + cs.card))
    (hne : 1 ≤ ds.card ∨ ∀ a, cs ≠ Multiset.replicate cs.card a) :
    IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ (ds.card + cs.card))⁻¹ *
      ((ds.map (cotTerm r)).prod * prodSum E cs 0 r) := by
  induction hcard : cs.card using Nat.strong_induction_on generalizing cs ds with
  | _ k ih =>
    subst hcard
    rcases exists_replicate_or_cons_cons h1 with ⟨a, ha⟩ | ⟨a, b, m, hab, hm⟩
    · have hd1 : 1 ≤ ds.card := hne.resolve_right fun h => h a ha
      obtain ⟨κ, C, -, hodd, hq⟩ := exists_sum_cotTerm_pow (k := cs.card) h1
      have hlead : IsCyclic fun r => algebraMap ℝ (LevelRing r) κ *
          (algebraMap ℝ (LevelRing r) ((r : ℝ) ^ ds.card)⁻¹ * (ds.map (cotTerm r)).prod) := by
        rcases Nat.even_or_odd cs.card with hev | ho
        · have hde : Even ds.card := (Nat.even_add.1 he).2 hev
          exact (isCyclic_prod_cotTerm ds (by obtain ⟨j, hj⟩ := hde; omega)).const_mul κ
        · exact isCyclic_of_le ⟨0, Eventually.of_forall fun r => by
            rw [hodd ho, map_zero, zero_mul, coeffNorm_zero, zero_div]⟩
      have hfin : ∀ e ∈ E,
        IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ (ds.card + cs.card))⁻¹ *
          ((ds.map (cotTerm r)).prod * cotTerm r (a - e) ^ cs.card) := fun e _ => by
        refine (isCyclic_prod_cotTerm (ds + Multiset.replicate cs.card (a - e))
          (by simp; omega)).congr (Eventually.of_forall fun r => ?_)
        simp
      have herr : IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ (ds.card + cs.card))⁻¹ *
          ((ds.map (cotTerm r)).prod * (∑ s ∈ range r, cotTerm r (s : ℤ) ^ cs.card -
            algebraMap ℝ (LevelRing r) (κ * (r : ℝ) ^ cs.card))) := by
        have h : IsOrder (fun r => (ds.map (cotTerm r)).prod *
            (∑ s ∈ range r, cotTerm r (s : ℤ) ^ cs.card -
              algebraMap ℝ (LevelRing r) (κ * (r : ℝ) ^ cs.card))) (ds.card + (cs.card - 1)) := by
          refine (isOrder_prod_cotTerm ds).mul ⟨C, (eventually_ge_atTop 1).mono fun r hr => ?_⟩
          obtain ⟨q, hqb, hqe⟩ := hq r (by omega)
          beta_reduce
          rw [hqe, ← map_sub]
          exact (coeffNorm_algebraMap_le (by omega) _).trans hqb
        have h' := h.isCyclic
        rwa [show ds.card + (cs.card - 1) + 1 = ds.card + cs.card by omega] at h'
      refine ((hlead.add herr).add (IsCyclic.sum E hfin).neg).congr ?_
      filter_upwards [prodSum_replicate (E := E) a cs.card, eventually_ge_atTop 1] with r hrep hr
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      rw [show prodSum E cs 0 r = prodSum E (Multiset.replicate cs.card a) 0 r from
        congrArg (fun l => prodSum E l 0 r) ha, hrep, ← mul_sum, ← mul_sum, map_mul]
      have : algebraMap ℝ (LevelRing r) ((r : ℝ) ^ (ds.card + cs.card))⁻¹ *
          algebraMap ℝ (LevelRing r) ((r : ℝ) ^ cs.card) =
            algebraMap ℝ (LevelRing r) ((r : ℝ) ^ ds.card)⁻¹ := by
        rw [← map_mul, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hrR), mul_one]
      linear_combination (-(algebraMap ℝ (LevelRing r) κ * (ds.map (cotTerm r)).prod)) * this
    · subst hm
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hcs
      simp only [Multiset.card_cons] at he ih ⊢
      have hA := ih (m.card + 1) (by omega) (a ::ₘ m) (by simpa using ⟨hcs.1, hcs.2.2⟩)
        (by simp) ((b - a) ::ₘ ds) (by simpa [add_assoc, add_comm, add_left_comm] using he)
        (Or.inl (by simp)) (by simp)
      have hB := ih (m.card + 1) (by omega) (b ::ₘ m) (by simpa using hcs.2)
        (by simp) ((b - a) ::ₘ ds) (by simpa [add_assoc, add_comm, add_left_comm] using he)
        (Or.inl (by simp)) (by simp)
      have hlow : IsOrder (fun r => algebraMap ℝ (LevelRing r) (1 / 4) *
          ((ds.map (cotTerm r)).prod * prodSum E m 0 r)) (ds.card + (m.card + 1)) :=
        (((isOrder_prod_cotTerm ds).mul (isOrder_prodSum m hcs.2.2 0)).mono (by omega)).const_mul _
      refine ((hA.add hB.neg).add hlow.isCyclic).congr ?_
      filter_upwards [prodSum_cons_cons hcs.1 hcs.2.1 hab m] with r hr
      rw [hr]
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
        show ds.card + (m.card + 1) + 1 = ds.card + (m.card + 1 + 1) by omega,
        show ds.card + 1 + (m.card + 1) = ds.card + (m.card + 1 + 1) by omega]
      ring

end Cyclic

end CyclicExpansion
