import Canon.CyclicExpansion
import Canon.Lemmas.CyclicExpansion.BernoulliSum
import Canon.Lemmas.CyclicExpansion.SumInf

/-!
# The cyclic expansion of an inverse power

For `j ≥ 2` and `L ≥ 1` the sequence `(p (A ^ (4L) - 1))⁻ʲ` is, up to `O(1/p)`, one sum
`(1/p) ∑_{n ∈ ℤ} f(n/p) A ^ (4Ln)`, where `f` is a multiple of the periodic Bernoulli function cut
off by a tent.  The cut-off makes `f` independent of the order of `A ^ (4L)`, which varies with
the common divisor of `p` and `L`: the folded sums agree by the multiplication theorem.

## Main results

* `CyclicExpansion.tentBernoulli_mem_classC`: the cut-off is continuous, compactly supported and
  piecewise polynomial.
* `CyclicExpansion.exists_inv_pow_sub_cyclicSum_le`: the expansion.
-/

noncomputable section

namespace CyclicExpansion

open Finset Polynomial

/-- The periodic Bernoulli function times the tent on `[-1, 1]`. -/
def tentBernoulli (j : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then max 0 (1 + t) * bernoulliFun j (t + 1) else max 0 (1 - t) * bernoulliFun j t

/-- The cut-off vanishes outside `(-1, 1)`. -/
theorem tentBernoulli_eq_zero (j : ℕ) {t : ℝ} (h : 1 ≤ |t|) : tentBernoulli j t = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [tentBernoulli, if_pos (by linarith), max_eq_left (by linarith), zero_mul]
  · rw [tentBernoulli, if_neg (by linarith), max_eq_left (by linarith), zero_mul]

/-- The translates of the cut-off add up to the periodic Bernoulli function. -/
theorem tentBernoulli_add_sub_one {j : ℕ} (hj : j ≠ 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    tentBernoulli j t + tentBernoulli j (t - 1) = bernoulliFun j t := by
  rw [tentBernoulli, tentBernoulli, if_pos (by linarith : t - 1 ≤ 0), sub_add_cancel,
    add_sub_cancel, max_eq_right h0]
  rcases h0.eq_or_lt with rfl | h
  · simp [bernoulliFun_endpoints_eq_of_ne_one hj]
  · rw [if_neg (by linarith), max_eq_right (by linarith)]
    ring

/-- A multiple of the cut-off is of the class of cyclic expansions. -/
theorem tentBernoulli_mem_classC {j : ℕ} (hj : j ≠ 1) (c : ℝ) :
    (fun t => c * tentBernoulli j t) ∈ classC := by
  classical
  refine ⟨continuous_const.mul ?_, ?_, {-1, 0, 1}, fun a b hab => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun t ht => ?_
    rw [ht]
    simp [bernoulliFun_endpoints_eq_of_ne_one hj]
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => ?_
    rw [tentBernoulli_eq_zero j, mul_zero]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · exact le_trans (by linarith) (neg_le_abs t)
    · exact le_trans h.le (le_abs_self t)
  · have h1 : a < 1 → b ≤ 1 := fun h => not_lt.1 fun hb => hab 1 (by simp) ⟨h, hb⟩
    have h0 : a < 0 → b ≤ 0 := fun h => not_lt.1 fun hb => hab 0 (by simp) ⟨h, hb⟩
    have hm : a < -1 → b ≤ -1 := fun h => not_lt.1 fun hb => hab (-1) (by simp) ⟨h, hb⟩
    set B : ℝ[X] := (Polynomial.bernoulli j).map (algebraMap ℚ ℝ)
    have hB : ∀ x, B.eval x = bernoulliFun j x := fun x => rfl
    rcases lt_or_ge a (-1) with ha | ha
    · refine ⟨0, fun t ht => ?_⟩
      show c * tentBernoulli j t = _
      rw [tentBernoulli_eq_zero j (le_trans (by linarith [hm ha, ht.2]) (neg_le_abs t)), mul_zero,
        eval_zero]
    rcases lt_or_ge a 0 with ha0 | ha0
    · refine ⟨C c * ((1 + X) * B.comp (X + 1)), fun t ht => ?_⟩
      show c * tentBernoulli j t = _
      rw [tentBernoulli, if_pos (by linarith [h0 ha0, ht.2]), max_eq_right (by linarith [ht.1])]
      simp [hB]
    rcases lt_or_ge a 1 with ha1 | ha1
    · refine ⟨C c * ((1 - X) * B), fun t ht => ?_⟩
      show c * tentBernoulli j t = _
      rw [tentBernoulli, if_neg (by linarith [ht.1]), max_eq_right (by linarith [h1 ha1, ht.2])]
      simp [hB]
    · refine ⟨0, fun t ht => ?_⟩
      show c * tentBernoulli j t = _
      rw [tentBernoulli_eq_zero j (le_trans (by linarith [ht.1]) (le_abs_self t)), mul_zero,
        eval_zero]

section Fold

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The sum of the cut-off over the integers, against a unit of order dividing `p`, is the sum of
the Bernoulli values over one period. -/
theorem finsum_tentBernoulli {j : ℕ} (hj : j ≠ 1) (Y : Rˣ) {p : ℕ} (hp : p ≠ 0)
    (hY : Y ^ (p : ℤ) = 1) :
    ∑ᶠ n : ℤ, tentBernoulli j ((n : ℝ) / p) • ((Y ^ n : Rˣ) : R) = bernoulliSum p (Y : R) j := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [finsum_eq_sum_of_support_subset (s := Finset.Ico (-(p : ℤ)) p)]
  · rw [← Finset.Ico_union_Ico_eq_Ico (by omega : -(p : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ p),
      sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have e : ∀ a : ℤ, Finset.Ico a (a + p) =
        (Finset.range p).map (Nat.castEmbedding.trans (addLeftEmbedding a)) := fun a => by
      ext n
      simp only [mem_Ico, mem_map, mem_range, Function.Embedding.trans_apply,
        Nat.castEmbedding_apply, addLeftEmbedding_apply]
      exact ⟨fun h => ⟨(n - a).toNat, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
    have e1 := e (-(p : ℤ))
    have e2 := e 0
    rw [neg_add_cancel] at e1
    rw [zero_add] at e2
    rw [e1, e2, sum_map, sum_map, ← sum_add_distrib, bernoulliSum]
    refine sum_congr rfl fun k hk => ?_
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      zero_add, zpow_natCast, zpow_add, zpow_neg, hY, inv_one, one_mul, Units.val_pow_eq_pow_val,
      ← add_smul]
    congr 1
    rw [← tentBernoulli_add_sub_one hj (t := (k : ℝ) / p) (by positivity)
      ((div_lt_one hpR).2 (by exact_mod_cast mem_range.1 hk)), add_comm]
    push_cast
    rw [add_div, neg_div, div_self hpR.ne', neg_add_eq_sub]
  · intro n hn
    rw [Function.mem_support] at hn
    by_contra h
    refine hn ?_
    rw [tentBernoulli_eq_zero j, zero_smul]
    rw [coe_Ico, Set.mem_Ico] at h
    rw [abs_div, abs_of_pos hpR, one_le_div hpR]
    exact_mod_cast (show (p : ℤ) ≤ |n| by
      have := le_abs_self n
      have := neg_le_abs n
      omega)

/-- The sum over a multiple of the order, by the multiplication theorem. -/
theorem bernoulliSum_mul {N m : ℕ} (hN : N ≠ 0) (hm : m ≠ 0) {y : R} (hy : y ^ N = 1) (j : ℕ) :
    bernoulliSum (m * N) y j = ((m : ℝ) / (m : ℝ) ^ j) • bernoulliSum N y j := by
  have hsplit : ∀ (F : ℕ → R) (i : ℕ),
      ∑ n ∈ range (i * N), F n = ∑ a ∈ range i, ∑ k ∈ range N, F (a * N + k) := fun F i => by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ, ← ih, Nat.succ_mul, sum_range_add]
  rw [bernoulliSum, hsplit, sum_comm, bernoulliSum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hpow : ∀ i : ℕ, y ^ (i * N + k) = y ^ k := fun i => by
    rw [pow_add, mul_comm i, pow_mul, hy, one_pow, one_mul]
  simp only [hpow, ← sum_smul, smul_smul]
  congr 1
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [show ((k : ℝ) / N) = m * (k / (m * N)) by field_simp, bernoulliFun_mul j hm, ← mul_assoc,
    div_mul_div_cancel₀ (pow_ne_zero _ hmR), div_self hmR, one_mul]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  push_cast
  field_simp
  ring

end Fold

/-- Bernoulli sums over powers of the root of unity have norm at most the sum of the values. -/
theorem coeffNorm_bernoulliSum_le {p N : ℕ} (hp : p ≠ 0) (hN : N ≠ 0) (M l : ℕ) {b : ℝ}
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖bernoulliFun l x‖ ≤ b) :
    coeffNorm p (bernoulliSum N (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ M) l) ≤ N * b := by
  have hw : ((rootUnit p : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ := rfl
  have hlt : ∀ e : ℕ, (((e : ℤ) % (p : ℤ)).toNat) < p + 1 := fun e => by
    have h1 := Int.emod_lt_of_pos (e : ℤ) (by omega : (0 : ℤ) < p)
    have h2 := Int.emod_nonneg (e : ℤ) (by omega : (p : ℤ) ≠ 0)
    omega
  have hpow : ∀ k : ℕ, (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ M) ^ k =
      (-1 : ℝ) ^ (((M * k : ℕ) : ℤ) / (p : ℤ)).natAbs •
        AdjoinRoot.root _ ^ ((⟨_, hlt (M * k)⟩ : Fin (p + 1)) : ℕ) := fun k => by
    rw [← coe_zpow_of_coe_eq_root p hp (rootUnit p) hw, zpow_natCast, ← pow_mul,
      Units.val_pow_eq_pow_val, hw]
  have hsum : bernoulliSum N (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ M) l =
      ∑ k ∈ range N,
        (bernoulliFun l ((k : ℝ) / N) * (-1 : ℝ) ^ (((M * k : ℕ) : ℤ) / (p : ℤ)).natAbs) •
        (fun i : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ))
          ⟨_, hlt (M * k)⟩ :=
    Finset.sum_congr rfl fun k _ => by rw [hpow k, smul_smul]
  rw [hsum]
  refine le_trans (sInf_sum_abs_sum_le
    (fun i : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ)) (range N)
    (fun k => bernoulliFun l ((k : ℝ) / N) * (-1 : ℝ) ^ (((M * k : ℕ) : ℤ) / (p : ℤ)).natAbs)
    (fun k => ⟨_, hlt (M * k)⟩)) ?_
  refine (Finset.sum_le_card_nsmul _ _ b fun k hk => ?_).trans (by simp)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  refine hb _ ⟨by positivity, ?_⟩
  exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)).2
    (by exact_mod_cast (mem_range.1 hk).le)

/-- For `j ≥ 2` the inverse power `(p (A ^ (4L) - 1))⁻ʲ` is a cyclic sum up to `O(1/p)`. -/
theorem exists_inv_pow_sub_cyclicSum_le {L : ℕ} (hL : 0 < L) {j : ℕ} (hj : 2 ≤ j) :
    ∃ f ∈ classC, ∃ C : ℝ, ∀ p : ℕ, p ≠ 0 → Even p →
      ∀ u : AdjoinRoot (cyclotomic (2 * p) ℝ),
        (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (4 * L) - 1) * u = 1 →
        coeffNorm p (((p : ℝ) ^ j)⁻¹ • u ^ j -
          cyclicSum p (2 * L) (fun α => if (α : ℕ) = 0 then f else 0)) ≤ C / p := by
  obtain ⟨c, -, hc⟩ := exists_pow_eq_sum_bernoulliSum (j := j) (by omega)
  choose B hB using fun l => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun l).continuousOn
  refine ⟨fun t => c j * tentBernoulli j t, tentBernoulli_mem_classC (by omega) _,
    ∑ l ∈ Finset.Ico 1 j, |c l| * |B l|, fun p hp hev u hu => ?_⟩
  obtain ⟨r, hr2⟩ := hev
  obtain ⟨N, hN⟩ : Nat.gcd r L ∣ r := Nat.gcd_dvd_left r L
  obtain ⟨L', hL'⟩ : Nat.gcd r L ∣ L := Nat.gcd_dvd_right r L
  have hg : 0 < Nat.gcd r L := Nat.gcd_pos_of_pos_right _ hL
  generalize Nat.gcd r L = g at hN hL' hg
  have hp2 : p = 2 * g * N := by rw [hr2, hN]; ring
  have hN0 : N ≠ 0 := fun h => hp (by rw [hp2, h, mul_zero])
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hw : ((rootUnit p : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ := rfl
  obtain ⟨Y, hY⟩ : ∃ Y, Y = rootUnit p ^ (4 * L) := ⟨_, rfl⟩
  have hYv : (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ ^ (4 * L) := by
    rw [hY, Units.val_pow_eq_pow_val, hw]
  have hexp : 4 * L * N = p * (2 * L') := by rw [hp2, hL']; ring
  have hYN : (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) ^ N = 1 := by
    rw [hYv, ← pow_mul, hexp, pow_mul, root_pow_eq_neg_one p hp, pow_mul, neg_one_sq, one_pow]
  have hYp : Y ^ (p : ℤ) = 1 := Units.ext <| by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]
    calc (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) ^ p
        = (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) ^ (N * (2 * g)) :=
          congrArg (fun q => (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) ^ q)
            (hp2.trans (mul_comm _ _))
      _ = 1 := by rw [pow_mul, hYN, one_pow]
  rw [← hYv] at hu
  -- the cyclic sum is the leading term
  have hcyc : cyclicSum p (2 * L) (fun α => if (α : ℕ) = 0 then
      (fun t => c j * tentBernoulli j t) else 0) =
      ((p : ℝ) ^ j)⁻¹ • c j • ((N : ℝ) ^ (j - 1) •
        bernoulliSum N (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) j) := by
    rw [cyclicSum, sum_eq_single (⟨0, by omega⟩ : Fin (2 * (2 * L))) (fun b _ hb => ?_)
      (fun h => absurd (mem_univ _) h)]
    · have he : ∀ n : ℤ, rootUnit p ^ (2 * ((2 * L : ℕ) : ℤ) * n + ((0 : ℕ) : ℤ)) = Y ^ n :=
        fun n => by
          rw [hY, ← zpow_natCast (rootUnit p) (4 * L), ← zpow_mul]
          congr 1
          push_cast
          ring
      simp only [if_pos, he, mul_smul]
      rw [← smul_finsum, finsum_tentBernoulli (by omega) Y hp hYp,
        congrArg (fun q => bernoulliSum q (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) j) hp2,
        bernoulliSum_mul hN0 (by positivity) hYN]
      simp only [smul_smul]
      congr 1
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
      rw [show (p : ℝ) = 2 * g * N by exact_mod_cast hp2, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    · rw [if_neg fun h => hb (Fin.ext h)]
      simp
  rw [hcyc, hc _ N _ u hN0 hYN hu, ← Finset.Ico_insert_right (by omega : 1 ≤ j),
    sum_insert (by simp), smul_add, add_sub_cancel_left, smul_sum, sum_div]
  -- the lower terms
  have h0 : coeffNorm p 0 = 0 := by
    have := sInf_sum_abs_smul
      (fun i : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ)) 0 0
    simpa [coeffNorm] using this
  refine (Finset.le_sum_of_subadditive (coeffNorm p) h0.le
    (fun y z => sInf_sum_abs_add_le _ (exists_repr p hp y) (exists_repr p hp z)) _ _).trans ?_
  refine sum_le_sum fun l hl => ?_
  rw [mem_Ico] at hl
  have hT : coeffNorm p (bernoulliSum N (Y : AdjoinRoot (cyclotomic (2 * p) ℝ)) l) ≤ N * |B l| := by
    rw [hYv]
    exact coeffNorm_bernoulliSum_le hp hN0 _ _ fun x hx => (hB l x hx).trans (le_abs_self _)
  simp only [coeffNorm] at hT ⊢
  rw [sInf_sum_abs_smul, sInf_sum_abs_smul, sInf_sum_abs_smul, abs_inv, abs_pow, abs_pow,
    Nat.abs_cast, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hT (by positivity)) (abs_nonneg _)) (by positivity)).trans ?_
  have hNp : N ≤ p := hp2 ▸ Nat.le_mul_of_pos_left N (by omega)
  have hpow' : (N : ℝ) ^ (l - 1) * N ≤ (p : ℝ) ^ (j - 1) := by
    rw [← pow_succ, show l - 1 + 1 = l by omega]
    refine (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNp) l).trans
      (pow_le_pow_right₀ ?_ (by omega))
    exact_mod_cast Nat.pos_of_ne_zero hp
  calc ((p : ℝ) ^ j)⁻¹ * (|c l| * ((N : ℝ) ^ (l - 1) * (N * |B l|)))
      = ((p : ℝ) ^ j)⁻¹ * ((N : ℝ) ^ (l - 1) * N) * (|c l| * |B l|) := by ring
    _ ≤ ((p : ℝ) ^ j)⁻¹ * (p : ℝ) ^ (j - 1) * (|c l| * |B l|) := by gcongr
    _ = |c l| * |B l| / p := by
      rw [show j = j - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
      field_simp

end CyclicExpansion
