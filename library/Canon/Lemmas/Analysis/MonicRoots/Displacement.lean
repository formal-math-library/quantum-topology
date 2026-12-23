/-
How far the roots of a polynomial move.
-/
import Canon.Lemmas.Analysis.MonicRoots.ClosedSets

/-!
# The displacement of roots

The coefficients of a monic polynomial are sums of products of roots.  Suppose that they change by
small multiples of products with one factor less.  If the distances of the roots are comparable with
their norms, then each root moves by a small amount.

## Main results

* `MonicRoots.exists_prod_X_sub_C_eq_of_lt`: this estimate.
-/

open Metric Polynomial

namespace MonicRoots

section

variable {m : ℕ} {c K R : ℝ} {a : Fin m → ℂ} {δ t : ℝ} {z : ℂ}

/-- Products of roots and powers of the variable with one factor less than there are roots. -/
private theorem prod_norm_mul_pow_le (hc : 0 < c) (hs : ∀ i j, i ≠ j → c * ‖a i‖ ≤ ‖a i - a j‖)
    {i₀ : Fin m} (h₀ : ∀ i, ‖z - a i₀‖ ≤ ‖z - a i‖) {J : Finset (Fin m)} {n : ℕ}
    (hJ : J.card + n + 1 = m) : (∏ i ∈ J, ‖a i‖) * ‖z‖ ^ n ≤
      (2 + 2 / c) ^ m * ∏ i ∈ Finset.univ.erase i₀, ‖z - a i‖ := by
  have hM : 1 ≤ 2 + 2 / c := by linarith [(by positivity : 0 < 2 / c)]
  have h1 {i : Fin m} (hi : i ≠ i₀) : max ‖a i‖ ‖z‖ ≤ (1 + 2 / c) * ‖z - a i‖ := by
    have h2 : ‖a i‖ ≤ 2 / c * ‖z - a i‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (a i) z (a i₀)
      rw [norm_sub_rev (a i) z] at h3
      linarith [h₀ i, hs i i₀ hi]
    have h3 : ‖z‖ ≤ ‖z - a i‖ + ‖a i‖ := by simpa using norm_add_le (z - a i) (a i)
    exact max_le (by nlinarith [norm_nonneg (z - a i)]) (by linarith)
  have h2 {i : Fin m} (hi : i ≠ i₀) : max ‖a i‖ ‖z‖ ≤ (2 + 2 / c) * ‖z - a i‖ :=
    (h1 hi).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
    by_contra! h
    have h3 := congrArg Finset.card (Finset.eq_univ_iff_forall.2 h)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  let σ := Equiv.swap i₀ j
  have hσ (i : Fin m) (hi : i ∈ J) : σ i ≠ i₀ ∧ ‖a i‖ ≤ (2 + 2 / c) * ‖z - a (σ i)‖ := by
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rcases eq_or_ne i i₀ with rfl | hi'
    · have h3 : ‖a i‖ ≤ ‖z‖ + ‖z - a i‖ := by
        simpa [norm_sub_rev] using norm_add_le z (a i - z)
      have h4 := (le_max_right _ _).trans (h1 hij.symm)
      rw [Equiv.swap_apply_left]
      exact ⟨hij.symm, by linarith [h₀ j]⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hi' hij]
      exact ⟨hi', (le_max_left _ _).trans (h2 hi')⟩
  have hJσ : J.map σ.toEmbedding ⊆ Finset.univ.erase i₀ := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_erase.2 ⟨(hσ k hk).1, Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase i₀ \ J.map σ.toEmbedding).card = n := by
    rw [Finset.card_sdiff_of_subset hJσ, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have h3 : ∏ i ∈ J, ‖a i‖ ≤ ∏ i ∈ J.map σ.toEmbedding, (2 + 2 / c) * ‖z - a i‖ := by
    rw [Finset.prod_map]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => (hσ i hi).2
  have h4 : ‖z‖ ^ n ≤ ∏ i ∈ Finset.univ.erase i₀ \ J.map σ.toEmbedding,
      (2 + 2 / c) * ‖z - a i‖ := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => (le_max_right _ _).trans
      (h2 (Finset.ne_of_mem_erase (Finset.mem_sdiff.1 hi).1))
  calc (∏ i ∈ J, ‖a i‖) * ‖z‖ ^ n
      ≤ (∏ i ∈ J.map σ.toEmbedding, (2 + 2 / c) * ‖z - a i‖) *
          ∏ i ∈ Finset.univ.erase i₀ \ J.map σ.toEmbedding, (2 + 2 / c) * ‖z - a i‖ :=
        mul_le_mul h3 h4 (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
    _ = (2 + 2 / c) ^ (m - 1) * ∏ i ∈ Finset.univ.erase i₀, ‖z - a i‖ := by
        rw [mul_comm, Finset.prod_sdiff hJσ, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (Nat.sub_le _ _)) (by positivity)

/-- Powers of the variable, where this is not near a root. -/
private theorem mul_pow_max_le (hm : 0 < m) (hK : 1 ≤ K) (hR : 1 ≤ R) (ha : ∀ i, ‖a i‖ ≤ R)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : ∀ i, K * t ≤ ‖z - a i‖) :
    K * (t ^ m * max 1 ‖z‖ ^ (m - 1)) ≤ (1 + R) ^ m * ∏ i, ‖z - a i‖ := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 (i : Fin m) : t * max 1 ‖z‖ ≤ (1 + R) * ‖z - a i‖ := by
    have h2 : ‖z‖ ≤ ‖z - a i‖ + ‖a i‖ := by simpa using norm_add_le (z - a i) (a i)
    have h3 : max 1 ‖z‖ ≤ ‖z - a i‖ + R :=
      max_le (hR.trans (le_add_of_nonneg_left (norm_nonneg _))) (h2.trans (by linarith [ha i]))
    have h4 : t ≤ ‖z - a i‖ := (le_mul_of_one_le_left ht hK).trans (hz i)
    calc t * max 1 ‖z‖ ≤ t * (‖z - a i‖ + R) := mul_le_mul_of_nonneg_left h3 ht
      _ = t * ‖z - a i‖ + R * t := by ring
      _ ≤ 1 * ‖z - a i‖ + R * ‖z - a i‖ := by gcongr
      _ = _ := by ring
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin m))]
  have h2 : (t * max 1 ‖z‖) ^ (m - 1) ≤
      (1 + R) ^ m * ∏ i ∈ Finset.univ.erase (0 : Fin m), ‖z - a i‖ := by
    have h3 : (Finset.univ.erase (0 : Fin m)).card = m - 1 := by simp
    rw [← h3, ← Finset.prod_const]
    refine (Finset.prod_le_prod (fun i _ => by positivity) fun i _ => h1 i).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) ?_) (by positivity)
    simp
  calc K * (t ^ m * max 1 ‖z‖ ^ (m - 1)) = K * t * (t * max 1 ‖z‖) ^ (m - 1) := by
        rw [mul_pow, ← Nat.sub_add_cancel hm]
        simp only [Nat.add_sub_cancel]
        ring
    _ ≤ ‖z - a 0‖ * ((1 + R) ^ m * ∏ i ∈ Finset.univ.erase (0 : Fin m), ‖z - a i‖) :=
      mul_le_mul (hz 0) h2 (by positivity) (norm_nonneg _)
    _ = _ := by ring

/-- The change of a polynomial is smaller than its values away from the roots. -/
private theorem norm_eval_sub_prod_lt_of_lt (hm : 0 < m) (hc : 0 < c)
    (hK : m * ((2 + 2 / c) ^ m + (1 + R) ^ m) < K) (hK1 : 1 ≤ K) (hR : 1 ≤ R) (ha : ∀ i, ‖a i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → c * ‖a i‖ ≤ ‖a i - a j‖) {Q : ℂ[X]} (hQ : Q.Monic) (hQm : Q.natDegree = m)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hco : ∀ k < m, ∃ J : Finset (Fin m), J.card + k + 1 = m ∧
      ‖Q.coeff k - (∏ i, (X - C (a i))).coeff k‖ ≤ δ * ∏ i ∈ J, ‖a i‖ + t ^ m)
    (hz : ∀ i, K * (δ + t) < ‖z - a i‖) : ‖Q.eval z - ∏ i, (z - a i)‖ < ‖∏ i, (z - a i)‖ := by
  have : NeZero m := ⟨hm.ne'⟩
  set P : ℂ[X] := ∏ i, (X - C (a i)) with hPdef
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)
  have hPm : P.natDegree = m := by
    simp [hPdef, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
  have hPe : P.eval z = ∏ i, (z - a i) := by simp [hPdef, eval_prod]
  have hdeg : (Q - P).natDegree < m := by
    rcases eq_or_ne (Q - P) 0 with h | h
    · rwa [h, natDegree_zero]
    · refine (natDegree_lt_iff_degree_lt h).2 ?_
      rw [← hQm, ← degree_eq_natDegree hQ.ne_zero]
      exact degree_sub_lt_left (by rw [degree_eq_natDegree hQ.ne_zero,
        degree_eq_natDegree hP.ne_zero, hQm, hPm]) hQ.ne_zero (hQ.trans hP.symm)
  obtain ⟨i₀, h₀⟩ := Finite.exists_min fun i => ‖z - a i‖
  have hterm : ∀ k ∈ Finset.range m, ‖(Q - P).coeff k * z ^ k‖ ≤
      δ * ((2 + 2 / c) ^ m * ∏ i ∈ Finset.univ.erase i₀, ‖z - a i‖) +
        t ^ m * max 1 ‖z‖ ^ (m - 1) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨J, hJ, h⟩ := hco k hk'
    have h1 : ‖z‖ ^ k ≤ max 1 ‖z‖ ^ (m - 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    rw [coeff_sub, norm_mul, norm_pow]
    calc ‖Q.coeff k - P.coeff k‖ * ‖z‖ ^ k ≤ (δ * ∏ i ∈ J, ‖a i‖ + t ^ m) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = δ * ((∏ i ∈ J, ‖a i‖) * ‖z‖ ^ k) + t ^ m * ‖z‖ ^ k := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (prod_norm_mul_pow_le hc hs h₀ hJ) hδ)
          (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hpos : 0 < ∏ i, ‖z - a i‖ := Finset.prod_pos fun i _ =>
    lt_of_le_of_lt (by positivity) (hz i)
  have h1 : K * (δ * ((2 + 2 / c) ^ m * ∏ i ∈ Finset.univ.erase i₀, ‖z - a i‖)) ≤
      (2 + 2 / c) ^ m * ∏ i, ‖z - a i‖ := by
    have h2 : K * δ ≤ ‖z - a i₀‖ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht)
      (zero_le_one.trans hK1)).trans (hz i₀).le
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
  have h2 := mul_pow_max_le (z := z) hm hK1 hR ha ht ht1 fun i =>
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) (zero_le_one.trans hK1)).trans (hz i).le
  rw [← hPe, ← eval_sub, eval_eq_sum_range' hdeg, hPe, norm_prod]
  refine lt_of_mul_lt_mul_left (a := K) ?_ (by positivity)
  have h3 := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
  rw [Finset.card_range, nsmul_eq_mul] at h3
  calc K * ‖∑ k ∈ Finset.range m, (Q - P).coeff k * z ^ k‖
      ≤ K * (m * (δ * ((2 + 2 / c) ^ m * ∏ i ∈ Finset.univ.erase i₀, ‖z - a i‖) +
          t ^ m * max 1 ‖z‖ ^ (m - 1))) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = m * (K * (δ * ((2 + 2 / c) ^ m * ∏ i ∈ Finset.univ.erase i₀, ‖z - a i‖)) +
          K * (t ^ m * max 1 ‖z‖ ^ (m - 1))) := by ring
    _ ≤ m * ((2 + 2 / c) ^ m * ∏ i, ‖z - a i‖ + (1 + R) ^ m * ∏ i, ‖z - a i‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = m * ((2 + 2 / c) ^ m + (1 + R) ^ m) * ∏ i, ‖z - a i‖ := by ring
    _ < K * ∏ i, ‖z - a i‖ := mul_lt_mul_of_pos_right hK hpos

end

/-- **The displacement of roots**, if the coefficients change by products with one factor less. -/
theorem exists_prod_X_sub_C_eq_of_lt (m : ℕ) {c : ℝ} (hc : 0 < c) (R : ℝ) : ∃ K, 0 < K ∧
    ∀ (a : Fin m → ℂ) (Q : ℂ[X]) (δ η : ℝ), (∀ i, ‖a i‖ ≤ R) →
      (∀ i j, i ≠ j → c * ‖a i‖ ≤ ‖a i - a j‖) → Q.Monic → Q.natDegree = m → 0 ≤ δ → 0 ≤ η →
      η ≤ 1 → (∀ k < m, ∃ J : Finset (Fin m), J.card + k + 1 = m ∧
        ‖Q.coeff k - (∏ i, (X - C (a i))).coeff k‖ ≤ δ * ∏ i ∈ J, ‖a i‖ + η) →
      ∃ y : Fin m → ℂ, Q = ∏ i, (X - C (y i)) ∧
        ∀ i, ‖y i - a i‖ ≤ K * (δ + η ^ (1 / (m : ℝ))) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, one_pos, fun a Q δ η _ _ hQ hQm _ _ _ _ => ⟨a, ?_, fun i => i.elim0⟩⟩
    simpa using hQ.natDegree_eq_zero.1 hQm
  set L : ℝ := m * ((2 + 2 / c) ^ m + (1 + max 1 R) ^ m) + 1 with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  refine ⟨L * (1 + 4 / c), by positivity, fun a Q δ η ha hs hQ hQm hδ hη hη1 hco => ?_⟩
  set t := η ^ (1 / (m : ℝ))
  have ht : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one hη hη1 (by positivity)
  have htm : t ^ m = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hr : 0 ≤ L * (δ + t) := by positivity
  set r := L * (δ + t)
  have hmeet (i j : Fin m) (hij : i ≠ j) (h : ¬Disjoint (closedBall (a i) r) (closedBall (a j) r)) :
      c * ‖a i‖ ≤ 2 * r := by
    obtain ⟨z, hi, hj⟩ := Set.not_disjoint_iff.1 h
    rw [mem_closedBall_iff_norm] at hi hj
    have h1 := norm_sub_le_norm_sub_add_norm_sub (a i) z (a j)
    rw [norm_sub_rev (a i) z] at h1
    linarith [hs i j hij]
  obtain ⟨y, hy, hya⟩ := exists_prod_X_sub_C_of_norm_lt (a := a) (B := fun i => closedBall (a i) r)
    (fun _ => isClosed_closedBall) (fun i => mem_closedBall_self hr)
    (fun i => if c * ‖a i‖ ≤ 2 * r then none else some i) (fun i j hij => by
      by_contra hd
      have hne : i ≠ j := fun h => hij (h ▸ rfl)
      exact hij ((if_pos (hmeet i j hne hd)).trans
        (if_pos (hmeet j i hne.symm fun h => hd h.symm)).symm)) hQ hQm
    fun z hz => norm_eval_sub_prod_lt_of_lt hm hc (lt_add_one _) hL1 (le_max_left 1 R)
      (fun i => (ha i).trans (le_max_right _ _)) hs hQ hQm hδ ht ht1 (htm ▸ hco)
      fun i => not_le.1 fun h => hz i (mem_closedBall_iff_norm.2 h)
  refine ⟨y, hy, fun i => ?_⟩
  obtain ⟨j, hj, hyj⟩ := hya i
  rw [mem_closedBall_iff_norm] at hyj
  have h0 : L * (1 + 4 / c) * (δ + t) = r + 4 * (r / c) := by
    simp only [r]
    ring
  rw [h0]
  by_cases hi : c * ‖a i‖ ≤ 2 * r
  · rw [if_pos hi] at hj
    have hj' : c * ‖a j‖ ≤ 2 * r := by
      by_contra h
      rw [if_neg h] at hj
      exact Option.some_ne_none _ hj
    have h1 : ‖a i‖ ≤ 2 * (r / c) := by rwa [← mul_div_assoc, le_div_iff₀' hc]
    have h2 : ‖a j‖ ≤ 2 * (r / c) := by rwa [← mul_div_assoc, le_div_iff₀' hc]
    have h3 := norm_sub_le_norm_sub_add_norm_sub (y i) (a j) (a i)
    linarith [norm_sub_le (a j) (a i)]
  · have hij : j = i := by
      rw [if_neg hi] at hj
      split at hj
      exacts [absurd hj (Option.some_ne_none _).symm, Option.some_inj.1 hj]
    subst hij
    exact hyj.trans (le_add_of_nonneg_right (by positivity))

end MonicRoots
