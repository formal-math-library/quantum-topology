import Canon.Lemmas.Cluster.Scattering.ClusterChamber

/-!
# The cluster chambers next to the initial one

The mutation of a seed `e` in the direction `k` is the seed `e'` with `e'ₖ = -eₖ` and
`e'ᵢ = eᵢ + max (εᵢₖ) 0 • eₖ` for the other indices.  The chamber of the mutated seed is the cone
on which all the `e'ᵢ` are non-negative, so its facets lie in their orthogonal complements: for
one mutation this is Lemma 5.12 of Gross, Hacking, Keel and Kontsevich, *Canonical bases for
cluster algebras*.

## Main results

* `Checks.ClusterChamber.isGVector_mutationAt`: the g-vector of the new variable.
* `Checks.ClusterChamber.mem_clusterChamber_mutationAt`: the chamber of the mutated seed.
-/

noncomputable section

open Cluster MvPolynomial SkewSymmetrizableSeed

namespace Checks.ClusterChamber

variable {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℤ}

/-- The exchangeable index `k` of the seeds with principal coefficients. -/
abbrev dir (k : Fin n) : (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) :=
  ⟨Fin.castAdd n k, Finset.mem_map_of_mem (Fin.castAddEmb n) (Finset.mem_univ k)⟩

/-- The mutation of the initial seed in the direction `k`. -/
abbrev adjacentSeed (ε : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :=
  mutationAt (dir k) (principalInitialSeed ε).1 (principalInitialSeed ε).2

/-- The new variable has the g-vector `-fₖ + ∑ max (-εₖₐ) 0 • fₐ`. -/
theorem isGVector_mutationAt (ε : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    IsGVector ε ((adjacentSeed ε k).1 (Fin.castAdd n k))
      fun a => max (-ε k a) 0 - if a = k then 1 else 0 := by
  set F := FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n ⊕ Fin n) ℚ) F
  have hX : ∀ l, algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X l) ≠ 0 := fun l =>
    (map_ne_zero_iff _ hinj).2 (X_ne_zero l)
  let b : Fin n ⊕ Fin n → ℤ := Sum.elim (ε k) fun a => if a = k then 1 else 0
  have hz : (adjacentSeed ε k).1 (Fin.castAdd n k) =
      (∏ l, algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X l) ^ (b l).toNat +
        ∏ l, algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X l) ^ (-b l).toNat) /
          algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X (.inl k)) := by
    simp only [adjacentSeed, mutationAt, Function.update_self, principalInitialSeed,
      Matrix.of_apply, finSumFinEquiv_symm_apply_castAdd]
    rw [← Equiv.prod_comp finSumFinEquiv, ← Equiv.prod_comp finSumFinEquiv]
    simp [b]
    rfl
  refine isGVector_sum_prod_zpow (Finset.univ : Finset Bool) 1
    (fun s l => max (bif s then b l else -b l) 0 - if l = .inl k then 1 else 0)
    (fun s _ => funext fun a => ?_) ?_ ?_
  · rw [exponentWeight_apply]
    cases s
    · have h : ∀ j, max (-b (.inr j)) 0 = 0 := fun j => by
        simp only [b, Sum.elim_inr]
        split_ifs <;> rfl
      simp [h]
      simp [b]
    · have h : ∀ j, max (b (.inr j)) 0 = if j = k then 1 else 0 := fun j => by
        simp only [b, Sum.elim_inr]
        split_ifs <;> rfl
      simp [h]
      simp only [b, Sum.elim_inl]
      omega
  · rw [hz]
    refine div_ne_zero ?_ (hX _)
    simp only [← map_pow, ← map_prod, ← map_add]
    refine (map_ne_zero_iff _ hinj).2 fun h => ?_
    simpa using congrArg (eval fun _ => (1 : ℚ)) h
  · have h : ∀ c : Fin n ⊕ Fin n → ℤ,
        (∏ l, algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X l) ^ (c l).toNat) /
          algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X (.inl k)) =
        ∏ l, algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) F (X l) ^
          (max (c l) 0 - if l = .inl k then 1 else 0) := fun c => by
      simp only [zpow_sub₀ (hX _), Finset.prod_div_distrib, ← Int.ofNat_toNat, zpow_natCast]
      refine congrArg (_ / ·) (Eq.symm ?_)
      rw [Finset.prod_eq_single (.inl k) (fun l _ hl => by rw [if_neg hl, zpow_zero]) (by simp),
        if_pos rfl, zpow_one]
    rw [hz, Fintype.sum_bool, add_div, h b, h fun l => -b l]
    simp only [Pi.one_apply, Nat.cast_one, one_mul]
    rfl

variable {d : Fin n → ℕ+} {hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)}

/-- **The chamber of the mutated seed** is the cone on which all elements of the mutated seed are
non-negative: those are `-eₖ` and `eᵢ + max (εᵢₖ) 0 • eₖ`. -/
theorem mem_clusterChamber_mutationAt {k : Fin n}
    {h : LabelledReachable (principalInitialSeed ε) (adjacentSeed ε k)} {x : Fin n → ℝ} :
    x ∈ clusterChamber d ε hε (adjacentSeed ε k) h ↔
      0 ≤ -x k ∧ ∀ i ≠ k, 0 ≤ x i + (max (ε i k) 0 : ℤ) * x k := by
  set L : Fin n → ℕ := fun a => multiplierLcm d / d a
  have hd : ∀ a, (d a : ℕ) * L a = multiplierLcm d := fun a =>
    Nat.mul_div_cancel' (Finset.dvd_lcm (f := fun i => (d i : ℕ)) (Finset.mem_univ a))
  have hL : ∀ a, (0 : ℝ) < L a := fun a => by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => ?_)
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 ((hd a).symm.trans (by rw [h0, mul_zero]))
    exact (d i).pos.ne' hi
  have hkk : ε k k = 0 := by
    have h1 := hε k k
    have h2 : ((d k : ℕ) : ℤ) * ε k k = 0 := by omega
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast (d k).pos.ne')
  have hm : ∀ i, (L i : ℝ) * (max (-ε k i) 0 : ℤ) = L k * (max (ε i k) 0 : ℤ) := fun i => by
    have h1 : ((d k : ℕ) : ℤ) * max (-ε k i) 0 = (d i : ℕ) * max (ε i k) 0 := by
      rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg _), mul_neg, hε k i, neg_neg, mul_zero, mul_zero]
    have h2 : ((d k : ℕ) : ℤ) * L k = (d i : ℕ) * L i := by exact_mod_cast (hd k).trans (hd i).symm
    have h3 : (L i : ℤ) * max (-ε k i) 0 = L k * max (ε i k) 0 := by
      refine mul_left_cancel₀ (a := ((d k : ℕ) : ℤ)) (by exact_mod_cast (d k).pos.ne') ?_
      linear_combination (L i : ℤ) * h1 - max (ε i k) 0 * h2
    exact_mod_cast h3
  let g : Fin n → Fin n → ℤ := fun i =>
    if i = k then fun a => max (-ε k a) 0 - if a = k then 1 else 0 else Pi.single i 1
  have hg : ∀ i, IsGVector ε ((adjacentSeed ε k).1 (Fin.castAdd n i)) (g i) := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simpa only [g, if_pos] using isGVector_mutationAt ε i
    · simp only [g, if_neg hi, adjacentSeed, mutationAt]
      rw [Function.update_of_ne fun h0 => hi (Fin.castAdd_injective n n h0)]
      exact isGVector_principalInitialSeed ε i
  have hsum : ∀ (c : Fin n → ℝ) (a : Fin n), ∑ i, c i * (dualBasisPoint d (g i) a : ℝ) =
      L a * if a = k then -c k else c a + c k * (max (-ε k a) 0 : ℤ) := fun c a => by
    have h0 : ∀ i, (dualBasisPoint d (g i) a : ℝ) = L a * g i a := fun i => by
      rw [dualBasisPoint, Int.cast_mul, Int.cast_natCast]
    have h1 : ∀ i ∈ Finset.univ.erase k, c i * (dualBasisPoint d (g i) a : ℝ) =
        if a = i then L a * c i else 0 := fun i hi => by
      rw [h0, show g i = Pi.single i 1 from if_neg (Finset.ne_of_mem_erase hi), Pi.single_apply]
      split_ifs <;> simp [mul_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_congr rfl h1,
      Finset.sum_ite_eq, h0]
    rcases eq_or_ne a k with rfl | ha
    · simp [g, hkk, mul_comm]
    · rw [if_pos (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩), if_neg ha]
      simp only [g, if_pos, if_neg ha, sub_zero]
      ring
  rw [mem_clusterChamber_iff hg]
  simp only [hsum]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, fun i hi => ?_⟩
    · simpa only [if_pos, mul_neg, neg_neg] using mul_nonneg (hL k).le (hc k)
    · have := mul_nonneg (hL i).le (hc i)
      simp only [if_neg hi, if_pos]
      linear_combination this - c k * hm i
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => if i = k then -x k / L k else (x i + (max (ε i k) 0 : ℤ) * x k) / L i,
      fun i => ?_, funext fun a => ?_⟩
    · dsimp only
      split_ifs with hi
      · exact div_nonneg h1 (hL k).le
      · exact div_nonneg (h2 i hi) (hL i).le
    · have h3 := (hL k).ne'
      have h4 := (hL a).ne'
      dsimp only
      rcases eq_or_ne a k with rfl | ha
      · rw [if_pos rfl, if_pos rfl]
        field_simp
      · rw [if_neg ha, if_neg ha, if_pos rfl]
        field_simp
        linear_combination x k * hm a

end Checks.ClusterChamber
