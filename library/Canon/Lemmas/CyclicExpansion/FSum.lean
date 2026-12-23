import Canon.Lemmas.CyclicExpansion.Root

/-!
# Sums over the integers of sampled maps times powers of `A`

In `ℝ[A]/(φ_{2p}(A))` the sum `(1/p) ∑_{n ∈ ℤ} f(n/p) A ^ (N n + a)`, for a continuous map `f` with
compact support and an integer `N ≠ 0`, can be written as `∑_{n ≤ p} c_n A ^ n` with all
coefficients of size `O(1/p)`: each power `A ^ k`, `0 ≤ k < p`, receives a number of terms that is
bounded independently of `p`.  The bounds are stated for the least sup-norm of a representation,
`sInf ((fun c => ⨆ n, |c n|) '' {c | ∑ n, c n • A ^ n = y})`.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- A continuous map `ℝ → ℝ` with compact support is bounded and vanishes outside a bounded
interval. -/
theorem exists_bound_of_hasCompactSupport {f : ℝ → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ (B : ℝ) (R : ℕ), 0 ≤ B ∧ (∀ t, |f t| ≤ B) ∧ ∀ t, (R : ℝ) < |t| → f t = 0 := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, ⌈r⌉₊, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _), fun t ht => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h1 := hr hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
  have h2 : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  linarith

/-- In `ℝ[A]/(φ_{2p}(A))`, a sum `∑_{n ∈ ℤ} f(n/p) A ^ (N n + a)`, `N ≠ 0`, with `|f| ≤ B` and
`f = 0` outside `[-R, R]`, has a representation `∑_{n ≤ p} c_n A ^ n` with all
`|c_n| ≤ (2 (|N| R + |a|) + 1) B`, whatever `p` is. -/
theorem sInf_finsum_zpow_le (p : ℕ) (hp : p ≠ 0) (u : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : (u : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _) {N : ℤ} (hN : N ≠ 0)
    (a : ℤ) (f : ℝ → ℝ) {B : ℝ} {R : ℕ} (hB : 0 ≤ B) (hfB : ∀ t, |f t| ≤ B)
    (hfR : ∀ t, (R : ℝ) < |t| → f t = 0) :
    sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          ∑ᶠ n : ℤ, f (n / p) • ((u ^ (N * n + a) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ))}) ≤
      (2 * (N.natAbs * R + a.natAbs) + 1 : ℕ) * B := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set I : Finset ℤ := Icc (-((R : ℤ) * p)) ((R : ℤ) * p) with hI
  have hlt : ∀ e : ℤ, (e % (p : ℤ)).toNat < p + 1 := by
    intro e
    have h1 := Int.emod_lt_of_pos e hp'
    have h2 := Int.emod_nonneg e hp'.ne'
    omega
  set r : ℤ → Fin (p + 1) := fun n => ⟨((N * n + a) % (p : ℤ)).toNat, hlt _⟩ with hr
  set g : ℤ → ℝ := fun n => f (n / p) * (-1 : ℝ) ^ ((N * n + a) / (p : ℤ)).natAbs with hg
  have hsum : ∑ᶠ n : ℤ, f (n / p) • ((u ^ (N * n + a) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) =
      ∑ n ∈ I, g n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ ((r n : Fin (p + 1)) : ℕ) := by
    rw [finsum_eq_sum_of_support_subset (s := I)]
    · refine sum_congr rfl fun n _ => ?_
      rw [coe_zpow_of_coe_eq_root p hp u hu, smul_smul]
    · intro n hn
      rw [Function.mem_support] at hn
      by_contra hnI
      apply hn
      have hbig : (R : ℝ) < |(n : ℝ) / p| := by
        rw [abs_div, abs_of_pos hpR, lt_div_iff₀ hpR]
        have : (R : ℤ) * p < |n| := by
          rw [hI, Finset.coe_Icc, Set.mem_Icc, not_and_or] at hnI
          rcases hnI with h | h
          · have := neg_le_abs n
            omega
          · have := le_abs_self n
            omega
        exact_mod_cast this
      rw [hfR _ hbig, zero_smul]
  rw [hsum]
  refine sInf_iSup_abs_sum_le
    (fun i : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ)) I g r hB
    (fun n _ => ?_) (fun i => ?_)
  · rw [hg]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact hfB _
  · set M : ℤ := ((N.natAbs * R + a.natAbs : ℕ) : ℤ) with hM
    have hcard : (Icc (-M) M).card = 2 * (N.natAbs * R + a.natAbs) + 1 := by
      rw [Int.card_Icc, hM]
      omega
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun n => (N * n + a) / (p : ℤ)) ?_ ?_
    · intro n hn
      rw [Finset.coe_filter] at hn
      have hnI := hn.1
      rw [hI, Finset.mem_Icc] at hnI
      have habs : |N * n + a| ≤ M * p := by
        have h1 : |n| ≤ (R : ℤ) * p := abs_le.mpr hnI
        have h2 : |N * n| ≤ (N.natAbs : ℤ) * ((R : ℤ) * p) := by
          rw [abs_mul, Int.abs_eq_natAbs N]
          exact mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)
        have h3 : |a| ≤ (a.natAbs : ℤ) * p := by
          rw [Int.abs_eq_natAbs a]
          have : (1 : ℤ) ≤ p := hp'
          nlinarith [Int.natCast_nonneg a.natAbs]
        calc |N * n + a| ≤ |N * n| + |a| := abs_add_le _ _
          _ ≤ (N.natAbs : ℤ) * ((R : ℤ) * p) + (a.natAbs : ℤ) * p := add_le_add h2 h3
          _ = M * p := by rw [hM]; push_cast; ring
      rw [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · refine Int.le_ediv_of_mul_le hp' ?_
        have := neg_abs_le (N * n + a)
        linarith
      · refine Int.ediv_le_of_le_mul hp' ?_
        have := le_abs_self (N * n + a)
        linarith
    · intro n hn n' hn' heq
      rw [Finset.coe_filter] at hn hn'
      have h1 : ((N * n + a) % (p : ℤ)).toNat = ((N * n' + a) % (p : ℤ)).toNat := by
        have e1 := congrArg Fin.val hn.2
        have e2 := congrArg Fin.val hn'.2
        simp only [hr] at e1 e2
        rw [e1, e2]
      have h2 : (N * n + a) % (p : ℤ) = (N * n' + a) % (p : ℤ) := by
        have h3 := Int.emod_nonneg (N * n + a) hp'.ne'
        have h4 := Int.emod_nonneg (N * n' + a) hp'.ne'
        omega
      have h5 : N * n + a = N * n' + a := by
        rw [← Int.emod_add_mul_ediv (N * n + a) p, ← Int.emod_add_mul_ediv (N * n' + a) p, h2]
        simp only at heq
        rw [heq]
      exact mul_left_cancel₀ hN (add_right_cancel h5)

/-- The least sup-norm of a representation is subadditive over finite sums, when every vector
has a representation. -/
theorem sInf_iSup_abs_finset_sum_le {ι M κ : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (v : ι → M) (hv : ∀ y : M, ∃ c : ι → ℝ, ∑ i, c i • v i = y) (s : Finset κ) (y : κ → M) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = ∑ j ∈ s, y j}) ≤
      ∑ j ∈ s, sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y j}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact sInf_iSup_abs_le_of_forall v 0 (by simp) le_rfl (by simp)
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (sInf_iSup_abs_add_le v (hv _) (hv _)).trans (by gcongr)

/-- The sums over `ℤ` in a cyclic expansion are of size `O(1/p)`: for continuous maps `f j` with
compact support, an integer `N ≠ 0` and integers `a j`, there is a constant `C` such that for
every `p ≠ 0` the element `(1/p) ∑_j ∑_{n ∈ ℤ} f_j(n/p) A ^ (N n + a_j)` of `ℝ[A]/(φ_{2p}(A))` has
a representation `∑_{n ≤ p} c_n A ^ n` with all `|c_n|` arbitrarily close to at most `C / p`. -/
theorem exists_sInf_sum_finsum_zpow_le {J : Type*} [Fintype J] {N : ℤ} (hN : N ≠ 0) (a : J → ℤ)
    (f : J → ℝ → ℝ) (hf : ∀ j, Continuous (f j) ∧ HasCompactSupport (f j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p ≠ 0 → ∀ u : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ,
      (u : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          (1 / (p : ℝ)) • ∑ j, ∑ᶠ n : ℤ, f j (n / p) •
            ((u ^ (N * n + a j) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
              AdjoinRoot (cyclotomic (2 * p) ℝ))}) ≤ C / p := by
  choose B R hB hfB hfR using fun j => exists_bound_of_hasCompactSupport (hf j).1 (hf j).2
  refine ⟨∑ j, (2 * (N.natAbs * R j + (a j).natAbs) + 1 : ℕ) * B j,
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hB j), fun p hp u hu => ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [sInf_iSup_abs_smul, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hpR.le
  refine (sInf_iSup_abs_finset_sum_le _ (exists_repr p hp) _ _).trans ?_
  exact sum_le_sum fun j _ => sInf_finsum_zpow_le p hp u hu hN (a j) (f j) (hB j) (hfB j) (hfR j)

end CyclicExpansion
