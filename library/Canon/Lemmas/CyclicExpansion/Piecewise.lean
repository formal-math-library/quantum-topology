import Canon.Lemmas.CyclicExpansion.SumNorm
import Mathlib.Topology.Algebra.Polynomial

/-!
# The polynomial of an expansion by maps that need not be continuous

The maps of a cyclic expansion are continuous, have compact support and are piecewise polynomial.
Without continuity such a map is still bounded and vanishes outside a bounded interval, and this is
all that the uniqueness of the polynomial needs: a sequence
`y p = P(A) + (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)` with bounded maps `f_α` of
bounded support determines the Laurent polynomial `P` with integer coefficients.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- A map `ℝ → ℝ` with compact support which agrees with a polynomial on every open interval free
of points of a finite set is bounded and vanishes outside a bounded interval.  It need not be
continuous. -/
theorem exists_bound_of_piecewise_eval {f : ℝ → ℝ} (hs : HasCompactSupport f)
    (hp : ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
      ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f t = q.eval t) :
    ∃ (B : ℝ) (R : ℕ), 0 ≤ B ∧ (∀ t, |f t| ≤ B) ∧ ∀ t, (R : ℝ) < |t| → f t = 0 := by
  obtain ⟨S, hS⟩ := hp
  -- near every point the map is bounded
  have hloc : ∀ x : ℝ, ∃ u ∈ nhds x, ∃ B : ℝ, ∀ t ∈ u, |f t| ≤ B := by
    intro x
    obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ s ∈ S, s ≠ x → ε ≤ |s - x| := by
      have hfin : ((S.erase x : Finset ℝ) : Set ℝ)ᶜ ∈ nhds x :=
        (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hfin
      refine ⟨ε, hε, fun s hs hsx => not_lt.1 fun hlt => ?_⟩
      exact h (Metric.mem_ball.2 ((Real.dist_eq s x).trans_lt hlt)) (by simp [hs, hsx])
    have hbd : ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ B : ℝ, ∀ t ∈ Set.Ioo a b, |f t| ≤ B := by
      intro a b hab
      obtain ⟨q, hq⟩ := hS a b hab
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        (f := fun t => q.eval t) q.continuous.continuousOn
      exact ⟨B, fun t ht => by rw [hq t ht]; exact hB t (Set.Ioo_subset_Icc_self ht)⟩
    obtain ⟨B₁, h₁⟩ := hbd (x - ε) x fun s hs hmem => by
      have := hεS s hs hmem.2.ne
      rw [abs_of_neg (sub_neg.2 hmem.2)] at this
      linarith [hmem.1]
    obtain ⟨B₂, h₂⟩ := hbd x (x + ε) fun s hs hmem => by
      have := hεS s hs hmem.1.ne'
      rw [abs_of_pos (sub_pos.2 hmem.1)] at this
      linarith [hmem.2]
    refine ⟨Set.Ioo (x - ε) (x + ε), Ioo_mem_nhds (by linarith) (by linarith),
      max (max B₁ B₂) |f x|, fun t ht => ?_⟩
    rcases lt_trichotomy t x with h | rfl | h
    · exact (h₁ t ⟨ht.1, h⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact le_max_right _ _
    · exact (h₂ t ⟨h, ht.2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t ∈ tsupport f, |f t| ≤ B := by
    refine hs.isCompact.induction_on (p := fun u => ∃ B : ℝ, ∀ t ∈ u, |f t| ≤ B) ⟨0, by simp⟩
      (fun u v huv ⟨B, hB⟩ => ⟨B, fun t ht => hB t (huv ht)⟩) ?_ ?_
    · rintro u v ⟨B, hB⟩ ⟨B', hB'⟩
      exact ⟨max B B', fun t ht => ht.elim (fun h => (hB t h).trans (le_max_left _ _))
        fun h => (hB' t h).trans (le_max_right _ _)⟩
    · intro x _
      obtain ⟨u, hu, h⟩ := hloc x
      exact ⟨u, mem_nhdsWithin_of_mem_nhds hu, h⟩
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B 0, ⌈r⌉₊, le_max_right _ _, fun t => ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ tsupport f
    · exact (hB t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  · refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    linarith [Nat.le_ceil r]

/-- The sums over `ℤ` in an expansion by bounded maps `f j` that vanish outside bounded intervals
are of size `O(1/p)`: there is a constant `C` such that for every `p ≠ 0` the element
`(1/p) ∑_j ∑_{n ∈ ℤ} f_j(n/p) A ^ (N n + a_j)` of `ℝ[A]/(φ_{2p}(A))`, `N ≠ 0`, has a representation
`∑_{n ≤ p} c_n A ^ n` with all `|c_n|` arbitrarily close to at most `C / p`. -/
theorem exists_sInf_sum_finsum_zpow_le_of_bound {J : Type*} [Fintype J] {N : ℤ} (hN : N ≠ 0)
    (a : J → ℤ) (f : J → ℝ → ℝ)
    (hf : ∀ j, ∃ (B : ℝ) (R : ℕ), 0 ≤ B ∧ (∀ t, |f j t| ≤ B) ∧ ∀ t, (R : ℝ) < |t| → f j t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p ≠ 0 → ∀ u : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ,
      (u : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          (1 / (p : ℝ)) • ∑ j, ∑ᶠ n : ℤ, f j (n / p) •
            ((u ^ (N * n + a j) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
              AdjoinRoot (cyclotomic (2 * p) ℝ))}) ≤ C / p := by
  choose B R hB hfB hfR using hf
  refine ⟨∑ j, (2 * (N.natAbs * R j + (a j).natAbs) + 1 : ℕ) * B j,
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hB j), fun p hp u hu => ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [sInf_iSup_abs_smul, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hpR.le
  refine (sInf_iSup_abs_finset_sum_le _ (exists_repr p hp) _ _).trans ?_
  exact sum_le_sum fun j _ => sInf_finsum_zpow_le p hp u hu hN (a j) (f j) (hB j) (hfB j) (hfR j)

/-- The sums over `ℤ` of an expansion by bounded maps of bounded support are absorbed in the
remainder: if `y p - P(A) - (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` is of `ℓ¹`-norm at most
`C / p` for all even `p ≥ p₀`, then `y p - P(A)` has representations with all coefficients of size
`O(1/p)`. -/
theorem exists_sInf_sub_laurent_le_of_bound (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, ∃ (B : ℝ) (R : ℕ), 0 ≤ B ∧ (∀ t, |f α t| ≤ B) ∧ ∀ t, (R : ℝ) < |t| → f α t = 0)
    (C : ℝ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p) :
    ∃ C' : ℝ, ∀ p : ℕ, max p₀ 1 ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P}) ≤ C' / p := by
  obtain ⟨C', h'⟩ : ∃ C' : ℝ, ∀ p : ℕ, p ≠ 0 →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
            f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C' / p := by
    rcases Nat.eq_zero_or_pos β with rfl | hβ
    · refine ⟨0, fun p _ => ?_⟩
      have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
      rw [Finset.sum_of_isEmpty, smul_zero, zero_div]
      exact sInf_iSup_abs_le_of_forall _ (fun _ => 0) (by simp) le_rfl (by simp)
    · obtain ⟨C', -, h'⟩ := exists_sInf_sum_finsum_zpow_le_of_bound
        (by positivity : (2 * (β : ℤ)) ≠ 0) (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f hf
      exact ⟨C', fun p hp => h' p hp (u p) (hu p)⟩
  refine ⟨C + C', fun p hp hev => ?_⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have h3 := (sInf_iSup_abs_add_le _ (exists_repr p hp0 _) (exists_repr p hp0 _)).trans
    (add_le_add ((sInf_iSup_abs_le_sInf_sum_abs _ (exists_repr p hp0 _)).trans
      (h p (le_of_max_le_left hp) hev)) (h' p hp0))
  rw [sub_add_cancel, ← add_div] at h3
  exact h3

end CyclicExpansion
