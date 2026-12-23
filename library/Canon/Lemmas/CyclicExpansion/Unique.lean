import Canon.Lemmas.CyclicExpansion.Functional
import Canon.Lemmas.CyclicExpansion.FSum

/-!
# Uniqueness of the polynomial of a cyclic expansion

Let `y p ∈ ℝ[A]/(φ_{2p}(A))` be a sequence.  If, for all large even `p`, the element
`y p - P(A) - (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` has a representation `∑_{n ≤ p} c_n A ^ n`
with all coefficients of size `O(1/p)`, then so has `y p - P(A)`, and the Laurent polynomial `P`
with integer coefficients is determined by the sequence.  The bounds are stated for the least
sup-norm of a representation, `sInf ((fun c => ⨆ n, |c n|) '' {c | ∑ n, c n • A ^ n = y})`.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- The least sup-norm of a representation is subadditive for differences. -/
theorem sInf_iSup_abs_sub_le {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] (v : ι → M)
    {y z : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y) (hz : ∃ c : ι → ℝ, ∑ i, c i • v i = z) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y - z}) ≤
      sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) +
        sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = z}) := by
  have hneg := sInf_iSup_abs_smul v (-1) z
  rw [neg_one_smul, abs_neg, abs_one, one_mul] at hneg
  have hz' : ∃ c : ι → ℝ, ∑ i, c i • v i = -z := by
    obtain ⟨c, hc⟩ := hz
    exact ⟨-c, by simp [hc]⟩
  have h := sInf_iSup_abs_add_le v hy hz'
  rw [hneg, ← sub_eq_add_neg] at h
  exact h

/-- The sums over `ℤ` of a cyclic expansion are absorbed in the remainder: if
`y p - P(A) - (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` is of size at most `C / p` for all even
`p ≥ p₀`, where the `f_α` are continuous with compact support, then `y p - P(A)` is of size at
most `C' / p` for all even `p ≥ max p₀ 1`, for some constant `C'`. -/
theorem exists_sInf_sub_laurent_le (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α)) (C : ℝ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p) :
    ∃ C' : ℝ, ∀ p : ℕ, max p₀ 1 ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P}) ≤ C' / p := by
  obtain ⟨C', -, h'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p : ℕ, p ≠ 0 →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
            f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C' / p := by
    rcases Nat.eq_zero_or_pos β with rfl | hβ
    · refine ⟨0, le_rfl, fun p _ => ?_⟩
      have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
      rw [Finset.sum_of_isEmpty, smul_zero, zero_div]
      exact sInf_iSup_abs_le_of_forall _ (fun _ => 0) (by simp) le_rfl (by simp)
    · have hN : (2 * (β : ℤ)) ≠ 0 := by positivity
      obtain ⟨C', hC', h'⟩ := exists_sInf_sum_finsum_zpow_le hN
        (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f hf
      exact ⟨C', hC', fun p hp => h' p hp (u p) (hu p)⟩
  refine ⟨C + C', fun p hp hev => ?_⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have h3 := (sInf_iSup_abs_add_le _ (exists_repr p hp0 _) (exists_repr p hp0 _)).trans
    (add_le_add (h p (le_of_max_le_left hp) hev) (h' p hp0))
  rw [sub_add_cancel, ← add_div] at h3
  exact h3

/-- If `y p - P(A)` and `y p - Q(A)` are both of size `O(1/p)` along the even `p`, for Laurent
polynomials `P` and `Q` with integer coefficients, then `P = Q`. -/
theorem laurent_eq_of_sInf_sub_le (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    {P Q : LaurentPolynomial ℤ} (C C' : ℝ) (p₀ p₀' : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P}) ≤ C / p)
    (h' : ∀ p : ℕ, p₀' ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) Q}) ≤ C' / p) :
    P = Q := by
  rw [← sub_eq_zero]
  refine laurent_eq_zero_of_sInf_le (P - Q) (C' + C) (max p₀ p₀' + 1) fun k hk => ?_
  have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hev : Even (2 ^ k) := (Nat.even_pow' (by omega)).mpr even_two
  have h1 := h (2 ^ k) (by have := le_max_left p₀ p₀'; omega) hev
  have h2 := h' (2 ^ k) (by have := le_max_right p₀ p₀'; omega) hev
  refine ⟨u (2 ^ k), hu _, ?_⟩
  have h3 := (sInf_iSup_abs_sub_le _ (exists_repr (2 ^ k) (by positivity) _)
    (exists_repr (2 ^ k) (by positivity) _)).trans (add_le_add h2 h1)
  rw [sub_sub_sub_cancel_left, ← map_sub, ← add_div] at h3
  have hcast : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
  rw [hcast] at h3
  exact h3

/-- The polynomial of a cyclic expansion is determined by the sequence: if
`y p - P(A) - (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` and
`y p - Q(A) - (1/p) ∑_α ∑_{n ∈ ℤ} g_α(n/p) A ^ (2γn + α)` are both of size `O(1/p)` along the even
`p`, where the `f_α` and the `g_α` are continuous with compact support, then `P = Q`. -/
theorem laurent_eq_of_sInf_sub_finsum_le (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    {P Q : LaurentPolynomial ℤ} (β γ : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (g : Fin (2 * γ) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α))
    (hg : ∀ α, Continuous (g α) ∧ HasCompactSupport (g α)) (C C' : ℝ) (p₀ p₀' : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p)
    (h' : ∀ p : ℕ, p₀' ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) Q
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * γ), ∑ᶠ n : ℤ,
                g α (n / p) • ((u p ^ (2 * γ * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C' / p) :
    P = Q := by
  obtain ⟨D, hD⟩ := exists_sInf_sub_laurent_le y u hu P β f hf C p₀ h
  obtain ⟨D', hD'⟩ := exists_sInf_sub_laurent_le y u hu Q γ g hg C' p₀' h'
  exact laurent_eq_of_sInf_sub_le y u hu D D' _ _ hD hD'

end CyclicExpansion
