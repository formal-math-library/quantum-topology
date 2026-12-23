import Canon.Lemmas.CyclicExpansion.SumInf
import Canon.Lemmas.CyclicExpansion.Unique

/-!
# The least `ℓ¹`-norm of a representation in `ℝ[A]/(φ_{2p}(A))`

For `y ∈ ℝ[A]/(φ_{2p}(A))` let `‖y‖` be the infimum of `∑_{n ≤ p} |c_n|` over the representations
`y = ∑_{n ≤ p} c_n A ^ n`.  Multiplication by the generator `A` preserves `‖y‖`, and a Laurent
polynomial `P` with integer coefficients is determined by a sequence `y p` with
`y p = P(A) + (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)` in these norms.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- Multiplication by the generator `A` of `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, does not increase the
least `ℓ¹`-norm of a representation `y = ∑_{n ≤ p} c_n A ^ n`. -/
theorem sInf_sum_abs_root_mul_le (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y}) ≤
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y}) := by
  classical
  have hp1 : 1 < p + 1 := by omega
  refine le_sInf_sum_abs _ (exists_repr p hp y) fun c hc => ?_
  let r : Fin (p + 1) → Fin (p + 1) := fun n =>
    if h : (n : ℕ) < p then ⟨n + 1, by omega⟩ else ⟨1, hp1⟩
  let g : Fin (p + 1) → ℝ := fun n => if (n : ℕ) < p then c n else -c n
  have hy : AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y =
      ∑ n ∈ (univ : Finset (Fin (p + 1))),
        g n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ ((r n : Fin (p + 1)) : ℕ) := by
    rw [← hc, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : (n : ℕ) < p
    · simp only [g, r, h, dif_pos, if_pos, mul_smul_comm, pow_succ']
    · have hn : (n : ℕ) = p := by have := n.2; omega
      simp only [g, r, h, dif_neg, if_neg, not_false_eq_true, mul_smul_comm, pow_one, neg_smul]
      rw [hn, ← pow_succ', pow_succ, root_pow_eq_neg_one p hp, neg_one_mul, smul_neg]
  rw [hy]
  refine (sInf_sum_abs_sum_le
    (fun n : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ)) univ g r).trans
    (le_of_eq (sum_congr rfl fun n _ => ?_))
  by_cases h : (n : ℕ) < p
  · simp only [g, h, if_pos]
  · simp only [g, h, if_neg, not_false_eq_true, abs_neg]

/-- Multiplication by a power of the generator `A` of `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, does not
increase the least `ℓ¹`-norm of a representation. -/
theorem sInf_sum_abs_root_pow_mul_le (p : ℕ) (hp : p ≠ 0) (n : ℕ)
    (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ n * y}) ≤
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (sInf_sum_abs_root_mul_le p hp _).trans ih

/-- Multiplication by the generator `A` of `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, preserves the least
`ℓ¹`-norm of a representation `y = ∑_{n ≤ p} c_n A ^ n`. -/
theorem sInf_sum_abs_root_mul (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y}) =
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y}) := by
  refine le_antisymm (sInf_sum_abs_root_mul_le p hp y) ?_
  have h1 : y = (-1 : ℝ) • (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (p - 1) *
      (AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y)) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),
      root_pow_eq_neg_one p hp]
    simp
  conv_lhs => rw [h1]
  rw [sInf_sum_abs_smul, abs_neg, abs_one, one_mul]
  exact sInf_sum_abs_root_pow_mul_le p hp (p - 1) _

/-- The polynomial of a cyclic expansion is determined by the sequence: if
`y p - P(A) - (1/p) ∑_α ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` and
`y p - Q(A) - (1/p) ∑_α ∑_{n ∈ ℤ} g_α(n/p) A ^ (2γn + α)` both have representations
`∑_{n ≤ p} c_n A ^ n` with `∑ |c_n|` arbitrarily close to at most a constant over `p`, along the
even `p`, where the `f_α` and the `g_α` are continuous with compact support, then `P = Q`. -/
theorem laurent_eq_of_sInf_sum_abs_sub_finsum_le
    (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    {P Q : LaurentPolynomial ℤ} (β γ : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (g : Fin (2 * γ) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α))
    (hg : ∀ α, Continuous (g α) ∧ HasCompactSupport (g α)) (C C' : ℝ) (p₀ p₀' : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p)
    (h' : ∀ p : ℕ, p₀' ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) Q
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * γ), ∑ᶠ n : ℤ,
                g α (n / p) • ((u p ^ (2 * γ * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C' / p) :
    P = Q := by
  refine laurent_eq_of_sInf_sub_finsum_le y u hu β γ f g hf hg C C' (max p₀ 1) (max p₀' 1)
    (fun p hp hev => ?_) (fun p hp hev => ?_)
  · have hp0 : p ≠ 0 := by
      have := le_of_max_le_right hp
      omega
    exact (sInf_iSup_abs_le_sInf_sum_abs _ (exists_repr p hp0 _)).trans
      (h p (le_of_max_le_left hp) hev)
  · have hp0 : p ≠ 0 := by
      have := le_of_max_le_right hp
      omega
    exact (sInf_iSup_abs_le_sInf_sum_abs _ (exists_repr p hp0 _)).trans
      (h' p (le_of_max_le_left hp) hev)

end CyclicExpansion
