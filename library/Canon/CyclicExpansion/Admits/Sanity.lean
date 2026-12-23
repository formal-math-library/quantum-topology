/-
Tests for sequences that admit a cyclic expansion.
-/
import Canon.CyclicExpansion.Admits
import Canon.CyclicExpansion.Sanity

/-!
# Tests for `AdmitsCyclicExpansion`

* The notion agrees with `HasCyclicExpansion`, where the bound is asked at the large even `p`
  only (`admitsCyclicExpansion_iff_hasCyclicExpansion`).
* The formula of the expansion with zero remainder, and the case without sums over `ℤ`.
* Examples: the sequences `1`, `A`, `-A ^ 2 - A ^ (-2)`, `1/p` and a sequence whose expansion
  is a sum over `ℤ`; non-examples: the sequence `p`, and the same sequence at the even `p` only.
* The polynomial of the expansion is determined by the sequence, the values at odd `p` are free,
  the evaluations at the roots of unity are bounded and tend to the values of the polynomial.
-/

namespace CyclicExpansion

open Polynomial

section AdmitsCyclicExpansion

/-- Link with `HasCyclicExpansion`, in which the bound is asked at the large even `p` only: the
two notions agree, the norms at the finitely many other even `p` being finite. -/
theorem admitsCyclicExpansion_iff_hasCyclicExpansion
    (t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)) :
    AdmitsCyclicExpansion t ↔ HasCyclicExpansion t := by
  constructor
  · rintro ⟨P, β, f, K, hf, h⟩
    exact ⟨P, β, f, K, 0, hf, fun p _ hev => h p hev⟩
  · rintro ⟨P, hP⟩
    obtain ⟨β, f, C, hf, h⟩ := (hasCyclicExpansionWith_iff_forall_even t P).1 hP
    exact ⟨P, β, f, C, hf, h⟩

/-- The expansion with zero remainder: a sequence with
`t p = P(A) + (1/p) ∑_α ∑_n A ^ (2βn + α) f_α(n/p)` at every even `p` admits a cyclic
expansion. -/
theorem admitsCyclicExpansion_of_eq (t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (hf : ∀ α, f α ∈ classC)
    (h : ∀ p : ℕ, Even p → toReal p (t p) =
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P +
        (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
          f α (n / p) • ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)) :
    AdmitsCyclicExpansion t := by
  refine ⟨P, β, f, 0, hf, fun p hev => ?_⟩
  rw [h p hev, add_sub_cancel_left]
  unfold cyclicSum
  rw [sub_self, coeffNorm_zero, zero_div]

/-- The case without sums over `ℤ`: a sequence within `K / p` of the values `P(A)` of a Laurent
polynomial, at every even `p`, admits a cyclic expansion. -/
theorem admitsCyclicExpansion_of_coeffNorm_le (t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) (K : ℝ)
    (h : ∀ p : ℕ, Even p →
      coeffNorm p (toReal p (t p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)
        ≤ K / p) :
    AdmitsCyclicExpansion t := by
  refine ⟨P, 0, fun α => α.elim0, K, fun α => α.elim0, fun p hev => ?_⟩
  rw [cyclicSum_zero, sub_zero]
  exact h p hev

/-- Example: the constant sequence `1` admits a cyclic expansion. -/
theorem admitsCyclicExpansion_one : AdmitsCyclicExpansion (fun _ => 1) :=
  admitsCyclicExpansion_of_coeffNorm_le _ 1 0 fun p _ => by
    rw [map_one, map_one, sub_self, coeffNorm_zero, zero_div]

/-- Example: the sequence `A ∈ ℚ[A]/(φ_{2p}(A))` admits a cyclic expansion. -/
theorem admitsCyclicExpansion_root :
    AdmitsCyclicExpansion (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ)) :=
  (admitsCyclicExpansion_iff_hasCyclicExpansion _).2 hasCyclicExpansion_root

/-- Example: the sequence `-A ^ 2 - A ^ (-2)`, the value of a trivial loop, written with
`A ^ (-2) = A ^ (2p - 2)`, admits a cyclic expansion. -/
theorem admitsCyclicExpansion_loop :
    AdmitsCyclicExpansion (fun p => -(AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ 2 +
      AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 2))) :=
  (admitsCyclicExpansion_iff_hasCyclicExpansion _).2 hasCyclicExpansion_loop

/-- Example of the rate: the sequence `1/p` admits a cyclic expansion. -/
theorem admitsCyclicExpansion_inv_natCast :
    AdmitsCyclicExpansion (fun p => AdjoinRoot.of (cyclotomic (2 * p) ℚ) (1 / (p : ℚ))) :=
  (admitsCyclicExpansion_iff_hasCyclicExpansion _).2 hasCyclicExpansion_inv_natCast

/-- Example with sums over `ℤ`: the sequence `(1/p) ∑_{|n| ≤ p} h(n/p) A ^ (2n)`, for the narrow
hat map `h(t) = max 0 (1 - |8t|)`, admits a cyclic expansion, although it is within `O(1/p)` of
the values `P(A)` of no Laurent polynomial `P`. -/
theorem admitsCyclicExpansion_hatSeq : AdmitsCyclicExpansion hatSeq :=
  (admitsCyclicExpansion_iff_hasCyclicExpansion _).2 hasCyclicExpansion_hatSeq

/-- Non-example: the sequence `p ∈ ℚ[A]/(φ_{2p}(A))` admits no cyclic expansion: its evaluations
at the roots of unity are unbounded. -/
theorem not_admitsCyclicExpansion_natCast :
    ¬ AdmitsCyclicExpansion (fun p => (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) := fun h =>
  not_hasCyclicExpansion_natCast ((admitsCyclicExpansion_iff_hasCyclicExpansion _).1 h)

/-- Non-example: the values at the even `p` are what counts: the sequence equal to `p` at even
`p` and to `1` at odd `p` admits no cyclic expansion. -/
theorem not_admitsCyclicExpansion_ite_natCast :
    ¬ AdmitsCyclicExpansion
      (fun p => if Even p then (p : AdjoinRoot (cyclotomic (2 * p) ℚ)) else 1) := fun h =>
  not_hasCyclicExpansion_ite_natCast ((admitsCyclicExpansion_iff_hasCyclicExpansion _).1 h)

/-- The values at odd `p` are free: sequences that agree at every even `p` admit a cyclic
expansion together. -/
theorem admitsCyclicExpansion_congr {t t' : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : ∀ p : ℕ, Even p → t p = t' p) : AdmitsCyclicExpansion t ↔ AdmitsCyclicExpansion t' := by
  have key : ∀ t t' : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
      (∀ p : ℕ, Even p → t p = t' p) → AdmitsCyclicExpansion t → AdmitsCyclicExpansion t' := by
    rintro t t' h ⟨P, β, f, K, hf, hb⟩
    exact ⟨P, β, f, K, hf, fun p hev => h p hev ▸ hb p hev⟩
  exact ⟨key t t' h, key t' t fun p hev => (h p hev).symm⟩

/-- Example: the sequence equal to `1` at even `p` and to `p` at odd `p` admits a cyclic
expansion. -/
theorem admitsCyclicExpansion_ite :
    AdmitsCyclicExpansion
      (fun p => if Even p then 1 else (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) :=
  (admitsCyclicExpansion_congr fun p hev => by rw [if_pos hev]).2 admitsCyclicExpansion_one

/-- The polynomial of the expansion is determined by the sequence: two expansions of one
sequence, whatever their integers `β`, maps `f_α` and constants, have the same polynomial. -/
theorem eq_of_forall_coeffNorm_le (t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    {P Q : LaurentPolynomial ℤ} {β γ : ℕ} {f : Fin (2 * β) → ℝ → ℝ} {g : Fin (2 * γ) → ℝ → ℝ}
    {K K' : ℝ} (hf : ∀ α, f α ∈ classC) (hg : ∀ α, g α ∈ classC)
    (h : ∀ p : ℕ, Even p →
      coeffNorm p (toReal p (t p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P
        - cyclicSum p β f) ≤ K / p)
    (h' : ∀ p : ℕ, Even p →
      coeffNorm p (toReal p (t p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q
        - cyclicSum p γ g) ≤ K' / p) :
    P = Q :=
  HasCyclicExpansionWith.unique (x := t) ⟨β, f, K, 0, hf, fun p _ hev => h p hev⟩
    ⟨γ, g, K', 0, hg, fun p _ hev => h' p hev⟩

/-- A sequence that admits a cyclic expansion is bounded at the roots of unity: there is a
constant `B` with `‖φ (t p)‖ ≤ B` for every large even `p` and every evaluation `φ` at a primitive
`2p`-th root of unity. -/
theorem AdmitsCyclicExpansion.exists_norm_algHom_le
    {t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : AdmitsCyclicExpansion t) :
    ∃ (B : ℝ) (p₀ : ℕ), ∀ p : ℕ, p₀ ≤ p → Even p →
      ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ, ‖φ (toReal p (t p))‖ ≤ B :=
  ((admitsCyclicExpansion_iff_hasCyclicExpansion t).1 h).exists_norm_algHom_le

/-- The use of a cyclic expansion (Theorem 1.1 of Marché and Santharoubane): if `t` admits a
cyclic expansion, there are a Laurent polynomial `P` and a finite set `Ω` such that, for every
`u` of modulus one outside `Ω`, the evaluations of `t p` at the primitive `2p`-th roots of unity
`φ(A)` tend to `P(u)` as `p` tends to infinity along the even integers and `φ(A)` tends to `u`. -/
theorem AdmitsCyclicExpansion.exists_forall_norm_algHom_sub_lt
    {t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : AdmitsCyclicExpansion t) :
    ∃ (P : LaurentPolynomial ℤ) (Ω : Finset ℂ), ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 → (u : ℂ) ∉ Ω →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
        ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
          ‖φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) - u‖ < δ →
            ‖φ (toReal p (t p)) - LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P‖ < ε := by
  obtain ⟨P, β, f, K, hf, hb⟩ := h
  exact ⟨P, HasCyclicExpansionWith.exists_forall_norm_algHom_sub_lt (x := t)
    ⟨β, f, K, 0, hf, fun p _ hev => hb p hev⟩⟩

end AdmitsCyclicExpansion

end CyclicExpansion
