/-
The polynomial of a cyclic expansion with the largest coefficient as norm.
-/
import Canon.CyclicExpansion
import Canon.Lemmas.CyclicExpansion.SumNorm

/-!
# The largest coefficient of the remainder

The remainder of a cyclic expansion is measured by the sum of its coefficients.  If one asks only
that each coefficient is small, more expansions exist, but the polynomial is the same.

## Main result

* `CyclicExpansion.eq_iff_exists_forall_abs_le`
-/

open Polynomial

namespace CyclicExpansion

/-- An element of small norm has small coefficients. -/
theorem exists_forall_abs_le_of_coeffNorm_le {p : ℕ} (hp : p ≠ 0)
    {y : AdjoinRoot (cyclotomic (2 * p) ℝ)} {b ε : ℝ} (hy : coeffNorm p y ≤ b) (hε : 0 < ε) :
    ∃ e : Fin (p + 1) → ℝ, ∑ i, e i • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ) = y ∧
      ∀ i, |e i| ≤ b + ε := by
  obtain ⟨e, he, hlt⟩ := exists_repr_sum_abs_lt _ (exists_repr p hp y) hε
  exact ⟨e, he, fun i => (Finset.single_le_sum (fun j _ => abs_nonneg (e j))
    (Finset.mem_univ i)).trans (hlt.le.trans (add_le_add_left hy ε))⟩

/-- **The norm given by the largest coefficient leads to the same polynomial.**  Let the sequence
`x` have a cyclic expansion with the polynomial `P`, its remainder being of size `O(1/p)` in the
norm `coeffNorm`.  Then `P` is also the only polynomial `Q` for which there is an expansion whose
remainder has a representation `∑ e_i A ^ i` with all coefficients `e_i` of size `O(1/p)`. -/
theorem eq_iff_exists_forall_abs_le {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P : LaurentPolynomial ℤ} {β : ℕ} {f : Fin (2 * β) → ℝ → ℝ} {C : ℝ} {p₀ : ℕ}
    (hf : ∀ α, f α ∈ classC) (h : ∀ p, p₀ ≤ p → Even p → coeffNorm p (toReal p (x p) -
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P - cyclicSum p β f) ≤ C / p)
    (Q : LaurentPolynomial ℤ) :
    Q = P ↔ ∃ (γ : ℕ) (g : Fin (2 * γ) → ℝ → ℝ) (D : ℝ) (q₀ : ℕ), (∀ α, g α ∈ classC) ∧
      ∀ p, q₀ ≤ p → Even p → ∃ e : Fin (p + 1) → ℝ,
        ∑ i, e i • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ) = toReal p (x p) -
          LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q - cyclicSum p γ g ∧
        ∀ i, |e i| ≤ D / p := by
  constructor
  · rintro rfl
    refine ⟨β, f, C + 1, p₀ + 1, hf, fun p hp hp' => ?_⟩
    have h0 : 0 < p := by omega
    rw [add_div]
    exact exists_forall_abs_le_of_coeffNorm_le h0.ne' (h p (by omega) hp') (by positivity)
  · rintro ⟨γ, g, D, q₀, hg, hD⟩
    refine laurent_eq_of_sInf_sub_finsum_le (fun p => toReal p (x p)) rootUnit (fun _ => rfl) γ β
      g f (fun α => ⟨(hg α).1, (hg α).2.1⟩) (fun α => ⟨(hf α).1, (hf α).2.1⟩) |D| C q₀ (p₀ + 1)
        (fun p hp hp' => ?_) fun p hp hp' => ?_
    · obtain ⟨e, he, he'⟩ := hD p hp hp'
      exact sInf_iSup_abs_le_of_forall _ e he (by positivity) fun i =>
        (he' i).trans (div_le_div_of_nonneg_right (le_abs_self D) p.cast_nonneg)
    · exact (sInf_iSup_abs_le_sInf_sum_abs _ (exists_repr p (by omega) _)).trans
        (h p (by omega) hp')

end CyclicExpansion

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
