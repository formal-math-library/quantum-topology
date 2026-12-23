/-
The polynomial of a banded link and cyclic expansions of its traces.
-/
import Canon.CyclicExpansion.LinkPolynomial
import Canon.Lemmas.CyclicExpansion.SumNorm

/-!
# Cyclic expansions of the traces of a banded link

A cyclic expansion of the traces of a banded link gives its polynomial, and sequences that agree
at the levels `p = 2r ≥ 6` have the same polynomial.

## Main results

* `CyclicExpansion.HasCyclicExpansionWith.isLinkPolynomial`: expansions give the polynomial.
* `CyclicExpansion.HasCyclicExpansionWith.eq_of_forall_eq`: the polynomial is unique.
-/

open scoped Manifold ContDiff

namespace CyclicExpansion

open Polynomial

/-- Two sequences with the same terms at the levels `p = 2r ≥ 6` have the same polynomial. -/
theorem HasCyclicExpansionWith.eq_of_forall_eq
    {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P Q : LaurentPolynomial ℤ}
    (hP : HasCyclicExpansionWith x P) (hQ : HasCyclicExpansionWith y Q)
    (hxy : ∀ r : ℕ, 3 ≤ r → x (2 * r) = y (2 * r)) : P = Q := by
  obtain ⟨β, f, C, p₀, hf, hb⟩ := hP
  obtain ⟨γ, g, C', p₁, hg, hb'⟩ := hQ
  refine laurent_eq_of_sInf_sum_abs_sub_finsum_le (fun p => toReal p (y p)) rootUnit
    (fun _ => rfl) β γ f g (fun α => ⟨(hf α).1, (hf α).2.1⟩) (fun α => ⟨(hg α).1, (hg α).2.1⟩)
    C C' (max p₀ 6) p₁ (fun p hp hev => ?_) hb'
  obtain ⟨r, rfl⟩ := even_iff_exists_two_mul.mp hev
  rw [← hxy r (by have := le_of_max_le_right hp; omega)]
  exact hb _ (le_of_max_le_left hp) hev

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k : ℕ} {K : Knot.Link (𝓡 3) M k}

/-- The polynomial of a cyclic expansion of traces of a banded link is a polynomial of the banded
link. -/
theorem HasCyclicExpansionWith.isLinkPolynomial {o : Manifold.Orientation (𝓡 3) M}
    {TK : Knot.Tube K} {c : Fin k → ℕ} {tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P : LaurentPolynomial ℤ} (h : HasCyclicExpansionWith tr P)
    (htr : ∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) :
    IsLinkPolynomial o TK c P :=
  ⟨tr, htr, h⟩

end CyclicExpansion
