/-
The annular grading filters the Khovanov complex: statement.
-/
import Canon.Khovanov.AnnularComplex

/-!
# The annular filtration of the Khovanov complex

For every code of a diagram on the annulus the Khovanov differential does not raise the annular
grading, so the filtration by this grading is one by subcomplexes.
-/

namespace KhovanovB

/-- **The annular grading filters the Khovanov complex.**  Let `A` be a diagram on the annulus,
with the puncture `X`, and let `σ` be any sign assignment on its cube of resolutions.  The
differential `d` of the Khovanov complex over `ℤ` with the signs `σ` squares to zero and maps the
span `F p` of the generators of annular grading at most `p` into itself, for every `p`; the `F p`
increase, exhaust the chains and are bounded.

Catalogue: qt-thm-w-the-annular-grading-filters-the-khovanov-complex

First proved or stated (we believe): Asaeda, Przytycki, Sikora (2004), Categorification of the Kauffman bracket skein module of I-bundles over surfaces; Roberts (2013), On knot Floer homology in double branched covers.
See more: glw-annular-khovanov-homology p.8

Convention: the annular grading counts ±1 on essential circles, as the catalogued text fixes it; A ranges over all codes of annular diagrams, so in particular over the diagrams of every link in the thickened annulus; bounded means that the filtration is zero far down and everything far up. -/
theorem signedDifferential_mem_annularFiltration (A : Diagram.AnnularPD)
    (σ : (Fin A.toPD.numCrossings → Bool) → Fin A.toPD.numCrossings → ℤ) (hσ : IsSignAssignment A.toPD σ) :
    signedDifferential ℤ A.toPD σ ∘ₗ signedDifferential ℤ A.toPD σ = 0 ∧
      (∀ (p : ℤ), ∀ f ∈ annularFiltration ℤ A p,
        signedDifferential ℤ A.toPD σ f ∈ annularFiltration ℤ A p) ∧
      Monotone (annularFiltration ℤ A) ∧
      (⨆ p, annularFiltration ℤ A p) = ⊤ ∧
      ∃ a b : ℤ, (∀ p < a, annularFiltration ℤ A p = ⊥) ∧
        ∀ p, b ≤ p → annularFiltration ℤ A p = ⊤ :=
  sorry

end KhovanovB
