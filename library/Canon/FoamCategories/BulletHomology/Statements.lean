/-
The foam homology of coloured links and coloured Khovanov-Rozansky homology.
-/
import Canon.FoamCategories.BulletHomology
import Canon.FoamCategories.ColouredHomology
import Canon.FoamCategories.FoamComplex
import Mathlib.Analysis.Complex.Basic

/-!
# Foam homology is coloured Khovanov-Rozansky homology

* `FoamCat.dualFoamHomology_equiv_colouredKRHomology`: the homology of the dual of the foam
  complex of a coloured link is Wu's coloured homology up to one shift of each grading.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody

namespace FoamCat

/-- **Queffelec–Rose foam homology is coloured Khovanov–Rozansky homology.**  Let `n ≥ 2` and
work over `ℂ`.  Foamations exist.  For every coloured link diagram there are a stage `s₀` and
integers `a`, `b` such that from that stage on, for every foamation, the foams of `nFoam•` from
the identity web into the dual of the complex of the diagram have in every bidegree `(i, j)` the
homology that coloured Khovanov–Rozansky homology has in `(i - a, j - b)`.

Catalogue: qt-thm-w-queffelecrose-foam-homology-equals-coloured-khov
Convention: the limit over stabilisations is all large stages; the dual lies in the opposite category; `j` is Khovanov–Rozansky's degree, a dot having `2`: as `q^k` lowers degrees it is `Hom(q^{-j} 1, -)`, as `k` itself fails for chiral knots; the `ℤ/2`-grading of matrix factorizations, not in foams, is summed.
First proved or stated (we believe): Queffelec, Rose (2014), The sl_n foam 2-category. -/
theorem dualFoamHomology_equiv_colouredKRHomology (n : ℕ) (hn : 2 ≤ n) :
    (∀ m, 1 ≤ m → ∃ Φ : Pseudofunctor (CategorifiedGl ℂ m) (NFoam ℂ n), IsFoamation n Φ) ∧
      ∀ D : LinkDiagram n, ∃ (s₀ : ℕ) (a b : ℤ), ∀ s, s₀ ≤ s →
        ∀ (Φ : Pseudofunctor (CategorifiedGl ℂ (2 * s)) (NFoam ℂ n)) (hΦ : IsFoamation n Φ)
          (i j : ℤ),
          Nonempty (dualFoamHomology (foamComplex hΦ D) i j ≃ₗ[ℂ]
            colouredKRHomology ℂ D 0 (i - a) (j - b) × colouredKRHomology ℂ D 1 (i - a) (j - b)) :=
  sorry

end FoamCat
