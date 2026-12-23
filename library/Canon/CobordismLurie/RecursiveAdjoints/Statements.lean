import Canon.CobordismLurie.RecursiveAdjoints
import Canon.HigherCat.Duals

/-!
# The adjoints and duals of the library are the recursive ones

`HigherCat.AdmitsAdjoints` reads the adjoints for `k`-morphisms in the space of all
`k`-morphisms at once, `HigherCat.HasDuals` the duals of objects in the bar construction; both
agree with the definitions by recursion through the categories of morphisms. The spaces of the
categories may lie in any universe.
-/

universe u

namespace CobordismLurie

open CategoryTheory Simplicial HigherCat

/-- **The recursive adjoints and duals.** (1) A complete n-fold Segal space admits adjoints for
`k`-morphisms, `0 < k < n`, in the recursive sense if and only if it does in the sense of
`HigherCat.AdmitsAdjoints`. (2) A symmetric monoidal `(∞, n)`-category, `n ≥ 1`, has duals in
the sense of `HigherCat.HasDuals` if and only if it has them in the sense of the homotopy
category and of the recursion.

Catalogue: qt-thm-w-bridge-adjoints

First proved or stated (we believe): This library.
See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: the categories are complete n-fold Segal spaces, whose spaces lie in one arbitrary universe. -/
theorem adjoints_and_duals_are_recursive :
    (∀ (n k : ℕ) (X : NUpleSimplicialSpace.{u} n) (hX : IsCompleteNFoldSegal X),
        0 < k → k < n → (AdmitsAdjointsRec k X (isNFoldSegal_of_complete hX) ↔ AdmitsAdjoints k X)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
        (hC : IsSymmetricMonoidalComplete C), HasDuals C ↔ HasDualsRec C hC :=
  sorry

end CobordismLurie
