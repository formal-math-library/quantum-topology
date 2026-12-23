import Canon.CobordismLurie.CellsSegal
import Canon.HigherCat.NFold

/-!
# The cells of two consecutive dimensions of a complete n-fold Segal space
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

/-- **The cells of a complete n-fold Segal space form a complete 2-fold Segal space.** Let `X`
be a complete n-fold Segal space and `0 < j < n`, and let `Y` be the bisimplicial space with
`Y_{p, q}` the level of `X` with `1` in the first `j - 1` directions, then `p`, then `q`, then
`0`. Then `Y` is a complete 2-fold Segal space. In particular all its rows and all its columns
are Segal spaces, and each column `Y_{p, •}` is a complete Segal space.

Catalogue: qt-thm-w-step-cells-are-complete-segal

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: calaque-scheimbauer-infinity-n-cobordisms p.14 -/
theorem cellsSpace_isCompleteNFoldSegal {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    (hX : IsCompleteNFoldSegal X) (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    IsCompleteNFoldSegal (cellsSpace j X) ∧
      (∀ q : SimplexCategory, IsSegalSpace (bisimplicialRow (cellsSpace j X) q)) ∧
      (∀ p : SimplexCategory, IsSegalSpace (bisimplicialColumn (cellsSpace j X) p)) ∧
      ∀ p : SimplexCategory, IsCompleteSegalSpace (bisimplicialColumn (cellsSpace j X) p) :=
  sorry

end CobordismLurie
