import Canon.Export.Higher.HomotopyFibreProductMaps
import Canon.HigherCat.HomotopyPullback
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Strict pullbacks along Kan fibrations
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- For a Kan fibration `p : E ⟶ B`, that is a map with the right lifting property against the
horn inclusions, any map `g : Y ⟶ B` and a pullback `W` of `p` along `g` with
projections `a`, `c`, the square has a unique comparison map by constant paths into the
path-space homotopy fibre product of `p` and `g`; it is a weak homotopy equivalence, and the
pullback square is a homotopy pullback square.

Catalogue: qt-thm-w-export-isweakequivalence-pullback-lift -/
theorem isWeakEquivalence_pullbackLift {W E Y B : SSet.{u}} {a : W ⟶ E} {c : W ⟶ Y}
    {p : E ⟶ B} {g : Y ⟶ B} (hf : SSet.modelCategoryQuillen.J.rlp p) (sq : IsPullback a c p g) :
    (∃! φ : W ⟶ HigherCat.hoPullback p g, IsComparisonMap a c p g φ) ∧
      (∀ φ : W ⟶ HigherCat.hoPullback p g, IsComparisonMap a c p g φ →
        HigherCat.IsWeakEquivalence φ) ∧
      HigherCat.IsHomotopyPullback a c p g :=
  sorry

end Export
