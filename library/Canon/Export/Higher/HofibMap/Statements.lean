import Canon.Export.Higher.HomotopyFibreProductMaps
import Canon.HigherCat.WeakEquivalence

/-!
# Invariance of homotopy fibre products
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- A map `(a, b, c)` between two cospans of Kan complexes induces exactly one map of their
homotopy fibre products.  When `a`, `b` and `c` are weak homotopy equivalences, so is that map.

Catalogue: qt-thm-w-export-isweakequivalence-hofibmap -/
theorem isWeakEquivalence_hoPullbackMap {X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex Z'] (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z') (a : X ⟶ X')
    (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (∃! F : HigherCat.hoPullback f g ⟶ HigherCat.hoPullback f' g',
        IsInducedMap f g f' g' a b c F) ∧
      (HigherCat.IsWeakEquivalence a → HigherCat.IsWeakEquivalence b →
        HigherCat.IsWeakEquivalence c →
        ∀ F : HigherCat.hoPullback f g ⟶ HigherCat.hoPullback f' g',
          IsInducedMap f g f' g' a b c F → HigherCat.IsWeakEquivalence F) :=
  sorry

end Export
