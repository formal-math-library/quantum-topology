import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.DualPartRec
import Canon.CobordismLurie.Framed
import Canon.CobordismLurie.FunctorMaps
import Canon.CobordismLurie.RecursiveAdjoints
import Canon.HigherCat.GammaComplete

/-!
# The framed cobordism hypothesis in the terms of the source

The bordism category is a completion of the fibrewise bounded framed bordisms, and duals are
defined by recursion on the dimension of the morphisms.
-/

namespace CobordismLurie

open CategoryTheory Opposite HigherCat

/-- The framed cobordism hypothesis in the terms of the source. Let `n ≥ 1`.  A symmetric
monoidal `(∞, n)`-category `B` can be built from the fibrewise bounded framed bordisms by a map
`k` that is a levelwise weak equivalence followed by completion of each value, and every
symmetric monoidal complete `C` has a part with duals in the recursive sense.  Every `B` so
built is symmetric monoidal complete and has duals in the recursive sense.  For every symmetric
monoidal complete `C` with such duals the functors `B → C` form a complete n-fold Segal space
that is an `∞`-groupoid, and evaluation at the framed point is a weak homotopy equivalence from
its space of objects to that of `C`.  For every symmetric monoidal complete `C`, with duals or
not, composition with any part with duals of `C` is a weak homotopy equivalence of functor
categories out of `B` at every level.

Catalogue: qt-thm-w-lurie-form-framed

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: bordisms are those of Calaque and Scheimbauer, bounded member by member, in place of cut points; the bordism category is any completion of them; targets are small; an ∞-groupoid is an essentially constant complete n-fold Segal space; ∞-groupoids are compared by weak equivalence of spaces of objects. -/
theorem framed_cobordism_hypothesis (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrFibGamma n n ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (i : Cfd ⟶ C), IsDualPartRec i) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrFibGamma n n ⟶ B)
      (hk : IsCompletionOfGamma k),
        (∃ hB : IsSymmetricMonoidalComplete B, HasDualsRec B hB) ∧
        (∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C),
          HasDualsRec C hC →
            IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            IsWeakEquivalence (evalFramedPointAlong k (Or.inl hk) C hC)) ∧
        ∀ (C Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (i : Cfd ⟶ C),
          IsSymmetricMonoidalComplete C → IsDualPartRec i →
            ∀ K, IsWeakEquivalence ((funPostcomp B i).app K) :=
  sorry

end CobordismLurie
