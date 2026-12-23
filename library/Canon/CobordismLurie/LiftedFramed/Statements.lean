import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.DualPartRec
import Canon.CobordismLurie.FunctorMaps
import Canon.CobordismLurie.LiftedFramed
import Canon.CobordismLurie.RecursiveAdjoints
import Canon.HigherCat.GammaComplete

/-!
# The framed cobordism hypothesis in the terms of the source, for targets of any size

The bordism category is a completion of the lifted fibrewise bounded framed bordisms, duals are
defined by recursion on the dimension of the morphisms, and targets lie in any universe.
-/

universe w

namespace CobordismLurie

open CategoryTheory Opposite HigherCat

/-- The framed cobordism hypothesis in the terms of the source, for targets in any universe `w`.
Let `n ≥ 1`, and lift the fibrewise bounded framed bordisms to the universe `w`.  A symmetric
monoidal `(∞, n)`-category `B` can be built from them by a map `k` that is a levelwise weak
equivalence followed by completion of each value, and every symmetric monoidal complete `C` in
that universe has a part with duals in the recursive sense, universal against all such categories
with duals in the same universe.  Every `B` so built is symmetric monoidal complete and has duals
in the recursive sense.  For every symmetric monoidal complete `C` with such duals the functors
`B → C` form a complete n-fold Segal space that is an `∞`-groupoid, and evaluation at the framed
point is a weak homotopy equivalence from its space of objects to that of `C`.  For every
symmetric monoidal complete `C`, with duals or not, composition with any part with duals of `C` is
a weak homotopy equivalence of functor categories out of `B` at every level.

Catalogue: qt-thm-w-lurie-final-framed

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: bordisms are those of Calaque and Scheimbauer, bounded member by member, in place of cut points, lifted to the universe of the targets; the bordism category is any completion of them; an ∞-groupoid is an essentially constant complete n-fold Segal space, compared by weak equivalence of object spaces. -/
theorem framed_cobordism_hypothesis_any_universe (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
      ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (i : Cfd ⟶ C), IsDualPartRec i) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B) (hk : IsCompletionOfGamma k),
        (∃ hB : IsSymmetricMonoidalComplete B, HasDualsRec B hB) ∧
        (∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C),
          HasDualsRec C hC →
            IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            IsWeakEquivalence (liftedEvalFramedPointAlong k hk C)) ∧
        ∀ (C Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (i : Cfd ⟶ C),
          IsSymmetricMonoidalComplete C → IsDualPartRec i →
            ∀ K, IsWeakEquivalence ((funPostcomp B i).app K) :=
  sorry

end CobordismLurie
