import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.GammaComplete
import Canon.CobordismLurie.RecursiveAdjoints

/-!
# The part with duals in the recursive sense

## Main definitions

* `CobordismLurie.IsDualPartRec i`: the map `i : Cfd ⟶ C` is universal among the symmetric
  monoidal functors into `C` from categories with duals.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace CobordismLurie

open HigherCat

variable {n : ℕ}

/-- The map `i : Cfd ⟶ C` of `Γ`-objects exhibits `Cfd` as the part with duals of `C`: `Cfd` is a
symmetric monoidal complete n-fold Segal space that has duals in the recursive sense, and for
every such `D` composition with `i` is a weak homotopy equivalence from the space of symmetric
monoidal functors `D → Cfd` to the space of those `D → C`.  So every functor from `D` to `C`
factors through `i` up to homotopy, in a way unique up to homotopy.

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: existence and uniqueness of the factorisation is asked on spaces of functors, levels (0, …, 0), and duals are the recursive ones; C is any Γ-object, the source's being a symmetric monoidal (∞,n)-category. -/
def IsDualPartRec {Cfd C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (i : Cfd ⟶ C) : Prop :=
  (∃ h : IsSymmetricMonoidalComplete Cfd, HasDualsRec Cfd h) ∧
    ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hD : IsSymmetricMonoidalComplete D),
      HasDualsRec D hD → IsWeakEquivalence ((funPostcomp D i).app (op (zeroIndex n)))

end CobordismLurie
