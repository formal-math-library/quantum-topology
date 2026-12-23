import Canon.CobordismLurie.ComponentInclusion
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# The universal part with duals

Every symmetric monoidal `(∞, n)`-category `C` has a part with duals through which all symmetric
monoidal functors into `C` from categories with duals factor, in a way unique up to a contractible
space of choices, and its objects are the fully dualizable objects of `C`.
-/

namespace CobordismLurie

open CategoryTheory Simplicial Opposite HigherCat

/-- **The universal part with duals.** Let `n ≥ 1` and let `C` be a symmetric monoidal
`(∞, n)`-category. There are a symmetric monoidal `(∞, n)`-category `Cfd` and a map
`i : Cfd ⟶ C` of `Γ`-objects such that: (1) `Cfd` has duals; (2) for every symmetric monoidal
`(∞, n)`-category `D` with duals, composition with `i` is a weak homotopy equivalence from the
space of symmetric monoidal functors `D → Cfd` to that of the functors `D → C`; (3) `i` is an
inclusion of path components at every level of every value, and an object of `C` is equivalent to
one in the image of `i` exactly when it is fully dualizable, that is, equivalent to the image of
an object under some map into `C` from a symmetric monoidal n-fold Segal space with duals.

Catalogue: qt-thm-w-bridge-dualizable-part

First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories.
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: symmetric monoidal (∞,n)-categories are small symmetric monoidal complete n-fold Segal spaces; existence and uniqueness of the factorisation are read as a weak equivalence of spaces of functors. -/
theorem exists_universal_part_with_duals (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op fun _ => ⦋0⦌))) ∧
      (∀ m K, IsPathComponentInclusion ((i.app m).app K)) ∧
      ∀ x : (C.obj (1 : ℕ)).Obj,
        (∃ d : (Cfd.obj (1 : ℕ)).Obj,
            IsEquivalentObj (C.obj (1 : ℕ))
              (((i.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) d) x) ↔
          IsFullyDualizable C x :=
  sorry

end CobordismLurie
