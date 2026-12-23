import Canon.FurtherNotions.FullyDualizable

/-!
# Fully dualizable objects form the essential image of the universal part with duals

The comparison of two notions of full dualizability in a symmetric monoidal (∞,n)-category: objects
that come from categories with duals, and objects in the essential image of the universal part with
duals, which exists.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject

namespace ComparisonTheorems.FullyDualizable

/-- Let `C` be an ∞-category with an equivalence `e` from a localisation of the category of complete
n-fold Segal spaces, of any universe, at the levelwise weak equivalences.  Let `D` be a symmetric
monoidal (∞,n)-category formed in `C`, that is, a special `Γ`-object.

* `D` has a universal part with duals: there is a symmetric monoidal functor to `D` from a symmetric
  monoidal complete n-fold Segal space with duals through which every such functor factors, and the
  factorisation is unique up to homotopy.
* An object of `D` is fully dualizable in the sense of
  `HigherCat.SymmMonoidalObject.fullyDualizableSpace` if and only if it is fully dualizable in the
  sense of Lurie, that is, it lies in the essential image of the universal part with duals.

Catalogue: qt-thm-w-std-bridge2-1-29-fully-dualizable-space -/
theorem nonempty_universalPart_and_mem_fullyDualizableSpace_iff {n : ℕ}
    (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
    {C : SSet.{u + 1}} (e : CSS.obj ⟶ C) (he : InfinityCat.IsEquivalence e)
    (D : SymmMonoidalObject C) :
    Nonempty (UniversalPart (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D) ∧
      ∀ v : (objectSpace (CSS.loc ≫ e) D) _⦋0⦌,
        v ∈ (fullyDualizableSpace (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D).obj (op ⦋0⦌) ↔
          IsFullyDualizable (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D v :=
  sorry

end ComparisonTheorems.FullyDualizable
