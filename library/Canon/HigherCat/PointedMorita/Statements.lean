import Canon.HigherCat.GammaComplete
import Canon.HigherCat.KDualizable
import Canon.HigherCat.KDualizableObject
import Canon.HigherCat.PointedMorita

/-!
# Dualizability of the pointed Morita category

The pointed Morita category of algebras with `n ≥ 1` compatible multiplications in a symmetric
monoidal higher category with geometric realizations is a symmetric monoidal higher category
in which every object has a dual and every morphism of degree less than `n` has adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

/-- Let `n ≥ 1` and let `S` be a symmetric monoidal `(∞, 1 + m)`-category: a symmetric
monoidal complete `(1 + m)`-fold Segal space.  For `m = 0` this includes the symmetric monoidal
`(∞, 0)`-categories, as the ones all of whose morphisms are invertible; the top morphisms of
the Morita category are then invertible too.  Suppose that `S` is compatible with the
colimits indexed by the nerve of the opposite of the simplex category: simplicial objects of
`S` have geometric realizations, and the tensor product preserves these in each of its
variables.  Then `S` has a pointed Morita category `Alg` of algebras with `n` compatible
multiplications.  Its objects are these algebras, its morphisms of degree at most `n` are the
iterated bimodules with a pointing, a map from the unit object, and its higher morphisms are
those of `S` that are compatible with the actions and the pointings.  Every such `Alg` is a
symmetric monoidal `(∞, n + 1 + m)`-category, a symmetric monoidal complete
`(n + 1 + m)`-fold Segal space, and it is `n`-dualizable: every object has a dual and, for
`0 < k < n`, every `k`-morphism has a left and a right adjoint.  In particular every algebra
with `n` compatible multiplications in `S`, an object of `Alg`, is an `n`-dualizable object
of `Alg`.

Catalogue: qt-thm-pointed-higher-morita-category-of-en-algebras-is-fully-n-dua

Convention: an (∞, m)-category is a complete (1 + m)-fold Segal space (its m is our 1 + m); an (∞, 0)-category is thus included at m = 0, as one whose morphisms are invertible; realizations in a higher category are colimits also among the higher cells; Morita categories are Haugseng's, of pointed objects.
First proved or stated (we believe): Scheimbauer (2014), Factorization homology as a fully extended topological field theory [objects]; Johnson-Freyd, Scheimbauer (2017), (Op)lax natural transformations, twisted quantum field theories, and the "even higher" Morita categories [construction for higher coefficients]; Gwilliam, Scheimbauer (2018), Duals and adjoints in higher Morita categories [full n-dualizability, factorization-algebra model]. -/
theorem isKDualizable_of_isPointedMoritaGamma (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (hS : IsSymmetricMonoidalComplete S)
    (hK : IsCompatibleWithColimitsGamma (nerve (DeltaCat.{u} 1)ᵒᵖ) S) :
    (∃ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg) ∧
      ∀ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg →
        IsSymmetricMonoidalComplete Alg ∧ IsKDualizable n Alg ∧
          ∀ x : (Alg.obj (1 : ℕ)).Obj, IsKDualizableObject n Alg x :=
  sorry

end HigherCat
