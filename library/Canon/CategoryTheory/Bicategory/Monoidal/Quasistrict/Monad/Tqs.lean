import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad
import Canon.CategoryTheory.Monad.Monadic
import Canon.CategoryTheory.Globular.Computad

universe w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- A monad `T_qs` on 2-globular sets whose algebras are the small quasistrict symmetric monoidal
2-categories and whose maps of algebras are the strict symmetric monoidal homomorphisms. It is
finitary; each such 2-category has a `T_qs`-algebra structure on its underlying globular set;
every `T_qs`-algebra is isomorphic to one of these; and a globular map is a map of algebras exactly
when it is the cell map of a strict symmetric monoidal homomorphism. These conditions determine
`T_qs` up to isomorphism of monads. That such a monad exists, and that it is monotone (SP
Lemma 2.57), are theorems about it and not fields.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Extended 3-dimensional bordism as the theory of
modular objects, §C.3, unnumbered.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
structure QuasistrictMonad where
  /-- The monad `T_qs`. -/
  monad : Monad (GlobularSet 2)
  isFinitary : monad.IsFinitary
  /-- The `T_qs`-algebra of a quasistrict symmetric monoidal 2-category. -/
  algebra : QuasistrictSymmetricMonoidalBicat → monad.Algebra
  algebra_A (X : QuasistrictSymmetricMonoidalBicat) : (algebra X).A = toGlobularSet X.carrier
  essSurj (A : monad.Algebra) : ∃ X, Nonempty (A ≅ algebra X)
  /-- The maps of algebras are the strict symmetric monoidal homomorphisms. -/
  exists_hom_iff (X Y : QuasistrictSymmetricMonoidalBicat)
      (f : toGlobularSet X.carrier ⟶ toGlobularSet Y.carrier) :
    (∃ g : algebra X ⟶ algebra Y,
        g.f = eqToHom (algebra_A X) ≫ f ≫ eqToHom (algebra_A Y).symm) ↔
      ∃ H : SymmetricMonoidalHomomorphismData X.str Y.str,
        H.IsStrict ∧ toGlobularSetMap H.toPseudofunctor = f

/-- The category of `3`-computads for `T_qs`: generators-and-relations presentations of
quasistrict symmetric monoidal 2-categories (the general notion for a monad on `gSet₂`).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Extended 3-dimensional bordism as the theory of
modular objects, §C.3, unnumbered.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
abbrev QuasistrictMonad.Computad₃ (T : QuasistrictMonad) [HasInitial T.monad.Algebra]
    [HasPushouts T.monad.Algebra] : Type 1 :=
  GlobularSet.Computad T.monad 3 (by omega)

end CategoryTheory.Bicategory
