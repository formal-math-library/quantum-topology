/-
Morphisms of quasitriangular Hopf monads.
-/
import Canon.CategoryTheory.Monad.HopfMonad

/-!
# Morphisms of quasitriangular Hopf monads

* `CategoryTheory.Monad.IsQuasitriangularHom f R R'`: the morphism of monads `f` is a morphism of
  bimonads and carries the R-matrix `R` to `R'`.

An isomorphism of quasitriangular Hopf monads is an isomorphism of monads `e` for which `e.hom`
satisfies this predicate.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of monads `f : T ⟶ T'` between quasitriangular Hopf monads `(T, R)` and `(T', R')`
is a **morphism of quasitriangular Hopf monads** when it is a morphism of bimonads and carries
`R` to `R'`, that is `(f_Y ⊗ f_X) R_{X,Y} = R'_{X,Y}`. Then restriction of modules along `f`
preserves the braidings given by `R'` and `R`.

See more: bruguieres-virelizier-quantum-double-hopf p.15
See more: standard textbooks
Convention: the two R-matrices are arguments; that they are R-matrices and that the monads are Hopf monads is asked where the notion is used, not here. -/
structure IsQuasitriangularHom {T T' : Monad C}
    [T.toFunctor.OplaxMonoidal] [T'.toFunctor.OplaxMonoidal] (f : T ⟶ T')
    (R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X) (R' : ∀ X Y : C, X ⊗ Y ⟶ T'.obj Y ⊗ T'.obj X) :
    Prop extends IsBimonadHom f where
  /-- The first R-matrix is carried to the second. -/
  app_rMatrix : ∀ X Y : C, R X Y ≫ (f.app Y ⊗ₘ f.app X) = R' X Y

end CategoryTheory.Monad
