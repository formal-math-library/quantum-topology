/-
Comonads on infinity-categories and their comodules.
-/
import Canon.InfinityCat.Monad
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Comonads on infinity-categories

A comonad on an infinity-category is a monad on its opposite, and its comodules form the
opposite of the infinity-category of modules over that monad.

## Main definitions

* `InfinityCat.comonads D`: the infinity-category of comonads on `D`.
* `InfinityCat.comonadEndofunctor D T`: the endofunctor underlying a comonad.
* `InfinityCat.comonadComodules D T`: the infinity-category of comodules over a comonad.
* `InfinityCat.comonadComodulesForget D T`: the forgetful map from it to `D`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable (D : SSet.{u})

/-- The infinity-category of *comonads* on `D`: the opposite of that of monads on the opposite
of `D`.  A comonad is a vertex.

See more: lurie-ha p.657
Convention: the dual of the source's monads: coalgebras in `Fun(D, D)` under composition are taken as algebras in its opposite `Fun(Dᵒᵖ, Dᵒᵖ)`; `D` may be any simplicial set. -/
noncomputable abbrev comonads : SSet.{u} :=
  (monads D.op).op

/-- The endofunctor of `D` underlying a comonad `T`: the opposite of the endofunctor of `Dᵒᵖ`
underlying the monad that `T` is.

See more: lurie-ha p.657
Convention: the dual of the source's notion; `D` is identified with the opposite of its opposite. -/
noncomputable def comonadEndofunctor (T : (comonads D) _⦋0⦌) : D ⟶ D :=
  (opFunctorCompOpFunctorIso.app D).inv ≫
    opFunctor.map (monadEndofunctor D.op (opObjEquiv T)) ≫ (opFunctorCompOpFunctorIso.app D).hom

/-- The infinity-category of *comodules over a comonad* `T` on `D`: the opposite of the modules
over the monad on `Dᵒᵖ` that `T` is.

See more: lurie-ha p.657
Convention: the dual of the source's modules over a monad, the left modules over `T` in the opposite of `D`. -/
noncomputable abbrev comonadComodules (T : (comonads D) _⦋0⦌) : SSet.{u} :=
  (monadModules D.op (opObjEquiv T)).op

/-- The forgetful map from comodules over a comonad on `D` to `D`.

See more: lurie-ha p.657
Convention: the dual of the source's forgetful map; `D` is identified with the opposite of its opposite. -/
noncomputable def comonadComodulesForget (T : (comonads D) _⦋0⦌) :
    comonadComodules D T ⟶ D :=
  opFunctor.map (monadModulesForget D.op (opObjEquiv T)) ≫ (opFunctorCompOpFunctorIso.app D).hom

end InfinityCat
