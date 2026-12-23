/-
The ∞-category of algebras over the little cubes ∞-operad.
-/
import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# `E_n`-algebras

The ∞-category of unital `E_n`-algebras in a symmetric monoidal ∞-category, in any universe.

## Main definitions

* `InfinityCat.LittleCubesOperad.lift`, `InfinityCat.LittleCubesOperad.liftProj`: the ∞-operad
  `E_n` in a larger universe.
* `InfinityCat.littleCubesAlgebras`: the ∞-category `Alg_{E_n}(C)`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

noncomputable section

namespace InfinityCat.LittleCubesOperad

/-- The ∞-operad `E_n` of little cubes in the universe `u`: its simplices are those of
`InfinityCat.LittleCubesOperad n`.

See more: standard notion (Lurie, Higher Algebra, Definition 5.1.0.2) -/
def lift (n : ℕ) : SSet.{u} :=
  SSet.uliftFunctor.{u, 0}.obj (LittleCubesOperad n)

/-- The functor from pointed finite sets in the universe `0` to those in the universe `u`. -/
def liftFinPtd : FinPtd.{0} ⥤ FinPtd.{u} where
  obj m := FinPtd.of m.card
  map f := f

/-- The structure map of `E_n` in the universe `u`: that of `E_n`, followed by the change of
universe of the nerve of pointed finite sets. -/
def liftProj (n : ℕ) : lift.{u} n ⟶ NFin.{u} where
  app _ := ↾fun x => ((proj n).app _ x.down ⋙ liftFinPtd : ComposableArrows FinPtd.{u} _)
  naturality _ _ f := by
    ext x
    exact congrArg (fun y => (y ⋙ liftFinPtd : ComposableArrows FinPtd.{u} _))
      ((proj n).naturality_apply f x.down)

end InfinityCat.LittleCubesOperad

namespace InfinityCat

/-- The ∞-category `Alg_{E_n}(C)` of unital `E_n`-algebras in the symmetric monoidal ∞-category
`C`: the algebras in `C` over the ∞-operad of little `n`-cubes, which has an operation with no
inputs.

See more: brochier-jordan-snyder-dualizability p.30
See more: standard notion (Lurie, Higher Algebra, Definition 5.1.0.2)
Convention: `E_n` is the operad of little cubes, equivalent to that of little disks, carried to the universe of `C`. -/
def littleCubesAlgebras (n : ℕ) (C : SymmetricMonoidalInfinityCategory.{u}) :
    ((ihom (LittleCubesOperad.lift.{u} n)).obj C.total).Subcomplex :=
  operadAlgebras (LittleCubesOperad.liftProj.{u} n) C.proj

end InfinityCat
