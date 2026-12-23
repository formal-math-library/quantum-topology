import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram

/-!
# Algebras among presentable infinity-categories as symmetric monoidal infinity-categories

A commutative algebra in the operad of presentable infinity-categories is a presentable
infinity-category with a tensor product that preserves colimits in each variable: composed with
the product of families it is a diagram on `N(Fin_*)`, and the fibration that this diagram
classifies is the symmetric monoidal infinity-category.

## Main definitions

* `InfinityCat.PrLTensor.underlyingCategory`: the forgetful map from the presentable
  infinity-categories to all infinity-categories.
* `InfinityCat.PrLTensor.algebraDiagram A`: the diagram of infinity-categories that classifies
  the symmetric monoidal infinity-category given by an algebra `A`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.PrLTensor

/-- The forgetful map from the infinity-category of presentable infinity-categories and
colimit-preserving functors, the fibre of the operad over `⟨1⟩`, to the infinity-category of
infinity-categories.

See more: lurie-ha p.708 ; lurie-ha p.712
Convention: an object over ⟨1⟩ is a family of one member, and its category is the product of this family, canonically isomorphic to the member. -/
noncomputable def underlyingCategory :
    (underlying proj.{w, u} : SSet.{u + 1}) ⟶ CatInfty.{u} :=
  (underlying proj.{w, u}).ι ≫ inclusion ≫ CatInftyTimes.product

/-- The diagram of infinity-categories of a commutative algebra `A` among presentable
infinity-categories: it takes `⟨n⟩` to the `n`-th power of the underlying category of `A` and
the active maps to its tensor products.  The algebra is the symmetric monoidal
infinity-category that this diagram classifies.

See more: lurie-ha p.712 ; lurie-ha p.708 ; lurie-ha p.710 ; lurie-ha p.293
Convention: a diagram on the small N(Fin_*) with values the products of the members, through the Cartesian operad; small means w-small. -/
noncomputable def algebraDiagram
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u} :=
  diagram (algebraSection proj.{w, u} A)

end InfinityCat.PrLTensor
