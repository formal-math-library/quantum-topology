/-
The infinity-category of bimodules between two associative algebra objects of a symmetric
monoidal infinity-category.
-/
import Canon.InfinityCat.DeltaEndpoint
import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.SymmetricMonoidalCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Bimodule categories

Let `S` be a symmetric monoidal infinity-category.  Pulling it back along the cut functor gives
the base for homotopy coherent associative algebra: a section over the nerve of the opposite of
the simplex category that preserves inert coCartesian edges is an associative algebra object.
A map from the nerve of the opposite of the category of simplices of the interval `[1]`, with
the same property, is a bimodule together with the two algebras that act on it: a cell of such
a simplex that lies at the vertex `0` carries the first algebra, one at the vertex `1` the
second, and the cell that crosses from `0` to `1` carries the object on which they act.  The
category of `A`-`B`-bimodules is the fibre over `(A, B)` of restriction to the two ends.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.AssociativeAlgebraObject`: an associative
  algebra object, as an algebra over the nerve of the opposite of the simplex category.
* `InfinityCat.SymmetricMonoidalInfinityCategory.bimoduleCategory`: the bimodule category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

variable (S : SymmetricMonoidalInfinityCategory.{u})

/-- The pullback of `S` along the cut functor: the monoidal infinity-category underlying the
symmetric monoidal infinity-category `S`. -/
noncomputable abbrev deltaTotal : SSet.{u} :=
  pullback S.proj (NDelta.cut.{u} 1)

/-- The map of the underlying monoidal infinity-category to the nerve of the opposite of the
simplex category. -/
noncomputable abbrev deltaProj : S.deltaTotal ⟶ NDelta.{u} 1 :=
  pullback.snd _ _

/-- An associative algebra object of `S`, with its unit and product and all the higher
coherences: an algebra over the nerve of the opposite of the simplex category in the monoidal
infinity-category underlying `S`. -/
abbrev AssociativeAlgebraObject : Type u :=
  {A : NDelta.{u} 1 ⟶ S.deltaTotal // IsDeltaAlg (𝟙 (NDelta.{u} 1)) S.deltaProj A}

/-- The *bimodule category* `Bimod_{A,B}(S)` of two associative algebra objects `A` and `B` of
a symmetric monoidal infinity-category `S`.  An object is an algebra, over the simplices of
the interval `[1]`, that restricts to `A` at the end `0` and to `B` at the end `1`: it amounts
to an object `M` of `S`, its value at the interval itself, with a left action of `A`, a right
action of `B`, and coherent homotopies making the two actions associative, unital and mutually
commuting.  A higher simplex is a simplex of such algebras that is constant on the two ends, so
the morphisms are the maps of bimodules that are the identities on `A` and on `B`.

Convention: bimodules are modelled by algebras over the simplices of the interval in the monoidal infinity-category underlying `S`, and the category is the strict fibre of restriction to the two ends, a simplicial subset of a simplicial set of maps.

See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: lurie-classification-tft-cobordism-hypothesis p.88 -/
noncomputable def bimoduleCategory (A B : S.AssociativeAlgebraObject) :
    ((ihom (NDelta.over.{u} fun _ : Fin 1 => ⦋1⦌)).obj S.deltaTotal).Subcomplex :=
  DeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj ⊓
    fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app S.deltaTotal)
      (homVertexEquiv _ _ A.1) ⊓
    fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app S.deltaTotal)
      (homVertexEquiv _ _ B.1)

end SymmetricMonoidalInfinityCategory

end InfinityCat
