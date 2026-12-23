import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.CommaFinal

/-!
# Values of a right adjoint at one object

For a map `F : C ⟶ D` the value at an object `d` of a right adjoint of `F` is a terminal object
of the simplicial set `F / d` of the objects of `C` with an edge from their image to `d`.  The
notion asks for no adjoint on all of `D`.

## Main definitions

* `InfinityCat.IsRightAdjointValueAt F d c`: `c` is the value at `d` of a right adjoint of `F`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The object `c` of `C` *is the value at the object `d` of `D` of a right adjoint* of
`F : C ⟶ D` if it carries an edge from its image to `d` that makes it terminal in `F / d`, the
objects of `C` with an edge from their image to `d`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.284.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl, Verity, Homotopy coherent adjunctions and the formal theory of monads, arXiv:1310.8279,
Remark 4.3.10; Lurie, Higher Topos Theory, arXiv:math/0608040, Lemma 5.2.4.1
Convention: the slice over d is taken in its fat form; the value is determined up to a contractible space of choices, so it is a condition on an object; any map of simplicial sets is allowed, the usual case being a functor of infinity-categories. -/
def IsRightAdjointValueAt (F : C ⟶ D) (d : D _⦋0⦌) (c : C _⦋0⦌) : Prop :=
  ∃ v : (overObjects F d) _⦋0⦌,
    SSet.IsHomTerminal _ v ∧ (overObjects.base F d).app _ v = c

end InfinityCat
