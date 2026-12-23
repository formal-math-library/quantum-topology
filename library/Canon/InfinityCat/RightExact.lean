import Canon.InfinityCat.Colimit
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Right exact functors of quasicategories

A functor of quasicategories is right exact when it preserves finite colimits, that is, the
colimits of the diagrams indexed by the simplicial sets with finitely many nondegenerate
simplices.
-/

universe u

open CategoryTheory SSet

namespace InfinityCat

/-- A map `F : C ⟶ D` of quasicategories is *right exact* if, for every finite simplicial set
`K`, it carries each colimit cocone on a diagram in `C` indexed by `K` to a colimit cocone
in `D`.

See more: lurie-ha p.33; lurie-ha p.33
Convention: an ∞-category is a quasicategory, an ordinary category being taken through its nerve; a diagram is finite when its indexing simplicial set has finitely many nondegenerate simplices. -/
def IsRightExact {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite], PreservesColimitsOfShape K F

end InfinityCat
