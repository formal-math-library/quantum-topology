import Canon.AlgebraicTopology.TQFT.Invertible.Classification
import Canon.CategoryTheory.Monoidal.Multifusion
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
/-!
# Topological orders in spacetime dimension one

In this dimension a topological order is an algebra that is multifusion and has a trivial centre.
-/

universe u v

namespace Algebra
variable (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
/-- The algebra is multifusion and has a trivial centre. -/
def IsTopologicalOrder : Prop :=
  IsMultifusion k A ∧ HasTrivialCenter k A
end Algebra
/-- An algebra over `k` that is multifusion and has a trivial centre. -/
structure TopologicalOrder (k : Type u) [Field k] where
  /-- The underlying ring. -/
  carrier : Type v
  /-- The ring structure. -/
  [ring : Ring carrier]
  /-- The scalars. -/
  [algebra : Algebra k carrier]
  isTopologicalOrder : Algebra.IsTopologicalOrder k carrier
instance {k : Type u} [Field k] (T : TopologicalOrder.{u, v} k) : Ring T.carrier := T.ring

instance {k : Type u} [Field k] (T : TopologicalOrder.{u, v} k) : Algebra k T.carrier := T.algebra

/-- The algebra of operators. -/
def TopologicalOrder.operators {k : Type u} [Field k] (T : TopologicalOrder.{u, v} k) :
    AlgCat.{v} k :=
  AlgCat.of k T.carrier
