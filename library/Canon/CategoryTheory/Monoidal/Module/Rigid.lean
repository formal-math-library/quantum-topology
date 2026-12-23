/-
Rigidity of tensor categories in the world of compactly generated presentable categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Rigid tensor categories in `Pr_c`

* `CategoryTheory.LFPCat.IsRigid A`: every compact object of the tensor category `A` has a left
  dual and a right dual.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable {k : Type w} [CommRing k]

/-- A tensor category `A` of compactly generated presentable `k`-linear categories is *rigid*
when each of its compact objects, that is each finitely presentable one, has both a right dual
and a left dual.  Nothing is asked of the objects that are not compact, and for a braided tensor
category the braiding does not enter: it is rigid when its tensor category is.

Convention: compact objects are the finitely presentable ones, those whose Hom functor preserves filtered colimits; a dual comes with evaluation and coevaluation satisfying the two triangle identities (Mathlib's `ExactPairing`); `k` may be any commutative ring.

See more: bzbj-integrating-quantum-groups p.23
See more: standard textbooks -/
def LFPCat.IsRigid (A : LFPCat.{w, v, u} k) [MonoidalCategory A] [LFPCat.IsTensorCategory A] :
    Prop :=
  ∀ X : A, IsFinitelyPresentable.{v} X →
    (∃ Y : A, Nonempty (ExactPairing X Y)) ∧ ∃ Z : A, Nonempty (ExactPairing Z X)

end CategoryTheory
