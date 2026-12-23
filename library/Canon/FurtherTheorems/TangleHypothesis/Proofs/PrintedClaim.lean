import Canon.Lemmas.FurtherTheorems.TangleHypothesis.FunctorsToNatDelooping
import Canon.FurtherTheorems.TangleHypothesis
import Canon.Tangle.Higher.Point

/-!
# The printed form of the tangle hypothesis for all functors

Theorem 4.4.7 of Lurie, *On the classification of topological field theories*, says that for every
`(∞, n)`-category `C` with adjoints the `(∞, n)`-category of functors from `B^(n-k) Tang_{k,n}` to
`C` is an `∞`-groupoid.  For `n ≥ 1` our reading of this fails in Lean, for every `k ≤ n`.

The witness is the `n`-fold delooping of the natural numbers under addition.  It has one cell in
each dimension below `n`, its `n`-cells are the natural numbers, and all their compositions are the
addition.  It is an `(∞, n)`-category with adjoints: adjoints are asked for cells of dimension below
`n` only, and these are identities.  Between the constant functor and itself there is the
transformation whose value at the distinguished object is the `n`-cell `1`.  It has no inverse, as
`1` has no negative among the natural numbers.

## Main results

* `FurtherTheorems.TangleHypothesis.not_forall_isEssentiallyConstant_functorCategory`
-/

open CategoryTheory HigherCat HigherTangle

namespace FurtherTheorems.TangleHypothesis

/-- **The printed form of Theorem 4.4.7, as we read and formalise it, fails in Lean** for all `k ≤ n = m + k` with `n ≥ 1`: it is not
true that for every `(∞, n)`-category `C` with adjoints the functors from the delooped framed
tangles to `C` form an `∞`-groupoid. -/
theorem not_forall_isEssentiallyConstant_functorCategory (m k : ℕ) (h : 0 < m + k) :
    ¬ ∀ C : NUpleSimplicialSpace.{0} (m + k), IsCompleteNFoldSegal C → HasAdjoints C →
      IsEssentiallyConstant (functorCategory (Tang 0 m k) C) := fun H =>
  not_isEssentiallyConstant_coherentHom h _
    (((Tang 0 m k).map (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)).app _
      (Tang.point 0 m k))
    (H (natDelooping _) (isCompleteNFoldSegal_natDelooping _) (hasAdjoints_natDelooping _))

end FurtherTheorems.TangleHypothesis

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
