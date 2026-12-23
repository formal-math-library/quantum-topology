import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.FurtherTheorems.TangleHypothesis.Pairs
import Canon.Tangle.Higher.MonoidalFunctors

/-!
# The tangle hypothesis for categories of functors

The framed `k`-dimensional tangles in `ℝ^m × ℝ^k` form an `E_m`-monoidal `(∞, k)`-category.  The
monoidal functors from it to another one, with their transformations and all higher cells, form an
`(∞, k)`-category again.  The tangle hypothesis says that this is an `∞`-groupoid, and that it is
equivalent to the `∞`-groupoid of objects of the target by evaluation at a single point.

Delooped `m` times, the tangles are an `(∞, m + k)`-category with a distinguished object.  The
functors from it to an `(∞, m + k)`-category with adjoints are classified by their value at this
object, and by their value at the point, an `m`-fold endomorphism of the first one.
-/

namespace FurtherTheorems.TangleHypothesis

open HigherCat HigherTangle

/-- **The tangle hypothesis as an equivalence of `(∞, k)`-categories** (Lurie, Theorem 4.4.4).

Let `0 ≤ k ≤ n`, write `n = m + k`, and let `C` be an `E_m`-monoidal `(∞, k)`-category, given by its
`m`-fold delooping with an object `x` as base.  Suppose that the delooping has adjoints.  For
`0 < k < n` this says that `C` has duals, and for `k = n` that `C` has adjoints.  For `k = 0` it
asks nothing of `C`, so that the configurations of points are free among all `E_m`-spaces.
Consider the `(∞, k)`-category of `E_m`-monoidal functors from the framed `k`-dimensional tangles
in `ℝ^m × ℝ^k` to `C`, with all its transformations and higher cells.

* Evaluation at the point `{0}` of `ℝ^m` is a weak homotopy equivalence from the space of these
  functors to the space of objects of `C`.
* If `k < n`, the `(∞, k)`-category of these functors is an `∞`-groupoid: every transformation
  between two of them is invertible, and so are the higher cells.  So evaluation at the point is an
  equivalence of `(∞, k)`-categories from it to the `∞`-groupoid of objects of `C`.

For `k = n` there are only two tangles, the empty one and the point.  An `E_0`-monoidal functor
keeps the base object, so that these functors form the `(∞, k)`-category `C` itself.  The second
part, read for `k = n`, would ask that `C` be an `∞`-groupoid, so it is asserted there only for
the `C` that are.

Catalogue: qt-thm-w-part-tangle-hypothesis-1

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: m = n - k; C is given by its based m-fold delooping, whose adjoints are the duals of C (none asked if k = 0); Fun⊗ ≃ C^~ reads: Fun⊗ is constant up to equivalence, its objects those of C; for k = n, Tang = {∅, ∗} and Fun⊗ ≃ C, so C must be an ∞-groupoid there, else the claim fails as we read it. -/
theorem isWeakEquivalence_evalPoint_and_isEssentiallyConstant_monoidalFun (m k : ℕ)
    (C : NUpleSimplicialSpace.{0} (m + k)) (hC : IsKMonoidal m 0 C) (hA : HasAdjoints C)
    (x : C.Obj) :
    IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram C x)) ∧
      (0 < m ∨ IsEssentiallyConstant C →
        IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram C x))) :=
  sorry

/-- **The tangle hypothesis for all functors out of the delooped tangles** (Lurie, Theorem 4.4.7).

Let `0 ≤ k ≤ n`, write `n = m + k`, and let `C` be an `(∞, n)`-category with adjoints.  Consider the
`(∞, n)`-category of all functors to `C` from the `m`-fold delooping `B^m Tang_{k,n}` of the framed
`k`-dimensional tangles in `ℝ^m × ℝ^k`.

* It is an `∞`-groupoid if and only if `C` is one.
* It classifies the pairs `(1, η)` of an object `1` of `C` and an object `η` of `Ω^m C`.  The map
  that evaluates a functor `Z` at the distinguished object of `B^m Tang_{k,n}`, and `Ω^m Z` at the
  point `{0}` of `ℝ^m`, is a weak homotopy equivalence from the space of objects of the category of
  functors to the space of pairs.

The constant functors make `C` a retract of the `(∞, n)`-category of all functors, so that the first
part cannot hold for other `C`.

Catalogue: qt-thm-w-part-tangle-hypothesis-2

See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: Fun contains C as the constant functors, a retract, so Fun is an ∞-groupoid if and only if C is; for other C the claim fails as we read it, and the pairs are then classified by the objects of Fun; m = n - k; the tangles are not completed, the functors to a complete C being the same. -/
theorem isEssentiallyConstant_functorCategory_iff_and_isWeakEquivalence_evPair (m k : ℕ)
    (C : NUpleSimplicialSpace.{0} (m + k)) (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) :
    (IsEssentiallyConstant (functorCategory (Tang 0 m k) C) ↔ IsEssentiallyConstant C) ∧
      IsWeakEquivalence (evPair m k C) :=
  sorry

end FurtherTheorems.TangleHypothesis
