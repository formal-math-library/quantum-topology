import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun

/-!
# The cobordism hypothesis for framed bordisms

The framed bordism `(∞, n)`-category is presented by the `Γ`-object of `n`-framed
`n`-dimensional bordisms of Calaque and Scheimbauer, and a symmetric monoidal `(∞, n)`-category
by a symmetric monoidal complete `n`-fold Segal space.
Framed extended field theories with values in `C` are the symmetric monoidal functors from the
bordisms to `C`; they form the `n`-uple simplicial space of homotopy coherent maps of
`Γ`-objects.  The cobordism hypothesis says that this `n`-uple simplicial space is an
`∞`-groupoid and that evaluation at the point identifies it with the space of fully dualizable
objects of `C`.  When `C` has duals these are all the objects of `C`.

Since the target has Kan complexes as levels and is complete, the homotopy coherent maps into it
do not change when the bordisms are replaced by their completion.
-/

namespace HigherBord

open CategoryTheory HigherCat

/-- The cobordism hypothesis for framed bordisms. Let `C` be a symmetric monoidal
`(∞, n)`-category: a symmetric monoidal complete `n`-fold Segal space.

If `n ≥ 1`, the `n`-uple simplicial space of symmetric monoidal functors from the `n`-framed
bordisms to `C` is essentially constant, so that these field theories form an `∞`-groupoid; and
evaluation at the point, a map from its space of objects to the space of objects of `C`, takes
values in the fully dualizable objects and is a weak homotopy equivalence onto the space of
fully dualizable objects of `C`.
The source defines the bordism categories for positive `n`; for `n = 0` the framed bordisms are
the free commutative monoid on a point, in which the point has no dual, and this first part fails,
for instance for the natural numbers under addition as target.

If `C` has duals, then for every `n` the framed field theories form an `∞`-groupoid and
evaluation at the point is a weak homotopy equivalence onto the space of objects of `C`.

Catalogue: qt-prop-cobordism-hypothesis-framed

First proved or stated (we believe): Baez, Dolan (1995), Higher-dimensional algebra and topological quantum field theory [conjectured]; Lurie (2009), On the classification of topological field theories [detailed proof sketch]; Grady, Pavlov (2021), The geometric cobordism hypothesis [proof].
See more: lurie-classification-tft-cobordism-hypothesis p.34
See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: ayala-francis-cobordism-hypothesis p.33

Convention: first part for n ≥ 1, the source's range (Lurie §2.2: n a positive integer); false for n = 0, C = ℕ. Bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C). -/
theorem cobordism_hypothesis_framed (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    (1 ≤ n →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
        ∃ φ : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
          φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint n C ∧
            IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C)) :=
  sorry

end HigherBord
