/-
Classes of a space that come uniquely from classes relative to a subspace.
-/
import Canon.AlgebraicTopology.RelativePath

/-!
# Absolute and relative classes

For a pair `(X, A)` the exact sequence has the map `j^* : H^n(X, A; M) → H^n(X; M)`, which is
induced by `(X, ∅) ⊆ (X, A)` and takes a relative class to its restriction to `X`.  When it is
bijective a class of `X` can be squared through its relative lift, as for a four-manifold bounded
by a rational homology sphere.

## Main definition

* `FloerAnalysis.IsRelativeRestrictionBijective R X M A n`: the map `j^*` is bijective.
-/

universe u v w

open AlgebraicTopology

namespace FloerAnalysis

/-- The restriction `j^* : H^n(X, A; M) → H^n(X; M)` of classes relative to the subspace `A` to
classes of `X` is an isomorphism: it is bijective, so that every class of `X` has exactly one
lift relative to `A`.  This is not the restriction `i^* : H^n(X; M) → H^n(A; M)` to the subspace,
which is then zero in degree `n`.

See more: kmos-monopoles-lens-space-surgeries p.8 ; ozsvath-szabo-absolutely-graded-floer p.56 ; standard
Convention: any pair, module of coefficients and degree; the sources' case is a compact four-manifold relative to its boundary, with `n = 2` and coefficients `ℚ`. -/
def IsRelativeRestrictionBijective (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
    (M : Type v) [AddCommGroup M] [Module R M] (A : Set X) (n : ℕ) : Prop :=
  Function.Bijective (relativeCohomology.forget R X M A n)

end FloerAnalysis
