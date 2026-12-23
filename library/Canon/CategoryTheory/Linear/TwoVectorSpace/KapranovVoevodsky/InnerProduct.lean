import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky

/-!
# 2-vector spaces with an inner product

An inner product on a Kapranov–Voevodsky 2-vector space has vector spaces as its values.

## Main definitions

* `InnerProductTwoVectorSpace`: 2-vector spaces with an inner product.
-/

open CategoryTheory

universe u

/-- A 2-vector space with an inner product: vector spaces `⟨x, y⟩`, linear in both objects and
contravariant in the first, such that `x ↦ ⟨x, -⟩` is an equivalence from the conjugate to the dual.

See more: baez-dolan-higher-dimensional-algebra-tqft p.30
Convention: nondegeneracy is all that the source asks; positivity is automatic, as the values are vector spaces. Up to a permutation of the simple objects such a pairing is the one by spaces of maps, so a nonzero object can be orthogonal to itself, which in a Hilbert space does not happen. The further conditions that the source leaves open for a 2-Hilbert space are not asked. -/
structure InnerProductTwoVectorSpace (k : Type u) [Field k] where
  /-- The 2-vector space. -/
  space : KV2Vect k
  /-- The inner product, as the functor `x ↦ ⟨x, -⟩`. -/
  inner : space.Conjugate ⥤ space.Dual
  [additive : inner.Additive]
  [linear : inner.Linear k]
  nondegenerate : inner.IsEquivalence

attribute [instance] InnerProductTwoVectorSpace.additive InnerProductTwoVectorSpace.linear
