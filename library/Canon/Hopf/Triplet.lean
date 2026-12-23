/-
Hopf doublets and Hopf triplets: pairs and triples of Hopf algebras with pairings.
-/
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Hopf doublets and Hopf triplets

A Hopf doublet is a pair of Hopf algebras `A`, `B` with a bilinear form `P` for which
`x ↦ P x` is a morphism of Hopf algebras from `A` to the dual of `B` with the opposite
coproduct.  A Hopf triplet is three Hopf algebras `A`, `B`, `C`, placed on a circle in this
order, with a doublet on each of the pairs `(A, B)`, `(B, C)`, `(C, A)` and one identity that
involves all three pairings.  These are the algebraic data of Chaidez, Cotler and Cui for state
sums on trisection diagrams.

## Main definitions

* `Hopf.IsDoubletPairing P`: the bilinear form `P` makes the pair a Hopf doublet.
* `Hopf.IsTriplet P Q R`: the three bilinear forms make the triple a Hopf triplet.
* `Hopf.Triplet k`: three finite-dimensional Hopf algebras with pairings that form a triplet.
-/

open TensorProduct Coalgebra

namespace Hopf

variable {k A B C : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Semiring B]
  [HopfAlgebra k B] [Semiring C] [HopfAlgebra k C]

/-- A bilinear form `P` on `A × B` makes `(A, B)` a **Hopf doublet** when `x ↦ P x` is a
morphism of bialgebras from `A` to the dual of `B` with the opposite coproduct:

* `P (x y) b = ∑ P x b₁ * P y b₂`,
* `P x (b c) = ∑ P x₁ c * P x₂ b`,
* `P 1 b = ε b` and `P x 1 = ε x`.

The order of the factors is reversed in the second law and kept in the first; when `B` is
commutative, or `A` is cocommutative, these are the laws of a Hopf pairing.  A morphism of
bialgebras between Hopf algebras commutes with the antipodes, so no law on antipodes is asked.

See more: ccc-4-manifold-invariants p.12
Convention: in the dual the product is convolution `(f g) b = ∑ f b₁ * g b₂` and the coproduct is the transpose of the product, so the dual with the opposite coproduct has `(Δ f) (b ⊗ c) = f (c b)`; involutivity is asked where it is used. -/
structure IsDoubletPairing (P : A →ₗ[k] B →ₗ[k] k) : Prop where
  /-- A product in the first algebra pairs with the coproduct of the second, in the same
  order. -/
  mul_left : ∀ x y b,
    P (x * y) b = LinearMap.mul' k k (TensorProduct.map (P x) (P y) (comul b))
  /-- A product in the second algebra pairs with the coproduct of the first, in the opposite
  order. -/
  mul_right : ∀ x b c,
    P x (b * c) = LinearMap.mul' k k (TensorProduct.map (P.flip c) (P.flip b) (comul x))
  /-- The unit of the first algebra. -/
  one_left : ∀ b, P 1 b = counit b
  /-- The unit of the second algebra. -/
  one_right : ∀ x, P x 1 = counit x

/-- Three bilinear forms `P` on `A × B`, `Q` on `B × C` and `R` on `C × A` make `(A, B, C)` a
**Hopf triplet** when each of the three pairs is a Hopf doublet and, for all `a`, `b`, `c`,

`∑ P a₂ b₁ * Q b₂ c₁ * R c₂ a₁ = ∑ P a₁ b₂ * Q b₁ c₂ * R c₁ a₂`.

For involutory Hopf algebras this identity is the equivalent form, given by the fundamental
lemma of triplets, of the condition that the three maps from the Drinfeld doubles of two of
the algebras to the dual of the third are morphisms of Hopf algebras.  It is unchanged by a
cyclic shift of `(A, B, C)`.

See more: ccc-4-manifold-invariants p.16
Convention: the triple is ordered cyclically as (α, β, κ) and each pairing takes the earlier algebra first; in the identity the legs are ordered as on the three sides of a triangle of positive crossings, so that each algebra gives its first leg to its predecessor and its second to its successor on one side. -/
structure IsTriplet (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) : Prop where
  /-- The first two algebras form a doublet. -/
  isDoubletPairing_fst : IsDoubletPairing P
  /-- The last two algebras form a doublet. -/
  isDoubletPairing_snd : IsDoubletPairing Q
  /-- The third and the first algebra form a doublet. -/
  isDoubletPairing_trd : IsDoubletPairing R
  /-- The identity between the three pairings. -/
  compat : ∀ a b c,
    (∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      P ((ℛ k a).right i) ((ℛ k b).left j) * Q ((ℛ k b).right j) ((ℛ k c).left l) *
        R ((ℛ k c).right l) ((ℛ k a).left i)) =
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      P ((ℛ k a).left i) ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).right l) *
        R ((ℛ k c).left l) ((ℛ k a).right i)

end Hopf

namespace Hopf

universe u

/-- A **Hopf triplet** over the field `k`, bundled: three finite-dimensional Hopf algebras, in
their cyclic order, with three pairings that satisfy `Hopf.IsTriplet`.

See more: ccc-4-manifold-invariants p.16
Convention: finite-dimensional, as the Hopf algebras of the source are; the algebras live in the universe of the field. -/
structure Triplet (k : Type u) [Field k] where
  /-- The first Hopf algebra, of the colour `α`. -/
  algA : HopfAlgCat.{u} k
  /-- The second Hopf algebra, of the colour `β`. -/
  algB : HopfAlgCat.{u} k
  /-- The third Hopf algebra, of the colour `κ`. -/
  algC : HopfAlgCat.{u} k
  [finA : FiniteDimensional k algA]
  [finB : FiniteDimensional k algB]
  [finC : FiniteDimensional k algC]
  /-- The pairing of the first and the second algebra. -/
  pairAB : algA →ₗ[k] algB →ₗ[k] k
  /-- The pairing of the second and the third algebra. -/
  pairBC : algB →ₗ[k] algC →ₗ[k] k
  /-- The pairing of the third and the first algebra. -/
  pairCA : algC →ₗ[k] algA →ₗ[k] k
  /-- The pairings form a triplet. -/
  isTriplet : IsTriplet pairAB pairBC pairCA

instance {k : Type u} [Field k] (T : Triplet k) : FiniteDimensional k T.algA :=
  T.finA

instance {k : Type u} [Field k] (T : Triplet k) : FiniteDimensional k T.algB :=
  T.finB

instance {k : Type u} [Field k] (T : Triplet k) : FiniteDimensional k T.algC :=
  T.finC

/-- The bundled triplet of three pairings that form a triplet. -/
abbrev Triplet.of {k : Type u} [Field k] {A B C : Type u} [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (h : IsTriplet P Q R) : Triplet k where
  algA := HopfAlgCat.of k A
  algB := HopfAlgCat.of k B
  algC := HopfAlgCat.of k C
  pairAB := P
  pairBC := Q
  pairCA := R
  isTriplet := h

end Hopf
