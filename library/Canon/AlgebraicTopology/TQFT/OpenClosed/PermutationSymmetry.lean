/-
The permutation symmetry axiom for the products of an open-closed topological field theory.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory

/-!
# The permutation symmetry axiom of open-closed topological field theories

The products which an open-closed topological field theory gives to surfaces are graded
equivariant: listing the string boundaries of a surface in another order changes its product by
the graded permutation of the tensor factors.  This is asked for all permutations of the closed
string boundaries, and only for the cyclic permutations of the open ones, on surfaces whose open
string boundaries are either all incoming or all outgoing.

## Main definition

* `OpenClosedTopologicalFieldTheory.IsPermutationSymmetric H G Φ`: the family of products `Φ`
  on the state spaces `H` with the gradings `G` obeys the permutation symmetry axiom.

## Implementation notes

The axiom is a property of a family of products on graded state spaces, stated without the
other axioms of a theory, so that it can be tested on families which are not theories.  The
products of an `OpenClosedTopologicalFieldTheory` obey it.  The graded permutation of the
tensor factors is `OpenClosedTopologicalFieldTheory.gradedReindex`, and the permutations for
which the axiom is asked are those of `Equiv.Perm.IsStringAdmissible`.
-/

open TensorProduct

universe u w

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The **permutation symmetry axiom**, or graded equivariance, for the products of an
open-closed topological field theory with boundary sectors labelled by `L`.

The data are the state spaces, the bulk state space `H none` and for every ordered pair
`(a, b)` of labels the boundary state space `H (some (a, b))`, each with a `ℤ/2`-grading `G`,
and the associated products: for every open-closed surface `S` with enumerated incoming and
outgoing string boundaries, the linear map `Φ S` from the tensor product of the state spaces of
the incoming string boundaries to that of the outgoing ones, both taken in the order of the
enumerations.

Let `σ` be a permutation of the places of the incoming string boundaries, and list them in the
new order, in which the string boundary of the old place `σ i` has the place `i`.  The graded
permutation carries a tensor `x₁ ⊗ ⋯ ⊗ x_m` of homogeneous states to `± x_{σ 1} ⊗ ⋯ ⊗ x_{σ m}`,
with the sign `-1` for each pair of odd states whose order is reversed.  The axiom asks that
the product of the surface with the new enumeration, applied after the graded permutation, is
the product of the surface with the old enumeration.  Likewise, for a permutation `τ` of the
places of the outgoing string boundaries, the product of the surface with the new enumeration
is the product with the old one followed by the graded permutation.

This is asked only of the following permutations of the string boundaries at one end of the
surface:

* every permutation of the closed string boundaries which keeps each open one in its place;
* when no string boundary at the other end is open, so that the open string boundaries of the
  surface are all incoming or all outgoing, every cyclic permutation of the open string
  boundaries, taken in the order of the enumeration, which keeps each closed one in its place.

Other permutations of open string boundaries are not asked to be symmetries, whatever the
labels.

See more: lazaroiu-open-closed-tft-2d p.8
See more: lazaroiu-open-closed-tft-2d p.8
Convention: the axiom is stated for an arbitrary family of products on graded spaces, which need not obey the other axioms of a theory; `H (some (a, b))` is the state space of the open string from `a` to `b`; after the permutation `σ` the place `i` holds the string boundary of the old place `σ i`; a cyclic permutation of the open string boundaries moves each of them the same number of steps forward, cyclically, in the list of the open places in the order of the enumeration. -/
def IsPermutationSymmetric (H : Option (L × L) → Type u) [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] (G : ∀ s, SuperVectorSpace ℂ (H s))
    (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))) : Prop :=
  (∀ (m n : ℕ) (a : Fin m → Option (L × L)) (b : Fin n → Option (L × L))
      (S : OpenClosedBorderedSurface.{u} L) (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n)
      (σ : Equiv.Perm (Fin m)) (h : IsEnumeration S a b inc out)
      (h' : IsEnumeration S (fun i => a (σ i)) b (fun i => inc (σ i)) out),
      σ.IsStringAdmissible (fun i => (a i).isSome) (∀ j, b j = none) →
        Φ S h' ∘ₗ gradedReindex (fun i => G (a i)) σ = Φ S h) ∧
    ∀ (m n : ℕ) (a : Fin m → Option (L × L)) (b : Fin n → Option (L × L))
      (S : OpenClosedBorderedSurface.{u} L) (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n)
      (τ : Equiv.Perm (Fin n)) (h : IsEnumeration S a b inc out)
      (h' : IsEnumeration S a (fun j => b (τ j)) inc fun j => out (τ j)),
      τ.IsStringAdmissible (fun j => (b j).isSome) (∀ i, a i = none) →
        Φ S h' = gradedReindex (fun j => G (b j)) τ ∘ₗ Φ S h

end OpenClosedTopologicalFieldTheory
