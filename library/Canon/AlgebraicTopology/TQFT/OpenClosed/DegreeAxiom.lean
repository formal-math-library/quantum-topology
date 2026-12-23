/-
The degree axiom for the products of an open-closed topological field theory.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory

/-!
# The degree axiom of open-closed topological field theories

The state spaces of an open-closed topological field theory are `ℤ/2`-graded, and the products
which the theory gives to surfaces respect the grading in two ways: the product of a connected
surface with a single output preserves the degree, and a product with two inputs and no output, a
topological metric, is homogeneous.

## Main definition

* `OpenClosedTopologicalFieldTheory.SatisfiesDegreeAxiom H G Φ`: the family of products `Φ` on
  the state spaces `H` with the gradings `G` obeys the degree axiom.

## Implementation notes

The axiom is a property of a family of products on graded state spaces, stated without the
other axioms of a theory, so that it can be tested on families which are not theories.  The
products of every `OpenClosedTopologicalFieldTheory` obey it.  The degree of a product is
`OpenClosedTopologicalFieldTheory.HasDegree`; a product without outgoing string boundaries takes
its values in the empty tensor product, all of which is of degree zero.
-/

open TensorProduct

universe u w

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

open ComplementaryLemmas.OpenClosedTFT in
/-- The **degree axiom** for the products of an open-closed topological field theory with
boundary sectors labelled by `L`.

The data are the state spaces, the bulk state space `H none` and for every ordered pair
`(a, b)` of labels the boundary state space `H (some (a, b))`, each with a `ℤ/2`-grading `G`,
its decomposition into an even and an odd part, and the associated products: for every
open-closed surface `S` with enumerated incoming and outgoing string boundaries, the linear map
`Φ S` from the tensor product of the state spaces of the incoming string boundaries to that of
the outgoing ones.  The axiom asks two things.

1. If `S` has exactly one outgoing string boundary, and any number of incoming ones, then the
   product of `S` has degree zero: it carries a tensor of homogeneous states whose degrees add
   up to `d` to a state of degree `d`.
2. If `S` has exactly two incoming string boundaries and no outgoing one, then the product of
   `S` is homogeneous, of a degree `δ` which need not be zero and may depend on the surface and
   its enumeration: it vanishes on every tensor of two homogeneous states whose degrees do not
   add up to `δ`.  No condition is put on the surface or on the sectors of its two inputs.  The
   bulk metric, the product of the cylinder with two incoming closed strings, and the boundary
   metrics, those of the disc with two incoming open strings, are among these products.

See more: lazaroiu-open-closed-tft-2d p.6
See more: lazaroiu-open-closed-tft-2d p.7
See more: lazaroiu-open-closed-tft-2d p.6
See more: lazaroiu-open-closed-tft-2d p.7
Convention: the empty tensor product, the target of a product without outgoing string boundaries, has degree zero, any other the sum of its factors' degrees; stated for any family of products on graded spaces, which need not obey the other axioms; `H (some (a, b))` is the open string from `a` to `b`. -/
def SatisfiesDegreeAxiom (H : Option (L × L) → Type u) [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] (G : ∀ s, SuperVectorSpace ℂ (H s))
    (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))) : Prop :=
  (∀ (m : ℕ) (a : Fin m → Option (L × L)) (b : Fin 1 → Option (L × L))
      (S : OpenClosedBorderedSurface.{u} L) (inc : Fin m → Fin S.n) (out : Fin 1 → Fin S.n)
      (h : IsEnumeration S a b inc out), ConnectedSpace S.W →
      (HasOddMetric G Φ → IsTreeLevel S (out 0)) →
      HasDegree (fun i => G (a i)) (fun j => G (b j)) (Φ S h) 0) ∧
    ∀ (a : Fin 2 → Option (L × L)) (b : Fin 0 → Option (L × L))
      (S : OpenClosedBorderedSurface.{u} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S a b inc out), ConnectedSpace S.W →
      ∃ δ, HasDegree (fun i => G (a i)) (fun j => G (b j)) (Φ S h) δ

end OpenClosedTopologicalFieldTheory
