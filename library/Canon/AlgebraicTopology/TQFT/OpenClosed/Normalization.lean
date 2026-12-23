/-
The normalization axiom for the products of an open-closed topological field theory.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory

/-!
# The normalization axiom of open-closed topological field theories

The products which an open-closed topological field theory gives to surfaces are normalized on
two elementary surfaces: the identity cylinder and the identity half-strip give the identity of
the state space of their string boundaries.

## Main definition

* `OpenClosedTopologicalFieldTheory.IsNormalized H Φ`: the family of products `Φ` on the state
  spaces `H` obeys the normalization axiom.

## Implementation notes

The axiom is a property of a family of products, stated without the other axioms of a theory,
so that it can be tested on families which are not theories.  The products of an
`OpenClosedTopologicalFieldTheory` obey it, and more: the structure asks the identity of every
disjoint union of cylinders and half-strips.
-/

open TensorProduct

universe u w

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The **normalization axiom** for the products of an open-closed topological field theory
with boundary sectors labelled by `L`.

The data are the state spaces, the bulk state space `H none` and for every ordered pair
`(a, b)` of labels the boundary state space `H (some (a, b))`, and the associated products: for
every open-closed surface `S` with enumerated incoming and outgoing string boundaries, the
linear map `Φ S` from the tensor product of the state spaces of the incoming string boundaries
to that of the outgoing ones.  The axiom asks two elementary surfaces to give the identity.

1. The identity cylinder, a surface homeomorphic to `circle × [0, 1]` with one incoming and
   one outgoing closed string boundary, gives the identity of the bulk state space.
2. The identity half-strip, a surface homeomorphic to the disc `[0, 1] × [0, 1]` with one
   incoming and one outgoing open string boundary, both from a boundary curve labelled `a` to
   one labelled `b`, gives the identity of the boundary state space `H (some (a, b))`; this is
   asked for all labels `a` and `b`.

See more: lazaroiu-open-closed-tft-2d p.9
See more: lazaroiu-open-closed-tft-2d p.9
Convention: the axiom is stated for an arbitrary family of products, which need not obey the other axioms of a theory; `H (some (a, b))` is the state space of the open string from `a` to `b`; a product with one incoming and one outgoing string boundary is a map of tensor products with a single factor. -/
def IsNormalized (H : Option (L × L) → Type u) [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)]
    (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))) : Prop :=
  (∀ (S : OpenClosedBorderedSurface.{u} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ Circle × unitInterval) → Φ S h = LinearMap.id) ∧
    ∀ (a b : L) (S : OpenClosedBorderedSurface.{u} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => some (a, b)) (fun _ => some (a, b)) inc out),
      Nonempty (S.W ≃ₜ unitInterval × unitInterval) → Φ S h = LinearMap.id

end OpenClosedTopologicalFieldTheory
