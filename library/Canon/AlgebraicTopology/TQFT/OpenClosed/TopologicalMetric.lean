/-
The bulk and boundary topological metrics of a two-dimensional open-closed topological field
theory: the products of the cylinder and of the half-strip with incoming string boundaries.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Topological metrics

The cylinder with two incoming closed string boundaries and the half-strip with two incoming
open string boundaries give bilinear forms on the bulk and on the boundary states.

* `OpenClosedTopologicalFieldTheory.IsTopologicalMetric H Φ η ρ`: the forms `η` and `ρ` are the
  bulk and the boundary metrics of the family of products `Φ` on the state spaces `H`.
-/

open TensorProduct
open scoped Manifold ContDiff

universe u w

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The **topological metrics** of an open-closed topological field theory: the bulk metric `η`,
a bilinear form on the bulk states which the theory gives to the cylinder, and for all labels
`a`, `b` the boundary metric `ρ a b`, which the theory gives to the half-strip and which pairs
the states of the string from `b` to `a` with those of the string from `a` to `b`.

The cylinder is a surface homeomorphic to `circle × [0, 1]` with two incoming closed string
boundaries, the half-strip one homeomorphic to `[0, 1] × [0, 1]` with two incoming open string
boundaries, of which the first runs from a curve labelled `b` to one labelled `a` and the second
from `a` to `b`.  There is no outgoing string boundary, so the product is a number.

For a theory `T` one takes `T.H` and `T.Φ`.

See more: lazaroiu-open-closed-tft-2d p.12
See more: lazaroiu-open-closed-tft-2d p.12
Convention: stated for any family of products `Φ` on spaces `H`; for a theory take its `H`, `Φ`. `H (some (a, b))` is the string from `a` to `b`, so the source's `ρ(ab) : H_ab × H_ba → ℂ` is `ρ a b` on `H (some (b, a))` and `H (some (a, b))`. The empty tensor product is read as `ℂ`. -/
def IsTopologicalMetric (H : Option (L × L) → Type u) [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)]
    (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j)))
    (η : H none →ₗ[ℂ] H none →ₗ[ℂ] ℂ)
    (ρ : ∀ a b : L, H (some (b, a)) →ₗ[ℂ] H (some (a, b)) →ₗ[ℂ] ℂ) : Prop :=
  (∀ (S : OpenClosedBorderedSurface.{u} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ Circle × unitInterval) → ∀ x : Fin 2 → H none,
        PiTensorProduct.isEmptyEquiv (Fin 0) (Φ S h (⨂ₜ[ℂ] i, x i)) = η (x 0) (x 1)) ∧
    ∀ (a b : L) (S : OpenClosedBorderedSurface.{u} L) (inc : Fin 2 → Fin S.n)
      (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S ![some (b, a), some (a, b)] (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ unitInterval × unitInterval) →
        ∀ x : ∀ i, H (![some (b, a), some (a, b)] i),
          PiTensorProduct.isEmptyEquiv (Fin 0) (Φ S h (⨂ₜ[ℂ] i, x i)) = ρ a b (x 0) (x 1)

end OpenClosedTopologicalFieldTheory
