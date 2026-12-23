/-
The bulk product of a two-dimensional open-closed topological field theory: the product of the
closed pants.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The bulk product

The closed pants is the sphere with three holes, all three boundary circles closed string
boundaries, two of them incoming and one outgoing.  Its product in an open-closed topological
field theory is a bilinear map on the bulk states, the bulk product.

* `OpenClosedTopologicalFieldTheory.IsBulkProduct H G Φ C`: the bilinear map `C` is the bulk
  product of the family of products `Φ` on the graded state spaces `H`.

The model of the closed pants is the closed disc of radius `4` in the plane with the open unit
discs around `2` and `-2` taken out.
-/

open TensorProduct
open scoped Manifold ContDiff

universe u w

namespace OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The **bulk product**, or closed product, of an open-closed topological field theory is the
bilinear map `C` of the bulk states which the theory gives to the closed pants with some
enumeration of its string boundaries, and it has degree zero.

`C` is the bulk product of the products `Φ` on the graded spaces `H` when for every surface `S`
which is homeomorphic to the disc with two holes and whose string boundaries, as enumerated, are
two incoming closed ones and one outgoing closed one, `Φ S` carries `x₁ ⊗ x₂` to `C x₁ x₂`, and
`C` carries states of degrees `e` and `f` to a state of degree `e + f`.  The condition on the
surface leaves no room for other string boundaries or for boundary-sector curves, as it has
three boundary circles.

For a theory `T` one takes `T.H`, `T.grading` and `T.Φ`.  A map `C` with this property is then
unique, and it has degree zero as soon as it is the product of one pants.

See more: lazaroiu-open-closed-tft-2d p.10
See more: lazaroiu-open-closed-tft-2d p.10
Convention: stated for any family of products `Φ` on graded spaces `H`; for a theory take its `H`, `grading`, `Φ`. The closed pants: a surface homeomorphic to a disc with two holes, with two incoming and one outgoing closed string, in every enumeration. `H none` is the bulk space. Degree zero is a clause. -/
def IsBulkProduct (H : Option (L × L) → Type u) [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] (G : ∀ s, SuperVectorSpace ℂ (H s))
    (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{u} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j)))
    (C : H none →ₗ[ℂ] H none →ₗ[ℂ] H none) : Prop :=
  (∀ (S : OpenClosedBorderedSurface.{u} L) (inc : Fin 2 → Fin S.n) (out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ
        ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1))) →
        ∀ x : Fin 2 → H none,
          PiTensorProduct.subsingletonEquiv (0 : Fin 1) (Φ S h (⨂ₜ[ℂ] i, x i)) =
            C (x 0) (x 1)) ∧
    ∀ e f : ZMod 2, ∀ x ∈ (G none).part e, ∀ y ∈ (G none).part f,
      C x y ∈ (G none).part (e + f)

end OpenClosedTopologicalFieldTheory
