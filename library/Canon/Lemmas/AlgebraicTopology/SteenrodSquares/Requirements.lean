/-
The requirements that determine the Steenrod squares.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# The requirements that determine the Steenrod squares

The cohomology modulo 2 of a space `X` is `relativeCohomology (ZMod 2) X (ZMod 2) ∅ n`, the
cohomology relative to the empty set.

## Main definitions

* `AlgebraicTopology.IsSuspensionClass x₀ a b`: the class `b` of `S¹ ∧ X` is the suspension of the
  class `a` of `X`.
* `AlgebraicTopology.IsSteenrodSquares Sq`: the operations `Sq` on the cohomology modulo 2 of all
  spaces have the seven properties by which the Steenrod squares are determined.
-/

universe u

open Set Finset

namespace AlgebraicTopology

/-- The class `b` of degree `1 + n` of the reduced suspension `S¹ ∧ X` is the suspension of the
class `a` of degree `n` of the pointed space `(X, x₀)`: the pull-back of `b` to `S¹ × X` is the
cross product of the generator of `H¹(S¹; ℤ/2)` with `a`. -/
def IsSuspensionClass {X : Type u} [TopologicalSpace X] (x₀ : X) {n : ℕ}
    (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n)
    (b : relativeCohomology (ZMod 2) (SmashProduct (ULift.up.{u} (1 : Circle)) x₀) (ZMod 2) ∅
      (1 + n)) : Prop :=
  ∃ e : relativeCohomology (ZMod 2) (ULift.{u} Circle) (ZMod 2) ∅ 1, e ≠ 0 ∧
    relativeCohomology.map (ZMod 2) (ZMod 2) (1 + n)
        ⟨fun p => SmashProduct.mk _ _ p.1 p.2, continuous_quot_mk⟩ (mapsTo_empty _ ∅) b =
      relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
        (relativeCohomology.map (ZMod 2) (ZMod 2) 1 ⟨Prod.fst, continuous_fst⟩ (mapsTo_empty _ ∅) e)
        (relativeCohomology.map (ZMod 2) (ZMod 2) n ⟨Prod.snd, continuous_snd⟩ (mapsTo_empty _ ∅) a)

/-- The seven properties by which the **Steenrod squares** `Sqⁱ : Hⁿ(X; ℤ/2) → Hⁿ⁺ⁱ(X; ℤ/2)` of all
spaces `X` are determined. -/
structure IsSteenrodSquares
    (Sq : ∀ (i : ℕ) {n m : ℕ}, n + i = m → ∀ (X : Type u) [TopologicalSpace X],
      relativeCohomology (ZMod 2) X (ZMod 2) ∅ n → relativeCohomology (ZMod 2) X (ZMod 2) ∅ m) :
    Prop where
  /-- **(1)** `f^* (Sqⁱ b) = Sqⁱ (f^* b)` for a continuous map `f`. -/
  map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (i : ℕ) {n m : ℕ}
    (h : n + i = m) (b : relativeCohomology (ZMod 2) Y (ZMod 2) ∅ n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) m f (mapsTo_empty f ∅) (Sq i h Y b) =
      Sq i h X (relativeCohomology.map (ZMod 2) (ZMod 2) n f (mapsTo_empty f ∅) b)
  /-- **(2)** The squares are additive. -/
  add {X : Type u} [TopologicalSpace X] (i : ℕ) {n m : ℕ} (h : n + i = m)
    (a b : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n) :
    Sq i h X (a + b) = Sq i h X a + Sq i h X b
  /-- **(3)** The Cartan formula `Sqⁱ (a ⌣ b) = ∑ Sqʲ a ⌣ Sqᵏ b`, the sum over `j + k = i`, in the
  direct sum of the cohomology groups. -/
  cup {X : Type u} [TopologicalSpace X] (i : ℕ) {p q : ℕ}
    (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ p)
    (b : relativeCohomology (ZMod 2) X (ZMod 2) ∅ q) :
    DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) ∅) (p + q + i)
        (Sq i rfl X (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) a b)) =
      ∑ j ∈ antidiagonal i, DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) ∅)
        (p + j.1 + (q + j.2))
        (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (Sq j.1 rfl X a) (Sq j.2 rfl X b))
  /-- **(4)** The squares are stable: if `b` is the suspension of `a`, then `Sqⁱ b` is the
  suspension of `Sqⁱ a`. -/
  suspension {X : Type u} [TopologicalSpace X] (x₀ : X) (i : ℕ) {n m : ℕ} (h : n + i = m)
    (h' : 1 + n + i = 1 + m) (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n)
    (b : relativeCohomology (ZMod 2) (SmashProduct (ULift.up.{u} (1 : Circle)) x₀) (ZMod 2) ∅
      (1 + n)) : IsSuspensionClass x₀ a b → IsSuspensionClass x₀ (Sq i h X a) (Sq i h' _ b)
  /-- **(5)** On the classes of degree `i` the square `Sqⁱ` is the cup square. -/
  self {X : Type u} [TopologicalSpace X] {n : ℕ}
    (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n) :
    Sq n rfl X a = relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) a a
  /-- **(5)** On the classes of degree less than `i` the square `Sqⁱ` is zero. -/
  eq_zero_of_lt {X : Type u} [TopologicalSpace X] {i n m : ℕ} (h : n + i = m) (hi : n < i)
    (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n) : Sq i h X a = 0
  /-- **(6)** The square `Sq⁰` is the identity. -/
  zero {X : Type u} [TopologicalSpace X] {n : ℕ}
    (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ n) : Sq 0 rfl X a = a
  /-- **(7)** The square `Sq¹` is the Bockstein homomorphism of `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`: if a
  cochain `z` with values in `ℤ/4` reduces to `a` modulo 2 and its coboundary is `2 b`, then `Sq¹`
  sends the class of `a` to the class of `b`. -/
  bockstein {X : Type u} [TopologicalSpace X] {n : ℕ} (z : singularCochain X (ZMod 4) n)
    (a : relativeCocycles (ZMod 2) X (ZMod 2) ∅ n)
    (b : relativeCocycles (ZMod 2) X (ZMod 2) ∅ (n + 1)) (ha : ∀ σ, a.1 σ = (z σ).cast)
    (hb : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n z σ = 2 * (b.1 σ).cast) :
    Sq 1 rfl X (Submodule.Quotient.mk a) = Submodule.Quotient.mk b

end AlgebraicTopology
