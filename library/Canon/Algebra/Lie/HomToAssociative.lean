import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Algebra.Defs

/-!
# Lie homomorphisms from a Lie algebra into an associative algebra

A linear map from a Lie algebra into an associative algebra is a Lie homomorphism when it sends
the bracket to the commutator. The tests identify such maps with Lie algebra maps into the
commutator Lie algebra, and with algebra maps out of the universal enveloping algebra.
-/

universe u v w

namespace LinearMap

variable {A : Type u} {𝔫 : Type v} {B : Type w} [CommRing A] [LieRing 𝔫] [LieAlgebra A 𝔫]
  [Ring B] [Algebra A B]

/-- An `A`-linear map `φ` from a Lie algebra `𝔫` over a commutative ring `A` into an associative
unital `A`-algebra `B` is a Lie homomorphism when it sends each bracket to the commutator of the
images: `φ ⁅x, y⁆ = φ x * φ y - φ y * φ x`.

The ring `A` is any commutative ring.
See more: hazewinkel-formal-groups p.52 -/
def IsLieHom (φ : 𝔫 →ₗ[A] B) : Prop :=
  ∀ x y : 𝔫, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x

end LinearMap
