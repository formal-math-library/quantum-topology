/-
p-DG algebras.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GradedMonoid

/-!
# p-DG algebras

A p-DG algebra is a `ℤ`-graded algebra with a derivation, homogeneous of a fixed degree, whose
`p`-th iterate is zero.  For `p = 2` in characteristic two these are differential graded algebras.

## Main definitions

* `PDG.IsLeibniz`: a linear endomorphism of an algebra, not necessarily commutative, is a
  derivation.
* `PDG.IsPDGAlgebra`: a graded algebra with a p-DG differential.
-/

namespace PDG

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- A linear map `D : A → A` is a derivation of the algebra `A`: `D (a b) = D a b + a D b`.

See more: khovanov-qi-approach-categorification-some p.14
Convention: Mathlib's `Derivation` asks for a commutative algebra; here `A` is any algebra. -/
def IsLeibniz (D : A →ₗ[k] A) : Prop :=
  ∀ a b, D (a * b) = D a * b + a * D b

/-- The family `𝒜` of submodules and the linear map `D` make the `k`-algebra `A` a p-DG algebra
with differential of degree `δ`: `A` is the direct sum of the pieces `𝒜 i`, the unit has degree
`0` and degrees add under multiplication, `D` is a derivation taking the piece of degree `i` into
that of degree `i + δ`, and `D` composed `p` times with itself is zero.

See more: khovanov-qi-approach-categorification-some p.14
Convention: the source has `k` a field of characteristic `p > 0` and `δ = 2`; here `k` is any commutative ring, `p` any number and `δ` any degree, as the source allows for `δ` on p.3. -/
structure IsPDGAlgebra (p : ℕ) (δ : ℤ) (𝒜 : ℤ → Submodule k A) (D : A →ₗ[k] A) : Prop where
  /-- The algebra is graded. -/
  graded : SetLike.GradedMonoid 𝒜
  /-- The algebra is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal 𝒜
  /-- The differential is a derivation. -/
  leibniz : IsLeibniz D
  /-- The differential has degree `δ`. -/
  map_mem : ∀ i, ∀ a ∈ 𝒜 i, D a ∈ 𝒜 (i + δ)
  /-- The differential is `p`-nilpotent. -/
  pow_eq_zero : D ^ p = 0

end PDG
