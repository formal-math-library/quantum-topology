import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Ad-invariant bilinear forms on a Lie algebra

A bilinear form on a Lie algebra is ad-invariant when every adjoint map `ad z = ⁅z, ·⁆` is
skew-adjoint for it. The tests identify the notion with Mathlib's `LinearMap.BilinForm.lieInvariant`
for the adjoint module, give the form `⟨⁅x, z⁆, y⟩ = ⟨x, ⁅z, y⁆⟩`, and treat the Killing form.
-/

universe u v

namespace LinearMap.BilinForm

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A bilinear form `B` on a Lie algebra `L` over a commutative ring `R` is ad-invariant when
`B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0` for all `x`, `y`, `z`: each adjoint map `ad z = ⁅z, ·⁆` is
skew-adjoint for `B`.

The ring `R` is any commutative ring; the complex numbers are one case.
See more: cdm-vassiliev-book p.464 -/
def IsAdInvariant (B : LinearMap.BilinForm R L) : Prop :=
  ∀ x y z : L, B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0

end LinearMap.BilinForm
