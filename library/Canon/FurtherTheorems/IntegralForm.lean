/-
The Hermitian forms on the spaces of the SO(3) theory: the form by gluing and its integral multiple.
-/
import Canon.WRT.BandedPoints
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The Hermitian forms of the `SO(3)` theory

Two 3-manifolds `N₁` and `N₂` with boundary one surface glue to the closed manifold `N₁ ∪ -N₂`.
Its invariant is a nonsingular Hermitian form `⟨ , ⟩` on the space `V_p` of the surface.  The form
`( , ) = 𝒟 ⟨ , ⟩`, where `𝒟⁻¹` is the invariant of the 3-sphere, has integral values on the lattice
`S_p`.

A point of colour `c` of the surface is `c` parallel points with a Jones–Wenzl idempotent, which
kills turnbacks.  So a 3-manifold with a coloured graph is a combination of 3-manifolds with tangles
which is orthogonal to all turnbacks, and on these combinations the form is given by the gluing.

## Main definitions

* `FurtherTheorems.IntegralForm.IsPairingForm p A P B`: the form `B` on `V_p` is `⟨ , ⟩`.
* `FurtherTheorems.IntegralForm.sphereInv p A`: the number `𝒟`.
* `FurtherTheorems.IntegralForm.IsHermitianForm p A P B`: the form `B` on `V_p` is `( , )`.
-/

open BordismB

noncomputable section

namespace FurtherTheorems.IntegralForm

open WRT WRT.PointStateSpace

variable (p : ℕ) (A : ℂˣ) {S : ExtendedSurface}

/-- The number `z` is a value of the pairing `∑ c̄_k θ_p(F ∪ -G_k)` of the 3-manifold `F` and the
combination `a = ∑ c_k G_k` of 3-manifolds with the same boundary. -/
def IsPairingValue {P : BandedPoints S} (F : PointFilling P) (a : PointFilling P →₀ ℂ) (z : ℂ) :
    Prop :=
  ∃ v : PointFilling P → ℂ,
    (∀ G ∈ a.support, F.IsGluedValue p A G.2.1.reverse G.2.2.1 (v G)) ∧
      z = a.sum fun G c => starRingEnd ℂ c * v G

/-- The form `B` on the space `V_p` of the surface with coloured banded points `P` is the
**Hermitian form** `⟨ , ⟩` of the `SO(3)` theory: it is linear in the first variable,
conjugate-linear in the second, Hermitian and nonsingular, and

`⟨[N₁], [N₂]⟩ = ⟨N₁ ∪ -N₂⟩`

for 3-manifolds `N₁` and `N₂` with coloured graphs and with boundary the surface, where `-N₂` has
the opposite orientation and weight.  A coloured graph stands here for a combination of tangles
which pairs to zero with every tangle that turns back at a cable.

See more: gmw-integral-bases-tqft p.8
Convention: a graph that ends at a point of colour `c` is, by the Jones–Wenzl idempotent there, a combination of tangles orthogonal to the turnbacks; these give all vectors for colours up to `p - 2`; for colours `0` and `1` every tangle is one; meant for odd `p` and `A` a primitive `2p`-th root of unity. -/
def IsPairingForm (P : BandedPoints S)
    (B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  B.flip.IsSymm ∧ B.Nondegenerate ∧
    ∀ a : PointFilling P →₀ ℂ,
      (∀ T : PointFilling P, T.HasTurnback → ∀ z, IsPairingValue p A T a z → z = 0) →
      ∀ (F : PointFilling P) (z : ℂ), IsPairingValue p A F a z →
        B (mk p A F) (a.sum fun G c => c • mk p A G) = z

/-- The number `𝒟 = ⟨S³⟩⁻¹` of the `SO(3)` theory, the inverse of the invariant `η` of the 3-sphere
with weight zero and no link: `𝒟 = i √p / (A² - A⁻²)`.

See more: gmw-integral-bases-tqft p.9
Convention: the source's formula at its root `A`, for every unit `A`; meant for odd `p` and `A` a primitive `2p`-th root of unity, where `η ≠ 0`. -/
def sphereInv : ℂ :=
  (eta p A)⁻¹

/-- The form `B` on the space `V_p` of the surface with coloured banded points `P` is the
**Hermitian form** `( , )` of the `SO(3)` theory, scaled to be integral on the lattice `S_p`: it is
the multiple `( , ) = 𝒟 ⟨ , ⟩` of the Hermitian form `⟨ , ⟩` of the theory by the inverse `𝒟` of the
invariant of the 3-sphere, so that

`([N₁], [N₂]) = 𝒟 ⟨N₁ ∪ -N₂⟩`.

See more: gmw-integral-bases-tqft p.10
See more: gmw-integral-bases-tqft p.9
See more: gmw-integral-bases-tqft p.8
Convention: a graph that ends at a point of colour `c` is, by the Jones–Wenzl idempotent there, a combination of tangles orthogonal to the turnbacks; these give all vectors for colours up to `p - 2`; for colours `0` and `1` every tangle is one; meant for odd `p` and `A` a primitive `2p`-th root of unity. -/
def IsHermitianForm (P : BandedPoints S)
    (B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  ∃ B₀, IsPairingForm p A P B₀ ∧ B = sphereInv p A • B₀

end FurtherTheorems.IntegralForm
