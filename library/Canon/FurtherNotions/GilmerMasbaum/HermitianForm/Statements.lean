/-
The integral Hermitian form on the lattices of Gilmer and Masbaum.
-/
import Canon.FurtherTheorems.IntegralForm
import Canon.WRT.IntegralLattice
import Canon.WRT.MappingClassOperator

/-!
# The Hermitian form on the lattice `S_p`

* `FurtherNotions.GilmerMasbaum.hermitianForm_integral_and_invariant`: the Hermitian form of the `SO(3)`
  theory, rescaled, is integral on the lattice of a connected surface, and the extended
  mapping class group preserves it.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace FurtherTheorems.IntegralForm

namespace FurtherNotions.GilmerMasbaum

/-- **The integral Hermitian form on the Gilmer–Masbaum lattice and its invariance.**  Let `p` be an
odd prime, `A` a primitive `2p`-th root of unity and `S` a connected closed extended surface with
banded points coloured by even numbers up to `p - 3`.  The inverse `𝒟` of the invariant of the
3-sphere lies in `O_p`, and the space `V_p` of the surface carries exactly one nonsingular Hermitian
form `⟨ , ⟩` with `⟨[N₁], [N₂]⟩ = ⟨N₁ ∪ -N₂⟩`.  Put `(x, y) = 𝒟 ⟨x, y⟩`, and let `S_p` be the
lattice spanned over `O_p` by the vectors of the connected 3-manifolds with boundary `S`.

1. The form `( , )` is Hermitian, and `(x, y)` lies in `O_p` for all `x` and `y` in `S_p`.
2. For an orientation-preserving diffeomorphism `f` of `S` that preserves the banded points and an
   integer `n`, the operator `ρ` of the extended mapping class `(f, n)` exists and is unique, and
   `(ρ x, ρ y) = (x, y)` for all `x` and `y` in `S_p`.

Catalogue: qt-thm-w-std-gilmer-masbaum-hermitian-form

First proved or stated (we believe): Gilmer, Masbaum, van Wamelen (2002), Integral bases for TQFT modules and unimodular representations of mapping class groups.
See more: gmw-integral-bases-tqft p.11
See more: gmw-integral-bases-tqft p.10
Convention: of the two roots `±κ` of the source's equation the theory has the one with `⟨S³⟩ = (A² - A⁻²) / (i √p)`; the other root changes the vectors and the form by signs only. -/
theorem hermitianForm_integral_and_invariant (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    sphereInv p A ∈ integralRing p A ∧ (∃! B₀, IsPairingForm p A P B₀) ∧
    ∀ B₀ B, IsPairingForm p A P B₀ → B = sphereInv p A • B₀ → B.flip.IsSymm ∧
      (∀ x ∈ connectedLattice p A P, ∀ y ∈ connectedLattice p A P, B x y ∈ integralRing p A) ∧
      ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : S.surface.orientation.Preserves S.surface.orientation f), P.IsPreserved f →
        ∀ n : ℤ, (∃! T, IsMappingClassOperator p A P f hf n T) ∧
          ∀ T, IsMappingClassOperator p A P f hf n T →
            ∀ x ∈ connectedLattice p A P, ∀ y ∈ connectedLattice p A P, B (T x) (T y) = B x y :=
  sorry

end FurtherNotions.GilmerMasbaum
