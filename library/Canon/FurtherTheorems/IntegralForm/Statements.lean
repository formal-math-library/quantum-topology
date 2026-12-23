import Canon.FurtherTheorems.IntegralForm
import Canon.WRT.IntegralLattice
import Canon.WRT.MappingClassOperator

/-!
# The mapping class group preserves the integral Hermitian form

* `FurtherTheorems.IntegralForm.hermitianForm_invariant`: the operators of the extended mapping
  classes are isometries of the integral Hermitian form of the `SO(3)` theory.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

namespace FurtherTheorems.IntegralForm

/-- **The extended mapping class group preserves the integral Hermitian form.**  Let `p` be an odd
prime, `A` a primitive `2p`-th root of unity and `S` a connected closed extended surface with banded
points of colours up to `p - 2`.  There is one Hermitian form `( , )` on `V_p` with
`([N₁], [N₂]) = 𝒟 ⟨N₁ ∪ -N₂⟩`, and its values on the lattice `S_p`, spanned by the vectors of the
connected 3-manifolds with boundary `S`, lie in `O_p`.  For an orientation-preserving diffeomorphism
`f` of `S` that preserves the banded points and an integer `n`, the operator `ρ` of the extended
mapping class `(f, n)` exists and is unique, it maps `S_p` onto itself, and `(ρ x, ρ y) = (x, y)`.

Catalogue: qt-thm-w-part-gilmer-masbaum-integral-tqft-2

See more: gmw-integral-bases-tqft p.11 -/
theorem hermitianForm_invariant (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S) (hP : ∀ i, P.colour i + 2 ≤ p) :
    (∃! B, IsHermitianForm p A P B) ∧ ∀ B, IsHermitianForm p A P B →
      (∀ x ∈ connectedLattice p A P, ∀ y ∈ connectedLattice p A P, B x y ∈ integralRing p A) ∧
      ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : S.surface.orientation.Preserves S.surface.orientation f), P.IsPreserved f →
        ∀ n : ℤ, (∃! T, IsMappingClassOperator p A P f hf n T) ∧
          ∀ T, IsMappingClassOperator p A P f hf n T →
            T '' (connectedLattice p A P : Set (PointStateSpace p A P)) = connectedLattice p A P ∧
              ∀ x y, B (T x) (T y) = B x y :=
  sorry

end FurtherTheorems.IntegralForm
