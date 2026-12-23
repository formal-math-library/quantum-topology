/-
The integral lattices of surfaces whose banded points may have odd colours.
-/
import Canon.FurtherNotions.GilmerMasbaum.OddColours
import Canon.WRT.MappingClassOperator
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The integral lattices for odd colours

* `FurtherNotions.GilmerMasbaum.lattice_free_and_invariant`: the lattice of a connected surface with
  banded points of any colours of even sum is free, its bases are bases of the space of the theory,
  and the extended mapping classes preserve it.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

namespace FurtherNotions.GilmerMasbaum

/-- **The integral lattice of a surface whose banded points may have odd colours.**  Let `p` be an
odd prime and `A` a primitive `2p`-th root of unity; with `ζ = A²` this is `A = -ζ^((p+1)/2)`.  Let
`S` be a connected closed extended surface with banded points of colours up to `p - 2` and of even
sum, and let `S_p` be the `O_p`-submodule of `V_p` spanned by the vectors of the 3-manifolds without
closed components with boundary `S`.

* If `p ≥ 5`, then `S_p` is a free `O_p`-module, its rank is that of the free `O_p[1/p]`-module
  `V_p`, and every basis of `S_p` over `O_p` is a basis of `V_p` over `O_p[1/p]`, and over the field
  of fractions `K` a basis of `V_p ⊗ K`.
* For an orientation-preserving diffeomorphism `f` of `S` that preserves the banded points with
  their colours, and an integer `n`, the operator `ρ_p` of the extended mapping class `(f, n)`
  exists and is unique, and it maps `S_p` onto itself.

Catalogue: qt-thm-w-std-gilmer-masbaum-odd-colours

First proved or stated (we believe): Gilmer (2004), Integrality for TQFTs; Gilmer, Masbaum (2004), Integral lattices in TQFT.
See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.18
See more: gmw-integral-bases-tqft p.11 -/
theorem lattice_free_and_invariant (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S) (hP : ∀ i, P.colour i + 2 ≤ p)
    (hs : Even (∑ i, P.colour i)) :
    (5 ≤ p →
      Module.Free (integralRing p A) (lattice p A P) ∧
      Module.Finite (integralRing p A) (lattice p A P) ∧
      Module.Free (localizedRing p A) (localizedForm p A P) ∧
      Module.finrank (integralRing p A) (lattice p A P) =
        Module.finrank (localizedRing p A) (localizedForm p A P) ∧
      ∀ (n : ℕ) (b : Module.Basis (Fin n) (integralRing p A) (lattice p A P)),
        (∃ b' : Module.Basis (Fin n) (localizedRing p A) (localizedForm p A P),
          ∀ i, (b' i : PointStateSpace p A P) = b i) ∧
        ∃ b' : Module.Basis (Fin n) (coefficientField p A) (rationalForm p A P),
          ∀ i, (b' i : PointStateSpace p A P) = b i) ∧
    ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf : S.surface.orientation.Preserves S.surface.orientation f), P.IsPreserved f →
      ∀ n : ℤ, (∃! T, IsMappingClassOperator p A P f hf n T) ∧
        ∀ T, IsMappingClassOperator p A P f hf n T →
          T '' (lattice p A P : Set (PointStateSpace p A P)) = lattice p A P :=
  sorry

end FurtherNotions.GilmerMasbaum
