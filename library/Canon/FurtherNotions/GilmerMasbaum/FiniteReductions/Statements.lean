/-
Finite reductions of the quantum representations of surfaces with coloured banded points.
-/
import Canon.FurtherNotions.GilmerMasbaum.MappingClassGroup
import Canon.WRT.IntegralLattice
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Reductions modulo the powers of `1 - ζ`

* `FurtherNotions.GilmerMasbaum.exists_reducedRepresentation`: the extended mapping class group of a
  surface with coloured banded points acts on the lattice of the surface modulo every power of
  `h = 1 - ζ`.
-/

open BordismB WRT WRT.PointStateSpace

noncomputable section

namespace FurtherNotions.GilmerMasbaum

/-- **Reductions of the quantum representation modulo the powers of `h = 1 - ζ`.**  Let `p ≥ 5` be
prime, `A` a primitive `2p`-th root of unity, `ζ = A²`, and `S` a connected closed extended surface
with banded points coloured by even numbers up to `p - 3`.  Let `n` be the dimension over the field
of fractions `K` of `O_p` of the space `V_p` of the surface, and let `S_p` be the lattice spanned
over `O_p` by the vectors of the 3-manifolds without closed components with boundary `S`.

The lattice is free over `O_p` of rank `n`.  The extended mapping class group acts linearly on `V_p`
by mapping cylinders with the strands over the banded points, and every element maps the lattice
onto itself.  For every `N ≥ 1` the quotient `S_p / h^N S_p` is finite and free of rank `n` over
`O_p / h^N O_p`, the images of every basis of the lattice are a basis of it, and the action descends
to a homomorphism into the group of its linear automorphisms; there is only one, as every element of
the quotient is the image of a vector of the lattice.  For `N = 1` and `p ≡ 3 (mod 4)` the ideal
`h O_p` is prime and `O_p / h O_p` is the field with `p` elements.

Catalogue: qt-thm-w-std-gilmer-masbaum-finite-reductions-points

First proved or stated (we believe): Gilmer, Masbaum (2004), Integral lattices in TQFT.
See more: gilmer-masbaum-integral-lattices-tqft p.26
See more: gilmer-masbaum-integral-lattices-tqft p.25 -/
theorem exists_reducedRepresentation (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    let O := integralRing p A
    let V := PointStateSpace p A P
    let Λ := lattice p A P
    let n := Module.finrank (coefficientField p A) (rationalForm p A P)
    Module.Finite (coefficientField p A) (rationalForm p A P) ∧
    Nonempty (Module.Basis (Fin n) O Λ) ∧
    ∃ ρ : extendedMappingClassGroup P →* (V ≃ₗ[ℂ] V),
      StatementNotions.IsRibbonQuantumRepresentation p A P ρ ∧
      (∀ φ, ρ φ '' (rationalForm p A P : Set V) = rationalForm p A P ∧ ρ φ '' (Λ : Set V) = Λ) ∧
      ∃ h : O, (h : ℂ) = 1 - (A : ℂ) ^ 2 ∧ ∀ N : ℕ, 1 ≤ N →
        let I := Ideal.span {h ^ N}
        let Q := Λ ⧸ I • (⊤ : Submodule O Λ)
        Finite Q ∧ Module.Free (O ⧸ I) Q ∧ Module.finrank (O ⧸ I) Q = n ∧
        (∀ (ι : Type) (b : Module.Basis ι O Λ), ∃ b' : Module.Basis ι (O ⧸ I) Q,
          ∀ i, b' i = Submodule.Quotient.mk (b i)) ∧
        (∃ ρ' : extendedMappingClassGroup P →* (Q ≃ₗ[O ⧸ I] Q),
          ∀ (φ : extendedMappingClassGroup P) (x y : Λ), ρ φ (x : V) = y →
            ρ' φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        (N = 1 → p % 4 = 3 → I.IsPrime ∧ Nonempty (O ⧸ I ≃+* ZMod p)) :=
  sorry

end FurtherNotions.GilmerMasbaum
