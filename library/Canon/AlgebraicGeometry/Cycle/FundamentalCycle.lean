import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace PrimeSpectrum

variable (A : Type*) [CommRing A]

/-- The multiplicity `ℓ(𝒪_{X,η_C})` of `X = Spec A` along an irreducible component `C`: the
length of the local ring `A_𝔭` as a module over itself, where `𝔭 = vanishingIdeal C` is the
prime ideal of the generic point `η_C` of `C`. It is `⊤` only when that length is infinite,
which does not happen for noetherian `A`.

See more: M. (rest of the citation unavailable).
Catalogue: nt-def-cycle-of-special-fibre. -/
noncomputable def componentMultiplicity (C : irreducibleComponents (PrimeSpectrum A)) : ℕ∞ :=
  haveI : (vanishingIdeal (C : Set (PrimeSpectrum A))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp C.2.1
  Module.length (Localization.AtPrime (vanishingIdeal (C : Set (PrimeSpectrum A))))
    (Localization.AtPrime (vanishingIdeal (C : Set (PrimeSpectrum A))))

/-- The top-dimensional cycle `Σ_C ℓ(𝒪_{X,η_C}) [C]` of `X = Spec A`, for a noetherian ring
`A`, as a finitely supported function `irreducibleComponents X →₀ ℤ` on the irreducible
components of `X`. A component `C` with `dim C = dim X` (`dim C = ringKrullDim (A ⧸ 𝔭_C)`)
has coefficient `componentMultiplicity A C`; lower-dimensional components have coefficient `0`.
For equidimensional `X` (the source's case) every component contributes.

See more: M. (rest of the citation unavailable).
Catalogue: nt-def-cycle-of-special-fibre. -/
noncomputable def topDimensionalCycle [IsNoetherianRing A] :
    irreducibleComponents (PrimeSpectrum A) →₀ ℤ :=
  haveI : Finite (irreducibleComponents (PrimeSpectrum A)) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  Finsupp.ofSupportFinite
    (fun C ↦
      if ringKrullDim (A ⧸ vanishingIdeal (C : Set (PrimeSpectrum A))) = ringKrullDim A then
        ((componentMultiplicity A C).toNat : ℤ)
      else 0)
    (Set.toFinite _)

/-- The cycle of the special fibre: for an `𝒪`-algebra `R` (noetherian) and `ϖ ∈ 𝒪`, the
top-dimensional cycle `Z(R/ϖ) = Σ_C ℓ(𝒪_{X,η_C}) [C]` of `X = Spec (R ⧸ ϖR)`, an element of
`irreducibleComponents X →₀ ℤ`, the finitely supported integer-valued functions on the
irreducible components of `X`. The source's case is `𝒪` the ring of integers of a finite
extension of `ℚ_p` with uniformiser `ϖ` and `R` a complete local noetherian `𝒪`-algebra, where
`R/ϖ` is equidimensional.

See more: M. (rest of the citation unavailable).
Catalogue: nt-def-cycle-of-special-fibre. -/
noncomputable def specialFibreCycle {𝒪 : Type*} [CommRing 𝒪] (ϖ : 𝒪) (R : Type*) [CommRing R]
    [Algebra 𝒪 R] [IsNoetherianRing R] :
    irreducibleComponents (PrimeSpectrum (R ⧸ Ideal.span {algebraMap 𝒪 R ϖ})) →₀ ℤ :=
  topDimensionalCycle (R ⧸ Ideal.span {algebraMap 𝒪 R ϖ})

end PrimeSpectrum
