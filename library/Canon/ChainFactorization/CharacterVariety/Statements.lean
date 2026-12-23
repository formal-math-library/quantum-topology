/-
The quantum Frobenius for character varieties and their Azumaya property.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.ChainFactorization.CharacterVariety.AzumayaOver
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.ChainFactorization.RootOfUnityAssumption
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# Quantum character varieties at roots of unity

The central embeddings of the classical character varieties and the Azumaya property of the
quantised character variety of a closed surface.
-/

noncomputable section

open CategoryTheory QuantumGroup

namespace ChainFactorization

open ClassicalCharacterVariety ShortProofs

/-- **The quantum Frobenius central embedding for quantum character varieties**
(Ganev–Jordan–Safronov): for `(G, q)` satisfying the standing assumption, the quantum Frobenius
induces (a) an injective algebra map of `O(G ^ (2 g))` into the centre of the moduli algebra of
`S°` and (b) an injective algebra map of `O(Ch_G S)` into the centre of the quantised character
variety of `S`.

The standing assumption is read as printed, `G` a product of general linear and simple groups
and `ℓ` above `1` as in the source's section on roots of unity; the braiding of `Rep_q(G)` may be
given by any data `D` for which the braiding of the small quantum group is factorisable.  Every such
`(G, q)` has the standard data of the source (`ShortProofs.exists_isStandardBraiding`), and with
these it is factorisable (`ShortProofs.IsStandardBraiding.isFactorisableBraiding`).

Catalogue: qt-thm-w-quantum-frobenius-central-embedding-for-quantum
First proved or stated (we believe): Ganev, Jordan, Safronov (2019), The quantum Frobenius for character varieties and multiplicative quiver varieties [preprint, published 2024]; Varagnolo, Vasserot (2010), Double affine Hecke algebras at roots of unity [GL_n, torus minus a disc]. -/
theorem exists_frobenius_central_embedding {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (D : RibbonDatum G ℂ q) (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (g : ℕ) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
      IsFrobeniusMap D g Fr ∧ Function.Injective Fr ∧
        Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) ∧
        ∃ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
          IsReducedFrobeniusMap D g FrS ∧ Function.Injective FrS ∧
            FrS.range ≤ Subalgebra.center ℂ (quantumCharacterVariety D g) := by
  sorry

/-- **The Azumaya property of quantum character varieties of closed surfaces at roots of unity**
(Ganev–Jordan–Safronov): let `G` be a connected reductive group and `q` a root of unity that satisfy
the standing assumption, and `D` the standard data of the braiding of `Rep_q(G)`.  Via the quantum
Frobenius the centre of the quantised character variety `A_S` is `O(Ch_G S)`, over which it is a
finitely generated module; the good locus is open, and `A_S` is Azumaya over it.

The standing assumption is contained in `IsStandardBraiding`: standard data exist exactly for the
pairs that satisfy it (`ShortProofs.exists_isStandardBraiding_iff`), so that `G` is a product of
general linear and simple groups, and the order `ℓ` of `q` is above `1`, as in the source's section
on roots of unity. They are unique up to an automorphism of the weight lattice
(`ShortProofs.IsStandardBraiding.exists_addEquiv`), and the braiding of the small quantum group is
then factorisable (`ShortProofs.IsStandardBraiding.isFactorisableBraiding`). The algebra `A_S` is
the Hamiltonian reduction along the quantum moment map at the counit
(`FurtherNotions.MomentReduction.isHamiltonianReduction`).

Catalogue: qt-thm-w-azumaya-property-of-quantum-character-varieties
First proved or stated (we believe): Ganev, Jordan, Safronov (2019), The quantum Frobenius for character varieties and multiplicative quiver varieties. -/
theorem exists_frobenius_isAzumaya_good_locus {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (D : RibbonDatum G ℂ q) (hD : IsStandardBraiding D) (g : ℕ) :
    ∃ (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g)
      (hc : ∀ (z : CoordinateRing (ClassicalFunctions G) g) (a : quantumCharacterVariety D g),
        FrS.toRingHom z * a = a * FrS.toRingHom z),
      IsReducedFrobeniusMap D g FrS ∧ Function.Injective FrS ∧
      FrS.range = Subalgebra.center ℂ (quantumCharacterVariety D g) ∧
      IsOpen (goodLocus (ClassicalFunctions G) g) ∧
      (letI := FrS.toRingHom.toAlgebra' hc
      Module.Finite (CoordinateRing (ClassicalFunctions G) g) (quantumCharacterVariety D g) ∧
        Algebra.IsAzumayaOver (CoordinateRing (ClassicalFunctions G) g)
          (quantumCharacterVariety D g) (goodLocus (ClassicalFunctions G) g)) := by
  sorry

end ChainFactorization

end
