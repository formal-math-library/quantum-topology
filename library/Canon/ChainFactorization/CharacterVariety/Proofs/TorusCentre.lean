/-
The Azumaya theorem for quantum character varieties, reduced to the centre for the torus.
-/
import Canon.ChainFactorization.CharacterVariety.Proofs.GoodLocusReduction
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Fibre
import Canon.Lemmas.StatementNotions.CentreHigher.Proofs.Centre

/-!
# The Azumaya property on the good locus, up to the centre for the torus

All clauses of `ChainFactorization.exists_frobenius_isAzumaya_good_locus` hold for every genus other
than one.  For the torus the one open clause is that every central element of the quantised
character variety is a function on the character variety.

* `ShortProofs.CharacterVariety.exists_isAzumaya_good_locus_of_center_torus`.
-/

open TensorProduct QuantumGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace ShortProofs.CharacterVariety

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The conclusion of the Azumaya theorem for a surface of genus `g` holds if, for the torus, the
centre of the quantised character variety consists of functions on the character variety.

Route: `exists_isAzumaya_good_locus_of_clauses` with the injectivity
`StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap`, the centre
`StatementNotions.CentreHigher.center_le_range` for `g ≠ 1`, the finiteness
`StatementNotions.QuantumReduction.moduleFinite_quantumCharacterVariety` and the good locus
`StatementNotions.AzumayaFibre.isAzumaya_of_mem_goodLocus`. -/
theorem exists_isAzumaya_good_locus_of_center_torus (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (g : ℕ)
    (hcenter : g = 1 → ∀ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ]
      quantumCharacterVariety D g, IsReducedFrobeniusMap D g FrS →
        Subalgebra.center ℂ (quantumCharacterVariety D g) ≤ FrS.range) :
    ∃ (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g)
      (hc : ∀ (z : CoordinateRing (ClassicalFunctions G) g) (a : quantumCharacterVariety D g),
        FrS.toRingHom z * a = a * FrS.toRingHom z),
      IsReducedFrobeniusMap D g FrS ∧ Function.Injective FrS ∧
      FrS.range = Subalgebra.center ℂ (quantumCharacterVariety D g) ∧
      IsOpen (goodLocus (ClassicalFunctions G) g) ∧
      (letI := FrS.toRingHom.toAlgebra' hc
      Module.Finite (CoordinateRing (ClassicalFunctions G) g) (quantumCharacterVariety D g) ∧
        ∀ x ∈ goodLocus (ClassicalFunctions G) g,
          ∀ p : PrimeSpectrum (CoordinateRing (ClassicalFunctions G) g), p.asIdeal ≤ x.asIdeal →
            IsAzumaya (Localization.AtPrime p.asIdeal)
              (Localization.AtPrime p.asIdeal ⊗[CoordinateRing (ClassicalFunctions G) g]
                quantumCharacterVariety D g)) := by
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hinj (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g) :
      IsReducedFrobeniusMap D g FrS → Function.Injective FrS :=
    StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb g
  refine exists_isAzumaya_good_locus_of_clauses hGq hb g hinj (fun FrS hFrS => ?_)
    (fun _ hc hFrS => StatementNotions.QuantumReduction.moduleFinite_quantumCharacterVariety
      hGq.isFrobeniusOrder hb hc hFrS)
    fun FrS hc hFrS => StatementNotions.AzumayaFibre.isAzumaya_of_mem_goodLocus hGq hD hFrS hc
      (hinj FrS hFrS)
  by_cases hg : g = 1
  · exact hcenter hg FrS hFrS
  · exact StatementNotions.CentreHigher.center_le_range hGq hD hg hFrS

end ShortProofs.CharacterVariety

end
