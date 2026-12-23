/-
The Azumaya theorem for quantum character varieties, reduced to the centre for the torus.
-/
import Canon.ChainFactorization.CharacterVariety.Proofs.GoodLocusReduction
import Canon.Lemmas.StatementNotions.CentreHigher.Proofs.Centre

/-!
# The Azumaya property from the centre for the torus

All clauses of `ChainFactorization.exists_frobenius_isAzumaya_good_locus` hold for every surface,
with one exception: for the torus it remains to see that the centre of the quantised character
variety has no other elements than the values of the quantum Frobenius.

* `ShortProofs.CharacterVariety.exists_isAzumaya_good_locus_of_center_le`: the reduction.
-/

open TensorProduct QuantumGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace ShortProofs.CharacterVariety

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The conclusion of the Azumaya theorem for a surface of genus `g` follows if, for `g = 1`, every
central element is a value of the quantum Frobenius.

Route: `exists_isAzumaya_good_locus_of_clauses`, with
`StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap` for the injectivity,
`StatementNotions.CentreHigher.center_le_range` for the centre when `g ≠ 1`,
`StatementNotions.QuantumReduction.moduleFinite_quantumCharacterVariety` and
`StatementNotions.AzumayaFibre.isAzumaya_of_mem_goodLocus`. -/
theorem exists_isAzumaya_good_locus_of_center_le (hGq : SatisfiesRootOfUnityAssumption G q)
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
  have hinj (FrS) (hFrS : IsReducedFrobeniusMap D g FrS) : Function.Injective FrS :=
    StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb g hFrS
  refine exists_isAzumaya_good_locus_of_clauses hGq hb g hinj (fun FrS hFrS => ?_)
    (fun FrS hc hFrS => StatementNotions.QuantumReduction.moduleFinite_quantumCharacterVariety
      hGq.isFrobeniusOrder hb hc hFrS)
    fun FrS hc hFrS => StatementNotions.AzumayaFibre.isAzumaya_of_mem_goodLocus hGq hD hFrS hc
      (hinj FrS hFrS)
  by_cases hg : g = 1
  · exact hcenter hg FrS hFrS
  · exact StatementNotions.CentreHigher.center_le_range hGq hD hg hFrS

end ShortProofs.CharacterVariety

end
