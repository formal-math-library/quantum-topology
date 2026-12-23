/-
The Azumaya theorem for quantum character varieties, reduced to four clauses.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.ShortProofs.CharacterVariety.Descent
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The Azumaya property on the good locus from four clauses

For data whose bicharacter is trivial between `ℓ Λ` and `Λ` the quantum Frobenius exists with
central values and descends to the closed surface, and the good locus of the character variety is
open.  So `ChainFactorization.exists_frobenius_isAzumaya_good_locus` follows for such data once
the descended map is injective, has the whole centre as its image, makes the quantised character
variety a finite module and makes it Azumaya at the primes of the good locus.

* `ShortProofs.CharacterVariety.exists_isAzumaya_good_locus_of_clauses`: the reduction.
-/

open TensorProduct QuantumGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace ShortProofs.CharacterVariety

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The conclusion of the Azumaya theorem for a surface of genus `g` follows from four properties
of every descended map with central image: it is injective, every central element is a value, the
quantised character variety is finite over it, and it is Azumaya at the primes of the good
locus.

Route: `exists_isFrobeniusMap_range_le_center_of_bicharacter`, the descent
`exists_isReducedFrobeniusMap_of_bicharacter` and
`GoodLocus.isOpen_goodLocus_classicalFunctions`. -/
theorem exists_isAzumaya_good_locus_of_clauses (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (g : ℕ)
    (hinj : ∀ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
      IsReducedFrobeniusMap D g FrS → Function.Injective FrS)
    (hcenter : ∀ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
      IsReducedFrobeniusMap D g FrS →
        Subalgebra.center ℂ (quantumCharacterVariety D g) ≤ FrS.range)
    (hfinite : ∀ (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ]
        quantumCharacterVariety D g) (hc : ∀ z a, FrS.toRingHom z * a = a * FrS.toRingHom z),
      IsReducedFrobeniusMap D g FrS →
        (letI := FrS.toRingHom.toAlgebra' hc
        Module.Finite (CoordinateRing (ClassicalFunctions G) g) (quantumCharacterVariety D g)))
    (hazumaya : ∀ (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ]
        quantumCharacterVariety D g) (hc : ∀ z a, FrS.toRingHom z * a = a * FrS.toRingHom z),
      IsReducedFrobeniusMap D g FrS →
        (letI := FrS.toRingHom.toAlgebra' hc
        ∀ x ∈ goodLocus (ClassicalFunctions G) g,
          ∀ p : PrimeSpectrum (CoordinateRing (ClassicalFunctions G) g), p.asIdeal ≤ x.asIdeal →
            IsAzumaya (Localization.AtPrime p.asIdeal)
              (Localization.AtPrime p.asIdeal ⊗[CoordinateRing (ClassicalFunctions G) g]
                quantumCharacterVariety D g))) :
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
  obtain ⟨Fr, hFr, hZ⟩ :=
    exists_isFrobeniusMap_range_le_center_of_bicharacter (g := g)
      hGq.isFrobeniusOrder hD
  obtain ⟨FrS, hFrS, hS⟩ := exists_isReducedFrobeniusMap_of_bicharacter hD hFr hZ
  have hc : ∀ z a, FrS.toRingHom z * a = a * FrS.toRingHom z := fun z a =>
    ((Subalgebra.mem_center_iff (R := ℂ)).1 (hS ⟨z, rfl⟩) a).symm
  exact ⟨FrS, hc, hFrS, hinj FrS hFrS, le_antisymm hS (hcenter FrS hFrS),
    GoodLocus.isOpen_goodLocus_classicalFunctions G g, hfinite FrS hc hFrS,
    hazumaya FrS hc hFrS⟩

end ShortProofs.CharacterVariety

end
