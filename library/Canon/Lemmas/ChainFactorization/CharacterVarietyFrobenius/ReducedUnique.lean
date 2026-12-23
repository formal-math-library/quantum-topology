/-
The quantum Frobenius induces exactly one map of the closed surface.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Descent
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral

/-!
# The map of the closed surface that the quantum Frobenius induces

At a root of unity of the source's kind there is exactly one algebra map from the functions on the
character variety of the closed surface to the quantised character variety that the quantum
Frobenius induces.

## Main result

* `ChainFactorization.existsUnique_isReducedFrobeniusMap`
-/

open QuantumGroup ChainFactorization.ClassicalCharacterVariety

namespace ChainFactorization

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- Two maps of the closed surface that the quantum Frobenius induces are equal. -/
theorem IsReducedFrobeniusMap.eq
    {FrS FrS' : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}
    (h : IsReducedFrobeniusMap D g FrS) (h' : IsReducedFrobeniusMap D g FrS') : FrS = FrS' := by
  obtain ⟨Fr, hFr, h⟩ := h
  obtain ⟨Fr', hFr', h'⟩ := h'
  obtain rfl := StatementNotions.SmallHopf.eq_of_isFrobeniusMap hFr hFr'
  refine AlgHom.ext fun ⟨z, hz⟩ => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) g) z
  exact Subtype.ext ((h f hz).trans (h' f hz).symm)

/-- **The quantum Frobenius induces exactly one map of the closed surface**, for every group and
every genus. -/
theorem existsUnique_isReducedFrobeniusMap (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) :
    ∃! FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
      IsReducedFrobeniusMap D g FrS := by
  obtain ⟨Fr, hFr, hZ⟩ := exists_isFrobeniusMap_range_le_center (D := D) (g := g) hq hD
  obtain ⟨FrS, h, -⟩ := ShortProofs.CharacterVariety.exists_isReducedFrobeniusMap hD hFr hZ
  exact ⟨FrS, h, fun _ h' => h'.eq h⟩

end ChainFactorization
