/-
The Azumaya property of quantum character varieties of closed surfaces.
-/
import Canon.ChainFactorization.CharacterVariety.Proofs.GoodLocusReduction
import Canon.ChainFactorization.CharacterVariety.Statements
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Fibre
import Canon.Lemmas.StatementNotions.CentreHigher.Proofs.Centre
import Canon.Lemmas.StatementNotions.FrobeniusKernel.Injective
import Canon.Lemmas.StatementNotions.GenusOne.Proofs.Centre
import Canon.Lemmas.StatementNotions.QuantumReduction.Finite

/-!
# The Azumaya property of quantum character varieties

The centre of the quantised character variety of a closed surface is the ring of functions on the
classical character variety.  Over it the algebra is finitely generated, and it is Azumaya at the
good representations.
-/

noncomputable section

open TensorProduct QuantumGroup StatementNotions

namespace ChainFactorization

open ClassicalCharacterVariety ShortProofs

/-- **The Azumaya property of quantum character varieties of closed surfaces at roots of unity.**

Route: the source's Theorem 3.2 is `ShortProofs.IsStandardBraiding.isFactorisableBraiding`, its
central embedding (4.1) `exists_isFrobeniusMap_range_le_center_of_bicharacter` and its Lemma 4.1
`StatementNotions.Thickening.moduleFinite_moduliAlgebra`. Its Lemma 3.33 bounds the Azumaya locus of
the moduli algebra, which is no part of the statement. The source takes the rest from its Theorem
3.32 on Hamiltonian reductions of Poisson orders, which asks for Proposition 4.3 on the Poisson
structure, Remark 3.5 on weights, and the good filtrations of Theorem 3.6 and Proposition 3.4. In
their place stand the following results. The embedding passes to the closed surface by
`ShortProofs.CharacterVariety.exists_isReducedFrobeniusMap_of_bicharacter`, and it stays injective
by `StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap`. The good locus is open by
`ShortProofs.GoodLocus.isOpen_goodLocus_classicalFunctions`. The reduced algebra is finitely
generated over the functions by
`StatementNotions.QuantumReduction.moduleFinite_quantumCharacterVariety`, and it is Azumaya over the
good locus by `StatementNotions.AzumayaFibre.isAzumaya_of_mem_goodLocus`: as the small quantum group
is factorisable, the fibre at a good representation is a matrix algebra. That the centre contains
functions only is `StatementNotions.CentreHigher.center_le_range` and, for a surface of genus one,
where a group that is not commutative has no good representations,
`StatementNotions.GenusOne.center_le_range`. -/
theorem exists_frobenius_isAzumaya_good_locus_proved {I : Type} [Fintype I] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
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
  obtain ⟨m, c, P, h₁, h₂, h₃, h₄, -⟩ := hD.exists_orthogonal_factors
  have hGq : SatisfiesRootOfUnityAssumption G q := ⟨hD.isFrobeniusOrder, m, c, P, h₁, h₂, h₃,
    fun t => (h₄ t).imp_left fun ⟨n, ε, e, h, _⟩ => ⟨n, ε, e, h⟩⟩
  replace hD := hD.isFactorisableBraiding
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hinj {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}
      (h : IsReducedFrobeniusMap D g FrS) : Function.Injective FrS :=
    FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb g h
  refine CharacterVariety.exists_isAzumaya_good_locus_of_clauses hGq hb g (fun _ h => hinj h)
    (fun FrS h => ?_)
    (fun _ hc h =>
      QuantumReduction.moduleFinite_quantumCharacterVariety hGq.isFrobeniusOrder hb hc h)
    fun _ hc h => AzumayaFibre.isAzumaya_of_mem_goodLocus hGq hD h hc (hinj h)
  obtain rfl | hg := eq_or_ne g 1
  · exact GenusOne.center_le_range hGq hD h
  · exact CentreHigher.center_le_range hGq hD hg h

end ChainFactorization

end
