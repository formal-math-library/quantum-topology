/-
The quantum Frobenius embeds classical character varieties centrally.
-/
import Canon.ChainFactorization.CharacterVariety.Statements
import Canon.Lemmas.ShortProofs.CharacterVariety.Descent
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.StatementNotions.FrobeniusKernel.Injective

/-!
# The central embeddings of the quantum Frobenius

The quantum Frobenius of a surface with one boundary circle exists, is injective and has central
values; it descends to the closed surface, and the descended map is injective as well.
-/

open QuantumGroup ChainFactorization.ClassicalCharacterVariety ShortProofs

namespace ChainFactorization

/-- **The quantum Frobenius central embedding for quantum character varieties.**

Route: the source has its central embedding (4.1) by functoriality of factorisation homology, and
its centrality from the Müger centre (Theorem 3.2).  Here the braiding with objects pulled back
along the quantum Frobenius is trivial (`IsFactorisableBraiding.bicharacter_nsmul_left`), so that
the entries of the matrices of loops on these objects are central and come from one algebra map
(`exists_isFrobeniusMap_range_le_center_of_bicharacter`), with the injectivity
`ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap`, and the reduction to the closed
surface is `exists_isReducedFrobeniusMap_of_bicharacter`; that the classical moment map is a product
of commutators (Proposition 4.4) is `IsFrobeniusMap.map_relationIdeal_le_of_bicharacter`, by which
the relations of the closed surface go into the moment ideal.  The source gets the injectivity for
the closed surface from its Theorem 3.32 on Hamiltonian reductions of Poisson orders, with good
filtrations (Theorem 3.6, Proposition 3.4) and the Poisson structure (Proposition 4.3).  Here it is
`StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap`: a function in the kernel is
tested with the integral of the small quantum group; for genus at least two a function of one handle
is no zero divisor on the representation variety, and in genus one enough commuting pairs have a
member of finite order.  Lemma 4.1, Remark 3.5 and Lemma 3.33 of the source serve its statements on
finite generation and on the Azumaya locus, which are not part of this theorem. -/
theorem exists_frobenius_central_embedding_proved {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (D : RibbonDatum G ℂ q) (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (g : ℕ) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
      IsFrobeniusMap D g Fr ∧ Function.Injective Fr ∧
        Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) ∧
        ∃ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
          IsReducedFrobeniusMap D g FrS ∧ Function.Injective FrS ∧
            FrS.range ≤ Subalgebra.center ℂ (quantumCharacterVariety D g) := by
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  obtain ⟨Fr, hFr, hZ⟩ :=
    exists_isFrobeniusMap_range_le_center_of_bicharacter (g := g) hGq.isFrobeniusOrder hb
  obtain ⟨FrS, hFrS, hS⟩ :=
    CharacterVariety.exists_isReducedFrobeniusMap_of_bicharacter hb hFr hZ
  exact ⟨Fr, hFr, CharacterVariety.Model.injective_of_isFrobeniusMap hFr, hZ, FrS, hFrS,
    StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb g hFrS, hS⟩

end ChainFactorization
