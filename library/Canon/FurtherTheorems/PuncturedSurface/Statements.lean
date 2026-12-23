/-
The Azumaya locus of the moduli algebra of a surface with one disk removed: the statement.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.FurtherTheorems.PuncturedSurface
import Canon.RingTheory.AzumayaLocus

/-!
# The moduli algebra of a surface with one disk removed at a root of unity

The centre of the moduli algebra and its Azumaya locus.
-/

noncomputable section

open QuantumGroup ChainFactorization ClassicalCharacterVariety ShortProofs

namespace FurtherTheorems.PuncturedSurface

/-- **The Azumaya locus of the moduli algebra of a punctured surface** (Ganev–Jordan–Safronov,
Theorem 4.5 (1), (2)): let `G` be a connected reductive group and `q` a root of unity that satisfy
the standing assumption, and `D` the standard data of the braiding of `Rep_q(G)`.  Then the quantum
Frobenius is an isomorphism of `O(G ^ (2 g))` with the centre of the moduli algebra of `S°`, over
which the algebra is finite, and the Azumaya locus is the preimage of the open cell of `G` under
the classical moment map `(x₁, y₁, …, x_g, y_g) ↦ [x₁, y₁] ⋯ [x_g, y_g]`.

The standing assumption is contained in `IsStandardBraiding`, with `q ≠ 1`: at `q = 1` the moduli
algebra is commutative, so it is Azumaya everywhere.

Catalogue: qt-thm-w-part-quantum-frobenius-character-varieties-1 -/
theorem exists_frobenius_azumayaLocus_eq {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (D : RibbonDatum G ℂ q) (hD : IsStandardBraiding D) (g : ℕ) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g ≃ₐ[ℂ] Subalgebra.center ℂ (moduliAlgebra D g),
      IsFrobeniusMap D g ((Subalgebra.center ℂ (moduliAlgebra D g)).val.comp Fr.toAlgHom) ∧
      Module.Finite (Subalgebra.center ℂ (moduliAlgebra D g)) (moduliAlgebra D g) ∧
      Algebra.azumayaLocus ℂ (moduliAlgebra D g) =
        {m | PrimeSpectrum.comap (Fr.toAlgHom.comp (momentMap (ClassicalFunctions G) g)).toRingHom
          m.toPrimeSpectrum ∈ openCell G} := by
  sorry

end FurtherTheorems.PuncturedSurface

end
