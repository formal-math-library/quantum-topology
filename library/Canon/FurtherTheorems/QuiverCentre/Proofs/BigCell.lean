/-
The algebra of quantum differential operators on a quiver over the big cell: proof.
-/
import Canon.FurtherTheorems.QuiverCentre.Statements
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.StableReduction

/-!
# The Azumaya property over the big cell: proof

* `FurtherTheorems.QuiverCentre.isAzumaya_bigCell_proved`: the algebra is finite over the image of
  quantum Frobenius, which is its centre, and Azumaya over the big cell.
-/

open QuantumGroup FurtherTheory.QuiverAzumaya
open scoped TensorProduct

namespace FurtherTheorems.QuiverCentre

variable {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {q : ℂˣ} (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- Proof of `FurtherTheorems.QuiverCentre.isAzumaya_bigCell`.

Route: over the points at which the moment matrices have invertible corner blocks the algebra maps
onto the matrices of size `ℓ ^ (∑ d_s d_t)` (`FurtherTheory.QuiverAzumaya.hasMatrixFibres`), while
`ℓ ^ (2 ∑ d_s d_t)` monomials span it over the image of quantum Frobenius
(`exists_span_frobeniusEmbedding`).  So the fibres there are matrix algebras and the algebra is free
over a neighbourhood, which gives the Azumaya property and, as the ring of functions is a normal
domain, the centre.  Departures: the published proof obtains the matrix fibres from one point by
Poisson orders and symplectic leaves; here they are constructed at every point of the big cell by
induction on the arrows and the dimension vector. -/
theorem isAzumaya_bigCell_proved :
    let Z := FramedCoordinateRing ℂ Q d
    let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
    (Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) ∧
      Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
        (QuantumQuiverAlgebra q Q d)) ∧
    Function.Injective Fr ∧
    Fr.range = Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) ∧
    ∃ hc : ∀ (z : Z) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
        Fr.toRingHom z * a = a * Fr.toRingHom z,
      letI := Fr.toRingHom.toAlgebra' hc
      Module.Finite Z (DetLocalizedQuantumQuiverAlgebra q Q d) ∧
        ∀ p : PrimeSpectrum Z,
          (∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map
              (algebraMap Z (Localization.AtPrime p.asIdeal)) ∈
            bigCell (Localization.AtPrime p.asIdeal) (d v)) →
          IsAzumaya (Localization.AtPrime p.asIdeal)
            (Localization.AtPrime p.asIdeal ⊗[Z] DetLocalizedQuantumQuiverAlgebra q Q d) := by
  intro Z Fr
  have hcen := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  have hc : ∀ (z : Z) (a : DetLocalizedQuantumQuiverAlgebra q Q d), Fr z * a = a * Fr z :=
    fun z a => (Subalgebra.mem_center_iff.1 (hcen z) a).symm
  have H := hasMatrixFibres hℓ hℓ1 hq hc
  obtain ⟨v, hv⟩ := ShortProofs.QuiverFinite.exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  refine ⟨⟨H.nonempty_center_equiv, H.finite_center⟩, frobeniusEmbedding_injective hℓ hℓ1 hq,
    H.range_eq_center, hc, ?_⟩
  let := Fr.toRingHom.toAlgebra' hc
  exact ⟨⟨Submodule.fg_def.2 ⟨_, Set.finite_range v, hv⟩⟩, fun p hp => H.isAzumaya _ hp⟩

end FurtherTheorems.QuiverCentre
