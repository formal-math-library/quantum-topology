/-
The centre of the quantum differential operators on a quiver: proof.
-/
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Existence
import Canon.FurtherTheorems.QuiverCentre.Statements
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.StableReduction

/-!
# The centre of `D_q(Mat(Q, d))` at a root of unity of odd order

* `FurtherTheorems.QuiverCentre.range_frobenius_eq_center_proved`: the proof of
  `range_frobenius_eq_center`.
-/

open QuantumGroup FurtherTheory.QuiverAzumaya

namespace FurtherTheorems.QuiverCentre

/-- **The centre of `D_q(Mat(Q, d))` is the Frobenius image of `O(M_fr(Q, d))`.**

Route: over the big cell the localised algebra maps onto matrix algebras
(`FurtherTheory.QuiverAzumaya.hasMatrixFibres`), so that its centre is the image of the localised
Frobenius embedding (`QuantumGroup.frobeniusEmbedding`).  The centre of `D_q(Mat(Q, d))` is
then the preimage of the image of the polynomial ring, to which the embedding is restricted
(`exists_frobenius`).  The restriction is equivariant as the localised embedding is, and without the
factors of the arrows it is the quantum Frobenius map (`exists_frobeniusMap`). -/
theorem range_frobenius_eq_center_proved {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {q : ℂˣ}
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) :
    Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
      (QuantumQuiverAlgebra q Q d) ∧
    ∃ Fr : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d,
      IsFrobeniusMap ℓ Fr ∧ Fr.range = Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) := by
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z :=
    fun z a => (Subalgebra.mem_center_iff.1
      (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  obtain ⟨Fr, harrow, hloop, hinj, hrange, hequiv, -⟩ :=
    exists_frobeniusMap (Q := Q) (d := d) hℓ hℓ1 hq
  exact ⟨(hasMatrixFibres hℓ hℓ1 hq hc).finite_center, Fr,
    ⟨harrow, hloop, hinj, fun f => hrange ▸ ⟨f, rfl⟩, fun ⟨hinv, hexch, hcomm, hgen⟩ x =>
      hequiv x ⟨fun v => (hinv v).1, fun v => (hinv v).2, hexch⟩ hcomm hgen⟩, hrange⟩

end FurtherTheorems.QuiverCentre
