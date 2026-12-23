/-
Proof of the additivity of the Casson invariant and of its congruence with the Rokhlin invariant.
-/
import Canon.Casson.Statements
import Canon.Bridge.Proofs.Casson.AdditiveRokhlin
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs

/-!
# The Casson invariant is additive and lifts the Rokhlin invariant

## Main results

* `Casson.invariant_additive_and_rokhlin_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Casson

-- The statement casts to `ZMod 2` through `ZMod.commRing`; the field structure that the imports
-- of this file add must not be picked instead.
attribute [local instance 2000] ZMod.commRing CommRing.toRing

/-- A Casson invariant is additive under oriented connected sum and its class modulo two is the
Rokhlin invariant.

Route: every Casson invariant is the one read off a `Canon.IsCassonInvariant`
(`Casson.IsCassonInvariant.eq_toOurs`), for which both properties are
`Canon.cassonInvariant_additive_rokhlin_proved`; connected sums, spin fillings and signatures
agree for the two definitions (`Casson.additive_of_agree`,
`Casson.isRokhlinInvariantMod2_iff_of_agree`).
Departures: additivity is that of the first-order coefficient of Habiro's unified invariant
(`Canon.IsCassonInvariant.apply_connectedSum`).  The usual proof of the congruence compares the Arf
invariants of knots with their Alexander polynomials along surgeries and quotes Rokhlin's theorem.
Here the linking matrix of an even surgery presentation has the signature of every spin filling
modulo sixteen (`Canon.Bordism.exists_hasSignature_residue`), and an eighth of it is the Casson
invariant modulo two, by the values of the unified invariant at roots of order two and four
(`Canon.IsCassonInvariant.intCast_eq_rokhlin`). -/
theorem invariant_additive_and_rokhlin_proved
    (lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ)
    (hlam : IsCassonInvariant lam) :
    (∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (oM : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
        (N : Type) [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        (oN : Manifold.Orientation (𝓡 3) N) (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
        (P : Type) [TopologicalSpace P] [T2Space P]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
        (oP : Manifold.Orientation (𝓡 3) P),
        Manifold3.IsConnectedSum oM oN oP →
          ∃ hP : Manifold3.IsIntegralHomologySphere (𝓡 3) P,
            lam P oP hP = lam M oM hM + lam N oN hN) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
        (c : ZMod 2), Manifold3.IsRokhlinInvariantMod2 o c ↔ c = (lam M o hM : ZMod 2):= by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_cassonInvariant_proved.2
  obtain rfl := hlam.eq_toOurs hf
  exact ⟨fun _ _ _ _ _ _ hM _ _ _ _ _ _ hN _ _ _ _ _ _ h =>
      additive_of_agree hf (fun _ _ => rfl) hM hN h,
    fun _ _ _ _ _ o hM c => isRokhlinInvariantMod2_iff_of_agree hf (fun _ _ => rfl) o hM c⟩

end Casson
